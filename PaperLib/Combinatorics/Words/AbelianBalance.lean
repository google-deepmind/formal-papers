module

public import PaperLib.Combinatorics.Words.AbelianComplexity
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Balanced Infinite Words, Abelian-Complexity Bridges, and Letter Frequencies

This module extends `PaperLib.Combinatorics.Words.AbelianComplexity` with coding monotonicity
and length-`1` coincidence for `InfiniteWord.oneSidedAbelianComplexity`, the integer-valued
discrete intermediate value theorem, letterwise and global `C`-balancedness of one-sided infinite
words `w : ℕ → α`, quantitative bridges between balance constants and abelian complexity, pure
periodicity from `oneSidedAbelianComplexity w n = 1`, asymptotic letter frequencies, and rational
independence of letter frequencies.

## Main declarations

* `InfiniteWord.oneSidedAbelianComplexity_one_eq_oneSidedComplexity`,
  `InfiniteWord.oneSidedAbelianComplexity_comp_le`,
  `InfiniteWord.oneSidedAbelianComplexity_comp_injective`,
  `InfiniteWord.abelianVector_infSlice_mem`.
* `InfiniteWord.discrete_ivt_int`, `InfiniteWord.discrete_ivt_int_between`,
  `InfiniteWord.IsBalancedOnLetter`, `InfiniteWord.IsBalancedWord`,
  `InfiniteWord.isBalancedOnLetter_of_binary`, `InfiniteWord.isBalancedOnLetter_bool_iff`.
* `InfiniteWord.abs_count_infSlice_succ_sub_le_one`,
  `InfiniteWord.add_one_le_oneSidedAbelianComplexity_of_count_diff`,
  `InfiniteWord.count_diff_le_oneSidedAbelianComplexity_sub_one`,
  `InfiniteWord.isBalancedOnLetter_of_oneSidedAbelianComplexity_le`,
  `InfiniteWord.isBalancedWord_of_oneSidedAbelianComplexity_le`,
  `InfiniteWord.oneSidedAbelianComplexity_le_of_isBalancedWord`,
  `InfiniteWord.isPeriodicOneSided_of_oneSidedAbelianComplexity_eq_one`,
  `InfiniteWord.oneSidedAbelianComplexity_mul_eq_one_of_period`,
  `InfiniteWord.oneSidedAbelianComplexity_eq_one_iff_isPeriodicOneSided`.
* `InfiniteWord.HasLetterFrequency`, `InfiniteWord.AdmitsLetterFrequencies`,
  `InfiniteWord.letterFrequency`, `InfiniteWord.HasRationallyIndependentFrequencies`,
  `InfiniteWord.exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided`,
  `InfiniteWord.not_linearIndependent_rat_of_sum_eq_one_of_exists_rat`,
  `InfiniteWord.not_hasRationallyIndependentFrequencies_of_isEventuallyPeriodicOneSided`.
* `InfiniteWord.altBool_witness_properties`.

## References

* Mélodie Andrieu, Léo Vivion, *A proof of Rauzy's conjecture on abelian complexity*,
  arXiv:2605.01577 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter

namespace InfiniteWord

/-! ### 1. Coding Monotonicity and Length-1 Abelian Complexity -/

section AbelianComplexityAPI

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- At length `1`, abelian complexity equals subword complexity. -/
theorem oneSidedAbelianComplexity_one_eq_oneSidedComplexity (w : ℕ → α) :
    oneSidedAbelianComplexity w 1 = oneSidedComplexity w 1 := by
  rw [oneSidedAbelianComplexity_def, oneSidedAbelianVectors_def, oneSidedComplexity_def]
  refine Set.InjOn.ncard_image ?_
  rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩ huv
  rw [List.abelianVector_eq_iff_perm] at huv
  simp only [infSlice_one] at huv ⊢
  simpa using huv

omit [DecidableEq α] [DecidableEq β] in
private lemma infSlice_comp_bal (g : α → β) (w : ℕ → α) (i n : ℕ) :
    infSlice (g ∘ w) i n = (infSlice w i n).map g := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [getElem_infSlice, Function.comp_apply, List.getElem_map]

private lemma abelianVector_map_bal (g : α → β) (u : List α) :
    (u.map g).abelianVector = u.abelianVector.mapDomain g := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, List.abelianVector_cons, ih, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]

/-- Factoring `w` through an arbitrary coding map `g : α → β` cannot increase abelian
complexity. -/
theorem oneSidedAbelianComplexity_comp_le [Finite α] (g : α → β) (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianComplexity (g ∘ w) n ≤ oneSidedAbelianComplexity w n := by
  have himg : oneSidedAbelianVectors (g ∘ w) n =
      Finsupp.mapDomain g '' oneSidedAbelianVectors w n := by
    ext v
    simp only [mem_oneSidedAbelianVectors_iff, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(infSlice w i n).abelianVector, ⟨i, rfl⟩,
        by rw [infSlice_comp_bal, abelianVector_map_bal]⟩
    · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [infSlice_comp_bal, abelianVector_map_bal]⟩
  rw [oneSidedAbelianComplexity_def, himg]
  exact Set.ncard_image_le (oneSidedAbelianVectors_finite w n)

/-- Post-composing by an injective map preserves abelian complexity. -/
theorem oneSidedAbelianComplexity_comp_injective {g : α → β} (hg : Function.Injective g)
    (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianComplexity (g ∘ w) n = oneSidedAbelianComplexity w n := by
  have himg : oneSidedAbelianVectors (g ∘ w) n =
      Finsupp.mapDomain g '' oneSidedAbelianVectors w n := by
    ext v
    simp only [mem_oneSidedAbelianVectors_iff, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(infSlice w i n).abelianVector, ⟨i, rfl⟩,
      by rw [← hi, infSlice_comp_bal, abelianVector_map_bal]⟩,
      fun ⟨u, ⟨i, hi⟩, hu⟩ ↦ ⟨i, by rw [infSlice_comp_bal, abelianVector_map_bal, hi, hu]⟩⟩
  rw [oneSidedAbelianComplexity_def, himg, oneSidedAbelianComplexity_def]
  exact (Finsupp.mapDomain_injective hg).injOn.ncard_image

/-- Every slice `infSlice w i n` contributes its abelian vector to `oneSidedAbelianVectors`. -/
theorem abelianVector_infSlice_mem (w : ℕ → α) (i n : ℕ) :
    (infSlice w i n).abelianVector ∈ oneSidedAbelianVectors w n :=
  mem_oneSidedAbelianVectors_iff.2 ⟨i, rfl⟩

end AbelianComplexityAPI

/-! ### 2. Discrete IVT and Balanced Words -/

section BalancedWords

/-- **Discrete intermediate value theorem** on `ℕ → ℤ` with unit step bound `|f(i+1) - f(i)| ≤ 1`:
for `a ≤ b` and `f a ≤ k ≤ f b`, some index `m ∈ [a, b]` attains `f m = k`. -/
theorem discrete_ivt_int {f : ℕ → ℤ} (hstep : ∀ i : ℕ, |f (i + 1) - f i| ≤ 1)
    {a b : ℕ} (hab : a ≤ b) {k : ℤ} (hk1 : f a ≤ k) (hk2 : k ≤ f b) :
    ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ f m = k := by
  induction b, hab using Nat.le_induction generalizing k with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm hk1 hk2⟩
  | succ b hle ih =>
    rcases le_or_gt k (f b) with hkb | hbk
    · obtain ⟨m, h1, h2, hm⟩ := ih hk1 hkb
      exact ⟨m, h1, h2.trans (Nat.le_succ b), hm⟩
    · have hs : f (b + 1) - f b ≤ 1 := (abs_le.mp (hstep b)).2
      exact ⟨b + 1, hle.trans (Nat.le_succ b), le_rfl, by omega⟩

/-- Symmetric discrete intermediate value theorem covering both `f a ≤ k ≤ f b` and
`f b ≤ k ≤ f a`. -/
theorem discrete_ivt_int_between {f : ℕ → ℤ} (hstep : ∀ i : ℕ, |f (i + 1) - f i| ≤ 1)
    {a b : ℕ} (hab : a ≤ b) {k : ℤ}
    (hk : min (f a) (f b) ≤ k ∧ k ≤ max (f a) (f b)) :
    ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ f m = k := by
  rcases le_total (f a) (f b) with hle | hge
  · exact discrete_ivt_int hstep hab (by simpa [hle] using hk.1) (by simpa [hle] using hk.2)
  · have hg : ∀ i : ℕ, |(-f) (i + 1) - (-f) i| ≤ 1 := fun i ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hstep i
    have h1 : (-f) a ≤ -k := by
      simp only [Pi.neg_apply]
      have := hk.2
      rw [max_eq_left hge] at this
      omega
    have h2 : -k ≤ (-f) b := by
      simp only [Pi.neg_apply]
      have := hk.1
      rw [min_eq_right hge] at this
      omega
    obtain ⟨m, hm1, hm2, hm⟩ := discrete_ivt_int hg hab h1 h2
    exact ⟨m, hm1, hm2, by simp only [Pi.neg_apply] at hm; omega⟩

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A word `w : ℕ → α` is `C`-balanced on a letter `a : α` if any two equal-length factors
of `w` differ in `a`-occurrences by at most `C`. -/
def IsBalancedOnLetter (w : ℕ → α) (a : α) (C : ℕ) : Prop :=
  ∀ n i j : ℕ, ((infSlice w i n).count a : ℤ) - ((infSlice w j n).count a : ℤ) ≤ C

/-- Definitional unfolding of `InfiniteWord.IsBalancedOnLetter`. -/
theorem isBalancedOnLetter_def (w : ℕ → α) (a : α) (C : ℕ) :
    IsBalancedOnLetter w a C =
      ∀ n i j : ℕ, ((infSlice w i n).count a : ℤ) - ((infSlice w j n).count a : ℤ) ≤ C := by rfl

/-- Characterization of `InfiniteWord.IsBalancedOnLetter`. -/
@[simp, grind =]
theorem isBalancedOnLetter_iff {w : ℕ → α} {a : α} {C : ℕ} :
    IsBalancedOnLetter w a C ↔
      ∀ n i j : ℕ, ((infSlice w i n).count a : ℤ) - ((infSlice w j n).count a : ℤ) ≤ C := by
  rfl

/-- Absolute-value characterization of `InfiniteWord.IsBalancedOnLetter`. -/
theorem isBalancedOnLetter_iff_abs {w : ℕ → α} {a : α} {C : ℕ} :
    IsBalancedOnLetter w a C ↔
      ∀ n i j : ℕ, |((infSlice w i n).count a : ℤ) - ((infSlice w j n).count a : ℤ)| ≤ C := by
  refine ⟨fun h n i j ↦ abs_le.2 ⟨?_, h n i j⟩, fun h n i j ↦ (abs_le.1 (h n i j)).2⟩
  linarith [h n j i]

/-- Factor-language characterization of `InfiniteWord.IsBalancedOnLetter`. -/
theorem isBalancedOnLetter_iff_language {w : ℕ → α} {a : α} {C : ℕ} :
    IsBalancedOnLetter w a C ↔
      ∀ n : ℕ, ∀ u ∈ oneSidedLanguageOfLength w n, ∀ v ∈ oneSidedLanguageOfLength w n,
        ((u.count a : ℤ) - (v.count a : ℤ)) ≤ C := by
  refine ⟨fun h n _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ hi ▸ hj ▸ h n i j,
    fun h n i j ↦ h n (infSlice w i n) ⟨i, rfl⟩ (infSlice w j n) ⟨j, rfl⟩⟩

/-- Monotonicity of letter balance in the balance constant `C`. -/
theorem IsBalancedOnLetter.mono {w : ℕ → α} {a : α} {C C' : ℕ}
    (hw : IsBalancedOnLetter w a C) (hCC' : C ≤ C') : IsBalancedOnLetter w a C' :=
  fun n i j ↦ (hw n i j).trans (by exact_mod_cast hCC')

/-- Invariance of letter balance under injective alphabet maps. -/
theorem isBalancedOnLetter_comp_injective {g : α → β} (hg : Function.Injective g)
    (w : ℕ → α) (a : α) (C : ℕ) :
    IsBalancedOnLetter (g ∘ w) (g a) C ↔ IsBalancedOnLetter w a C := by
  simp only [isBalancedOnLetter_iff, infSlice_comp_bal, List.count_map_of_injective _ _ hg]

/-- If `w` only assumes the two letters `a` and `b` (`a ≠ b`), then `C`-balance on `a`
implies `C`-balance on `b`. -/
theorem isBalancedOnLetter_of_binary {w : ℕ → α} {a b : α} (hab : a ≠ b)
    (hw : ∀ n : ℕ, w n = a ∨ w n = b) {C : ℕ} (ha : IsBalancedOnLetter w a C) :
    IsBalancedOnLetter w b C := by
  intro n i j
  have hsum : ∀ m : ℕ, (infSlice w m n).count a + (infSlice w m n).count b = n := fun m ↦ by
    have hmem : ∀ x ∈ infSlice w m n, x = a ∨ x = b := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [getElem_infSlice]
      exact hw (m + k)
    have hid : ∀ u : List α, (∀ x ∈ u, x = a ∨ x = b) → u.count a + u.count b = u.length := by
      intro u hu
      induction u with
      | nil => simp
      | cons c u ih =>
        have hrest := ih (fun x hx ↦ hu x (List.mem_cons_of_mem c hx))
        rw [List.count_cons, List.count_cons]
        rcases hu c List.mem_cons_self with rfl | rfl
        · simp [hab]; omega
        · simp [hab.symm]; omega
    simpa [length_infSlice] using hid (infSlice w m n) hmem
  have h1 := hsum i
  have h2 := hsum j
  have hba := ha n j i
  omega

/-- Over `Bool`, `C`-balance on `true` is equivalent to `C`-balance on `false`. -/
theorem isBalancedOnLetter_bool_iff (w : ℕ → Bool) (C : ℕ) :
    IsBalancedOnLetter w true C ↔ IsBalancedOnLetter w false C :=
  ⟨fun h ↦ isBalancedOnLetter_of_binary (by decide) (fun n ↦ by cases w n <;> simp) h,
   fun h ↦ isBalancedOnLetter_of_binary (by decide) (fun n ↦ by cases w n <;> simp) h⟩

/-- A word `w : ℕ → α` is globally `C`-balanced if it is `C`-balanced on every letter `a : α`. -/
def IsBalancedWord (w : ℕ → α) (C : ℕ) : Prop := ∀ a : α, IsBalancedOnLetter w a C

/-- Definitional unfolding of `InfiniteWord.IsBalancedWord`. -/
theorem isBalancedWord_def (w : ℕ → α) (C : ℕ) :
    IsBalancedWord w C = ∀ a : α, IsBalancedOnLetter w a C := by rfl

/-- Characterization of `InfiniteWord.IsBalancedWord`. -/
@[simp, grind =]
theorem isBalancedWord_iff {w : ℕ → α} {C : ℕ} :
    IsBalancedWord w C ↔ ∀ a : α, IsBalancedOnLetter w a C := by rfl

/-- Monotonicity of global word balance in `C`. -/
theorem IsBalancedWord.mono {w : ℕ → α} {C C' : ℕ} (hw : IsBalancedWord w C) (hCC' : C ≤ C') :
    IsBalancedWord w C' := fun a ↦ (hw a).mono hCC'

/-- Equivalence invariance of global word balance. -/
theorem isBalancedWord_comp_equiv (e : α ≃ β) (w : ℕ → α) (C : ℕ) :
    IsBalancedWord (e ∘ w) C ↔ IsBalancedWord w C := by
  refine ⟨fun h a ↦ (isBalancedOnLetter_comp_injective e.injective w a C).1 (h (e a)), fun h b ↦ ?_⟩
  simpa using (isBalancedOnLetter_comp_injective e.injective w (e.symm b) C).2 (h (e.symm b))

end BalancedWords

/-! ### 3. Balance vs. Abelian Complexity and Pure Periodicity -/

section BalanceComplexityBounds

variable {α : Type*} [DecidableEq α]

private lemma count_infSlice_succ_eq_bal (w : ℕ → α) (i n : ℕ) (a : α) :
    (infSlice w i n).count a + (if w (i + n) = a then 1 else 0) =
      (if w i = a then 1 else 0) + (infSlice w (i + 1) n).count a := by
  have h1 : infSlice w i (1 + n) = infSlice w i 1 ++ infSlice w (i + 1) n :=
    infSlice_add w i 1 n
  have h2 : infSlice w i (n + 1) = infSlice w i n ++ infSlice w (i + n) 1 :=
    infSlice_add w i n 1
  rw [show 1 + n = n + 1 by omega] at h1
  have hcount := congrArg (List.count a) (h2.symm.trans h1)
  simp only [infSlice_one, List.count_append, List.count_singleton] at hcount
  simpa [beq_iff_eq] using hcount

/-- Adjacent length-`n` slices differ in any letter count by at most `1`. -/
theorem abs_count_infSlice_succ_sub_le_one (w : ℕ → α) (i n : ℕ) (a : α) :
    |((infSlice w (i + 1) n).count a : ℤ) - ((infSlice w i n).count a : ℤ)| ≤ 1 := by
  have hc := count_infSlice_succ_eq_bal w i n a
  split_ifs at hc <;> rw [abs_le] <;> omega

/-- If two length-`n` factors of `w` differ by `k ≥ 0` in their `a`-count, then by the discrete
IVT every intermediate `a`-count occurs, so `k + 1 ≤ oneSidedAbelianComplexity w n`. -/
theorem add_one_le_oneSidedAbelianComplexity_of_count_diff [Finite α] {w : ℕ → α} {n i j : ℕ}
    {a : α} {k : ℕ} (hk : ((infSlice w i n).count a : ℤ) - ((infSlice w j n).count a : ℤ) = k) :
    k + 1 ≤ oneSidedAbelianComplexity w n := by
  let f : ℕ → ℤ := fun m ↦ ((infSlice w m n).count a : ℤ)
  have hstep : ∀ m : ℕ, |f (m + 1) - f m| ≤ 1 := fun m ↦
    abs_count_infSlice_succ_sub_le_one w m n a
  let b : ℕ := max i j
  let lo : ℕ := min i j
  have hlo_le : lo ≤ b := min_le_max
  have hex : ∀ r ∈ Finset.range (k + 1), ∃ m : ℕ, lo ≤ m ∧ m ≤ b ∧ f m = f j + (r : ℤ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hlt : min (f lo) (f b) ≤ f j + (r : ℤ) ∧ f j + (r : ℤ) ≤ max (f lo) (f b) := by
      have hi : f lo = f i ∧ f b = f j ∨ f lo = f j ∧ f b = f i := by
        rcases le_total i j with hij | hij
        · simp [lo, b, min_eq_left hij, max_eq_right hij]
        · simp [lo, b, min_eq_right hij, max_eq_left hij]
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        have hji : f j ≤ f i := by dsimp [f]; omega
        rw [min_eq_right hji, max_eq_left hji]
        dsimp [f] at hk ⊢; exact ⟨by omega, by omega⟩
      · rw [h1, h2]
        have hji : f j ≤ f i := by dsimp [f]; omega
        rw [min_eq_left hji, max_eq_right hji]
        dsimp [f] at hk ⊢; exact ⟨by omega, by omega⟩
    exact discrete_ivt_int_between hstep hlo_le hlt
  classical
  choose g hg using hex
  let φ : Fin (k + 1) → oneSidedAbelianVectors w n := fun r ↦
    ⟨(infSlice w (g r.val (Finset.mem_range.2 r.isLt)) n).abelianVector,
      abelianVector_infSlice_mem w _ n⟩
  have hinj : Function.Injective φ := by
    intro r₁ r₂ h
    have happ := congrArg (fun x ↦ (x.val : α →₀ ℕ) a) h
    simp only [φ, List.abelianVector_apply] at happ
    have h1 := (hg r₁.val (Finset.mem_range.2 r₁.isLt)).2.2
    have h2 := (hg r₂.val (Finset.mem_range.2 r₂.isLt)).2.2
    dsimp [f] at h1 h2
    exact Fin.ext (by omega)
  have : Finite (oneSidedAbelianVectors w n) := (oneSidedAbelianVectors_finite w n).to_subtype
  have hcard : Nat.card (Fin (k + 1)) ≤ Nat.card (oneSidedAbelianVectors w n) :=
    Nat.card_le_card_of_injective φ hinj
  simpa [Nat.card_eq_fintype_card, Set.ncard_def, oneSidedAbelianComplexity_def] using hcard

/-- The difference in `a`-counts between any two length-`n` factors of `w` is at most
`oneSidedAbelianComplexity w n - 1`. -/
theorem count_diff_le_oneSidedAbelianComplexity_sub_one [Finite α] (w : ℕ → α) (a : α)
    (n i j : ℕ) :
    ((infSlice w i n).count a : ℤ) - ((infSlice w j n).count a : ℤ) ≤
      (oneSidedAbelianComplexity w n : ℤ) - 1 := by
  by_cases h : ((infSlice w i n).count a : ℤ) ≤ (infSlice w j n).count a
  · have hpos := oneSidedAbelianComplexity_pos w n; omega
  · push Not at h
    set k : ℕ := (infSlice w i n).count a - (infSlice w j n).count a
    have hk : ((infSlice w i n).count a : ℤ) - ((infSlice w j n).count a : ℤ) = k := by omega
    have hle := add_one_le_oneSidedAbelianComplexity_of_count_diff hk
    omega

/-- If `oneSidedAbelianComplexity w n ≤ C + 1` for all `n ≥ 1`, then `w` is `C`-balanced on
every letter. -/
theorem isBalancedOnLetter_of_oneSidedAbelianComplexity_le [Finite α] {w : ℕ → α} {C : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → oneSidedAbelianComplexity w n ≤ C + 1) (a : α) :
    IsBalancedOnLetter w a C := by
  intro n i j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := count_diff_le_oneSidedAbelianComplexity_sub_one w a n i j
    have h2 := h n hn
    omega

/-- If `oneSidedAbelianComplexity w n ≤ C + 1` for all `n ≥ 1`, then `w` is globally
`C`-balanced. -/
theorem isBalancedWord_of_oneSidedAbelianComplexity_le [Finite α] {w : ℕ → α} {C : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → oneSidedAbelianComplexity w n ≤ C + 1) : IsBalancedWord w C :=
  fun a ↦ isBalancedOnLetter_of_oneSidedAbelianComplexity_le h a

/-- If `w` is `C`-balanced over a finite alphabet `α`, then `oneSidedAbelianComplexity w n`
is bounded above by `(C + 1) ^ (Fintype.card α - 1)` for every `n : ℕ`. -/
theorem oneSidedAbelianComplexity_le_of_isBalancedWord [Fintype α]
    {w : ℕ → α} {C : ℕ} (hw : IsBalancedWord w C) (n : ℕ) :
    oneSidedAbelianComplexity w n ≤ (C + 1) ^ (Fintype.card α - 1) := by
  classical
  obtain ⟨a₀⟩ := (⟨w 0⟩ : Nonempty α)
  let minCount : α → ℕ := fun a ↦
    sInf {c : ℕ | ∃ i : ℕ, (infSlice w i n).count a = c}
  have hmin_le : ∀ a : α, ∀ i : ℕ, minCount a ≤ (infSlice w i n).count a := fun a i ↦
    Nat.sInf_le ⟨i, rfl⟩
  have hmax_le : ∀ a : α, ∀ i : ℕ, (infSlice w i n).count a ≤ minCount a + C := by
    intro a i
    have hne : {c : ℕ | ∃ j : ℕ, (infSlice w j n).count a = c}.Nonempty :=
      ⟨(infSlice w 0 n).count a, 0, rfl⟩
    obtain ⟨j, hj⟩ := Nat.sInf_mem hne
    have hbal := hw a n i j
    have hmin_eq : minCount a = (infSlice w j n).count a := hj.symm
    omega
  let β := {a : α // a ≠ a₀}
  let ψ : oneSidedAbelianVectors w n → (β → Fin (C + 1)) := fun v a ↦
    ⟨v.val a.val - minCount a.val, by
      obtain ⟨i, hi⟩ := mem_oneSidedAbelianVectors_iff.1 v.property
      have h1 := hmin_le a.val i
      have h2 := hmax_le a.val i
      rw [← hi, List.abelianVector_apply]
      omega⟩
  have hinj : Function.Injective ψ := by
    intro v₁ v₂ h
    ext a
    by_cases ha : a = a₀
    · subst ha
      obtain ⟨i₁, hi₁⟩ := mem_oneSidedAbelianVectors_iff.1 v₁.property
      obtain ⟨i₂, hi₂⟩ := mem_oneSidedAbelianVectors_iff.1 v₂.property
      have hsum₁ : ∑ x : α, v₁.val x = n := by
        have hlen := List.sum_abelianVector_eq_length (infSlice w i₁ n)
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), length_infSlice] at hlen
        simpa [hi₁] using hlen
      have hsum₂ : ∑ x : α, v₂.val x = n := by
        have hlen := List.sum_abelianVector_eq_length (infSlice w i₂ n)
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), length_infSlice] at hlen
        simpa [hi₂] using hlen
      have hsplit₁ := Finset.add_sum_erase Finset.univ (fun x ↦ v₁.val x) (Finset.mem_univ a)
      have hsplit₂ := Finset.add_sum_erase Finset.univ (fun x ↦ v₂.val x) (Finset.mem_univ a)
      have herase : ∑ x ∈ Finset.univ.erase a, v₁.val x = ∑ x ∈ Finset.univ.erase a, v₂.val x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxne : x ≠ a := Finset.ne_of_mem_erase hx
        have hval := congrArg (fun f : β → Fin (C + 1) ↦ (f ⟨x, hxne⟩).val) h
        dsimp only [ψ] at hval
        have hmin₁ : minCount x ≤ v₁.val x := by
          have := hmin_le x i₁; rwa [← hi₁, List.abelianVector_apply]
        have hmin₂ : minCount x ≤ v₂.val x := by
          have := hmin_le x i₂; rwa [← hi₂, List.abelianVector_apply]
        omega
      omega
    · have hval := congrArg (fun f : β → Fin (C + 1) ↦ (f ⟨a, ha⟩).val) h
      dsimp only [ψ] at hval
      obtain ⟨i₁, hi₁⟩ := mem_oneSidedAbelianVectors_iff.1 v₁.property
      obtain ⟨i₂, hi₂⟩ := mem_oneSidedAbelianVectors_iff.1 v₂.property
      have hmin₁ : minCount a ≤ v₁.val a := by
        have := hmin_le a i₁; rwa [← hi₁, List.abelianVector_apply]
      have hmin₂ : minCount a ≤ v₂.val a := by
        have := hmin_le a i₂; rwa [← hi₂, List.abelianVector_apply]
      omega
  have : Finite (oneSidedAbelianVectors w n) := (oneSidedAbelianVectors_finite w n).to_subtype
  have hcard : Nat.card (oneSidedAbelianVectors w n) ≤ Nat.card (β → Fin (C + 1)) :=
    Nat.card_le_card_of_injective ψ hinj
  have hcard_beta : Fintype.card β = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hcard_beta,
    Set.ncard_def, oneSidedAbelianComplexity_def] using hcard

/-- If `n ≥ 1` and `oneSidedAbelianComplexity w n = 1`, then `w` is purely `n`-periodic. -/
theorem isPeriodicOneSided_of_oneSidedAbelianComplexity_eq_one [Finite α] {w : ℕ → α} {n : ℕ}
    (hn : 0 < n) (h : oneSidedAbelianComplexity w n = 1) :
    (∀ i : ℕ, w (i + n) = w i) ∧ IsPeriodicOneSided w := by
  have hset : (oneSidedAbelianVectors w n).Subsingleton := fun _ hx _ hy ↦
    (Set.ncard_le_one_iff (oneSidedAbelianVectors_finite w n)).1
      (by rw [← oneSidedAbelianComplexity_def]; omega) hx hy
  have hper : ∀ i : ℕ, w (i + n) = w i := by
    intro i
    have heq : (infSlice w i n).abelianVector = (infSlice w (i + 1) n).abelianVector :=
      hset (abelianVector_infSlice_mem w i n) (abelianVector_infSlice_mem w (i + 1) n)
    have hc1 := count_infSlice_succ_eq_bal w i n (w i)
    have hc2 := congrArg (fun v : α →₀ ℕ ↦ v (w i)) heq
    simp only [List.abelianVector_apply] at hc2
    rw [hc2] at hc1
    by_contra hne
    have hif1 : (if w i = w i then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hif2 : (if w (i + n) = w i then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    omega
  exact ⟨hper, n, hn, hper⟩

/-- Every purely periodic word of period `p` has abelian complexity `1` at multiples `m * p`. -/
theorem oneSidedAbelianComplexity_mul_eq_one_of_period {w : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : ∀ i : ℕ, w (i + p) = w i) (m : ℕ) : oneSidedAbelianComplexity w (m * p) = 1 := by
  have hper_mul : ∀ k i : ℕ, w (i + k * p) = w i := fun k i ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper (i + k * p), ih]
  have hperm : ∀ i : ℕ, (infSlice w i (m * p)).Perm (infSlice w 0 (m * p)) := fun i ↦ by
    have h1p : ∀ k : ℕ, (infSlice w k p).Perm (infSlice w 0 p) := fun k ↦ by
      set r := k % p with hr_def
      have hr_lt : r < p := Nat.mod_lt k hp
      have hdiv_mod : (k / p) * p + r = k := by
        simpa [Nat.mul_comm, hr_def] using Nat.div_add_mod k p
      have hsplit₁ : infSlice w k p = infSlice w k (p - r) ++ infSlice w (k + (p - r)) r := by
        rw [← infSlice_add, show (p - r) + r = p by omega]
      have hsplit₂ : infSlice w 0 p = infSlice w 0 r ++ infSlice w r (p - r) := by
        have h0 := infSlice_add w 0 r (p - r)
        rw [Nat.zero_add, show r + (p - r) = p by omega] at h0
        exact h0
      have he1 : infSlice w k (p - r) = infSlice w r (p - r) := by
        refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
        rw [getElem_infSlice, getElem_infSlice]
        have hdiv : k + j = r + j + (k / p) * p := by omega
        rw [hdiv, hper_mul]
      have he2 : infSlice w (k + (p - r)) r = infSlice w 0 r := by
        refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
        rw [getElem_infSlice, getElem_infSlice]
        have hdiv : k + (p - r) + j = (0 + j) + (k / p + 1) * p := by
          rw [Nat.add_one_mul]; omega
        rw [hdiv, hper_mul]
      rw [hsplit₁, hsplit₂, he1, he2]
      exact List.perm_append_comm
    induction m generalizing i with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, infSlice_add, infSlice_add, Nat.zero_add]
      exact (ih i).append (h1p (i + m * p) |>.trans (h1p (m * p)).symm)
  have hlang : oneSidedAbelianVectors w (m * p) = {(infSlice w 0 (m * p)).abelianVector} := by
    ext v
    simp only [mem_oneSidedAbelianVectors_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, List.abelianVector_eq_of_perm (hperm i)],
      fun hv ↦ ⟨0, hv.symm⟩⟩
  rw [oneSidedAbelianComplexity_def, hlang, Set.ncard_singleton]

/-- A one-sided word over a finite alphabet has `oneSidedAbelianComplexity w n = 1` for some
`n ≥ 1` if and only if it is purely periodic. -/
theorem oneSidedAbelianComplexity_eq_one_iff_isPeriodicOneSided [Finite α] (w : ℕ → α) :
    (∃ n : ℕ, 1 ≤ n ∧ oneSidedAbelianComplexity w n = 1) ↔ IsPeriodicOneSided w :=
  ⟨fun ⟨_, hn, h⟩ ↦ (isPeriodicOneSided_of_oneSidedAbelianComplexity_eq_one hn h).2,
   fun ⟨p, hp, hper⟩ ↦ ⟨p, hp, by
     simpa using oneSidedAbelianComplexity_mul_eq_one_of_period hp hper 1⟩⟩

end BalanceComplexityBounds

/-! ### 4. Letter Frequencies and Rational Independence -/

section Frequencies

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Predicate asserting that `w : ℕ → α` has asymptotic letter frequency vector `f : α → ℝ`. -/
def HasLetterFrequency (w : ℕ → α) (f : α → ℝ) : Prop :=
  ∀ a : α, Tendsto (fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ)) atTop (nhds (f a))

/-- Definitional unfolding of `InfiniteWord.HasLetterFrequency`. -/
theorem hasLetterFrequency_def (w : ℕ → α) (f : α → ℝ) : HasLetterFrequency w f =
    ∀ a : α, Tendsto (fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ)) atTop (nhds (f a)) := by
  rfl

/-- Characterization of `InfiniteWord.HasLetterFrequency`. -/
@[simp, grind =]
theorem hasLetterFrequency_iff {w : ℕ → α} {f : α → ℝ} : HasLetterFrequency w f ↔
    ∀ a : α, Tendsto (fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ)) atTop (nhds (f a)) := by
  rfl

/-- Predicate asserting that all letter frequencies of `w : ℕ → α` exist. -/
def AdmitsLetterFrequencies (w : ℕ → α) : Prop := ∃ f : α → ℝ, HasLetterFrequency w f

/-- Definitional unfolding of `InfiniteWord.AdmitsLetterFrequencies`. -/
theorem admitsLetterFrequencies_def (w : ℕ → α) :
    AdmitsLetterFrequencies w = ∃ f : α → ℝ, HasLetterFrequency w f := by rfl

/-- Characterization of `InfiniteWord.AdmitsLetterFrequencies`. -/
@[simp, grind =]
theorem admitsLetterFrequencies_iff {w : ℕ → α} :
    AdmitsLetterFrequencies w ↔ ∃ f : α → ℝ, HasLetterFrequency w f := by rfl

/-- Canonical asymptotic letter frequency `f_w(a)` of `a : α` in `w : ℕ → α`. -/
noncomputable def letterFrequency (w : ℕ → α) (a : α) : ℝ :=
  limUnder atTop fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ)

/-- Definitional unfolding of `InfiniteWord.letterFrequency`. -/
theorem letterFrequency_def (w : ℕ → α) (a : α) : letterFrequency w a =
    limUnder atTop fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ) := by rfl

/-- If `w` has letter frequency `f`, then `letterFrequency w = f`. -/
theorem HasLetterFrequency.letterFrequency_eq {w : ℕ → α} {f : α → ℝ}
    (hf : HasLetterFrequency w f) : letterFrequency w = f := by
  ext a
  exact (hf a).limUnder_eq

/-- If `w` admits letter frequencies, then `letterFrequency w` is its frequency vector. -/
theorem hasLetterFrequency_letterFrequency_of_admits {w : ℕ → α}
    (hw : AdmitsLetterFrequencies w) : HasLetterFrequency w (letterFrequency w) := by
  obtain ⟨f, hf⟩ := hw
  rwa [hf.letterFrequency_eq]

/-- Letter frequencies are nonnegative. -/
theorem HasLetterFrequency.nonneg {w : ℕ → α} {f : α → ℝ} (hf : HasLetterFrequency w f) (a : α) :
    0 ≤ f a :=
  ge_of_tendsto (hf a) (Eventually.of_forall fun _ ↦ by positivity)

/-- Letter frequencies are at most `1`. -/
theorem HasLetterFrequency.le_one {w : ℕ → α} {f : α → ℝ} (hf : HasLetterFrequency w f) (a : α) :
    f a ≤ 1 :=
  le_of_tendsto (hf a) ((eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [div_le_one hn_pos]
    exact_mod_cast (List.count_le_length.trans_eq (length_infSlice w 0 n)))

/-- Over a finite alphabet `α`, letter frequencies sum to `1`. -/
theorem HasLetterFrequency.sum_eq_one [Fintype α] {w : ℕ → α} {f : α → ℝ}
    (hf : HasLetterFrequency w f) : ∑ a : α, f a = 1 := by
  have hsum : Tendsto (fun n : ℕ ↦ ∑ a : α, ((infSlice w 0 n).count a : ℝ) / (n : ℝ))
      atTop (nhds (∑ a : α, f a)) := tendsto_finset_sum_real Finset.univ fun a _ ↦ hf a
  have hconst : Tendsto (fun n : ℕ ↦ ∑ a : α, ((infSlice w 0 n).count a : ℝ) / (n : ℝ))
      atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hcnt : ∑ a : α, (infSlice w 0 n).count a = n := by
      have h1 := List.sum_abelianVector_eq_length (infSlice w 0 n)
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
      simpa only [List.abelianVector_apply, length_infSlice] using h1
    rw [hcnt, div_self hn0]
  exact tendsto_nhds_unique hsum hconst

/-- Fiberwise sum formula for letter frequencies under a finite-alphabet coding map `g : α → β`. -/
theorem HasLetterFrequency.comp [Fintype α] {w : ℕ → α} {f : α → ℝ}
    (hf : HasLetterFrequency w f) (g : α → β) :
    HasLetterFrequency (g ∘ w) (fun b ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), f a) := by
  intro b
  have hsum := tendsto_finset_sum_real (Finset.univ.filter fun a ↦ g a = b) fun a _ ↦ hf a
  refine hsum.congr (fun n ↦ ?_)
  rw [← Finset.sum_div, ← Nat.cast_sum, infSlice_comp_bal]
  congr 2
  clear hsum hf
  induction infSlice w 0 n with
  | nil => simp
  | cons x u ih =>
    simp only [List.map_cons, List.count_cons, Finset.sum_add_distrib, ih, beq_iff_eq]
    rw [Finset.sum_ite_eq]
    by_cases hxb : g x = b <;> simp [hxb]

/-- Coding preserves existence of letter frequencies over finite alphabets. -/
theorem admitsLetterFrequencies_comp [Finite α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w)
    (g : α → β) : AdmitsLetterFrequencies (g ∘ w) := by
  have := Fintype.ofFinite α
  obtain ⟨_, hf⟩ := hw
  exact ⟨_, hf.comp g⟩

/-- Fiberwise formula for `letterFrequency (g ∘ w)`. -/
theorem letterFrequency_comp [Fintype α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w)
    (g : α → β) (b : β) :
    letterFrequency (g ∘ w) b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), letterFrequency w a := by
  rw [((hasLetterFrequency_letterFrequency_of_admits hw).comp g).letterFrequency_eq]

/-- Equivalence invariance of `AdmitsLetterFrequencies`. -/
theorem admitsLetterFrequencies_comp_equiv [Finite α] [Finite β] (e : α ≃ β) (w : ℕ → α) :
    AdmitsLetterFrequencies (e ∘ w) ↔ AdmitsLetterFrequencies w := by
  refine ⟨fun h ↦ ?_, fun h ↦ admitsLetterFrequencies_comp h e⟩
  have heq : (e.symm ∘ (e ∘ w)) = w := by ext n; simp
  rw [← heq]
  exact admitsLetterFrequencies_comp h e.symm

/-- For an equivalence `e : α ≃ β`, `letterFrequency (e ∘ w) (e a) = letterFrequency w a`. -/
theorem letterFrequency_comp_equiv [Finite α] (e : α ≃ β) {w : ℕ → α}
    (hw : AdmitsLetterFrequencies w) (a : α) :
    letterFrequency (e ∘ w) (e a) = letterFrequency w a := by
  have := Fintype.ofFinite α
  rw [letterFrequency_comp hw]
  rw [Finset.sum_eq_single a]
  · intro x _ hxa
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact absurd (e.injective (by simp_all)) hxa
  · simp

omit [DecidableEq α] in
private lemma eventually_periodic_shift_mul {w : ℕ → α} {p N₀ : ℕ}
    (hper : ∀ i ≥ N₀, w (i + p) = w i) (m i : ℕ) (hi : N₀ ≤ i) : w (i + m * p) = w i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]

private lemma count_infSlice_add_mul_period {w : ℕ → α} {p N₀ : ℕ}
    (hper : ∀ i ≥ N₀, w (i + p) = w i) (a : α) (m : ℕ) :
    (infSlice w 0 (N₀ + m * p)).count a =
      (infSlice w 0 N₀).count a + m * (infSlice w N₀ p).count a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : infSlice w 0 (N₀ + (m + 1) * p) =
        infSlice w 0 (N₀ + m * p) ++ infSlice w (N₀ + m * p) p := by
      rw [Nat.succ_mul, ← Nat.add_assoc, infSlice_add, Nat.zero_add]
    have hblk : infSlice w (N₀ + m * p) p = infSlice w N₀ p := by
      refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
      simp only [getElem_infSlice]
      rw [show N₀ + m * p + j = (N₀ + j) + m * p by omega]
      exact eventually_periodic_shift_mul hper m (N₀ + j) (by omega)
    rw [hsplit, List.count_append, hblk, ih, Nat.succ_mul]; omega

/-- Every eventually periodic one-sided word admits rational letter frequencies. -/
theorem exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided {w : ℕ → α}
    (hw : IsEventuallyPeriodicOneSided w) :
    AdmitsLetterFrequencies w ∧ ∀ a : α, ∃ q : ℚ, letterFrequency w a = (q : ℝ) := by
  obtain ⟨p, hp, N₀, hper⟩ := hw
  let qf : α → ℚ := fun a ↦ ((infSlice w N₀ p).count a : ℚ) / (p : ℚ)
  have hf : HasLetterFrequency w (fun a ↦ (qf a : ℝ)) := by
    intro a
    rw [Metric.tendsto_atTop]
    intro ε hε
    set c := (infSlice w N₀ p).count a with hc_def
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
    have hc_le : c ≤ p := List.count_le_length.trans_eq (length_infSlice w N₀ p)
    let K : ℕ := 2 * (N₀ + p)
    obtain ⟨M, hM⟩ := exists_nat_gt ((K : ℝ) / ε)
    refine ⟨max (N₀ + p) (M + 1), fun n hn ↦ ?_⟩
    have hn1 : N₀ + p ≤ n := (le_max_left _ _).trans hn
    have hn2 : M + 1 ≤ n := (le_max_right _ _).trans hn
    set m : ℕ := (n - N₀) / p with hm_def
    set r : ℕ := (n - N₀) % p with hr_def
    have hdiv_mod : m * p + r = n - N₀ := by
      simpa [Nat.mul_comm, hm_def, hr_def] using Nat.div_add_mod (n - N₀) p
    have hdecomp : n = N₀ + m * p + r := by omega
    have hr : r < p := Nat.mod_lt _ hp
    have hcnt_lo : (infSlice w 0 (N₀ + m * p)).count a ≤ (infSlice w 0 n).count a := by
      have hsp := infSlice_add w 0 (N₀ + m * p) r
      rw [Nat.zero_add, ← hdecomp] at hsp
      rw [hsp, List.count_append]
      omega
    have hcnt_hi : (infSlice w 0 n).count a ≤ (infSlice w 0 (N₀ + m * p)).count a + p := by
      have hsp := infSlice_add w 0 (N₀ + m * p) r
      rw [Nat.zero_add, ← hdecomp] at hsp
      rw [hsp, List.count_append]
      have : (infSlice w (N₀ + m * p) r).count a ≤ r :=
        List.count_le_length.trans_eq (length_infSlice _ _ _)
      omega
    rw [count_infSlice_add_mul_period hper a m, ← hc_def] at hcnt_lo hcnt_hi
    have hm_rel : (m : ℝ) * (p : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (m : ℝ) * (p : ℝ) + N₀ + p := by
      have : m * p ≤ n ∧ n ≤ m * p + N₀ + p := by omega
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have hnum_bound :
        |((infSlice w 0 n).count a : ℝ) - (n : ℝ) * (qf a : ℝ)| ≤ (N₀ + p : ℝ) := by
      have hqf_real : (qf a : ℝ) = (c : ℝ) / (p : ℝ) := by dsimp [qf, c]; push_cast; rfl
      rw [hqf_real, abs_le]
      have hmc : (m : ℝ) * (p : ℝ) * ((c : ℝ) / (p : ℝ)) = (m : ℝ) * (c : ℝ) := by
        field_simp [hp_pos.ne']
      have hnc_lo : (n : ℝ) * ((c : ℝ) / (p : ℝ)) ≥ (m : ℝ) * (c : ℝ) := by
        rw [← hmc]
        exact mul_le_mul_of_nonneg_right hm_rel.1 (by positivity)
      have hnc_hi : (n : ℝ) * ((c : ℝ) / (p : ℝ)) ≤ (m : ℝ) * (c : ℝ) + (N₀ + p : ℝ) := by
        have h1 : (n : ℝ) * ((c : ℝ) / (p : ℝ)) ≤
            ((m : ℝ) * (p : ℝ) + N₀ + p) * ((c : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_rel.2 (by positivity)
        have hcp : (c : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).2 (by exact_mod_cast hc_le)
        nlinarith [hmc, show (0 : ℝ) ≤ N₀ + p by positivity]
      have hc1 : (infSlice w 0 N₀).count a ≤ N₀ :=
        List.count_le_length.trans_eq (length_infSlice w 0 N₀)
      have hlo : (m : ℝ) * (c : ℝ) ≤ ((infSlice w 0 n).count a : ℝ) := by
        exact_mod_cast (by omega : m * c ≤ (infSlice w 0 n).count a)
      have hhi : ((infSlice w 0 n).count a : ℝ) ≤ (N₀ : ℝ) + (m : ℝ) * (c : ℝ) + (p : ℝ) := by
        exact_mod_cast (by omega : (infSlice w 0 n).count a ≤ N₀ + m * c + p)
      constructor <;> linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    rw [Real.dist_eq]
    have hdiv_lt : (N₀ + p : ℝ) / (n : ℝ) < ε := by
      have hnM : (K : ℝ) / ε < (n : ℝ) := by
        have h1 : (M : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : M < n)
        linarith
      have hKp : (N₀ + p : ℝ) < (K : ℝ) := by
        have hposK : 1 ≤ N₀ + p := by omega
        dsimp [K]; push_cast; linarith
      rw [div_lt_iff₀ hn_pos]
      calc (N₀ + p : ℝ) < (K : ℝ) := hKp
        _ = ((K : ℝ) / ε) * ε := by field_simp [hε.ne']
        _ < (n : ℝ) * ε := mul_lt_mul_of_pos_right hnM hε
        _ = ε * (n : ℝ) := mul_comm _ _
    have hdiff : (((infSlice w 0 n).count a : ℝ) / (n : ℝ) - (qf a : ℝ)) =
        (((infSlice w 0 n).count a : ℝ) - (n : ℝ) * (qf a : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hn_pos]
    exact (div_le_div_of_nonneg_right hnum_bound hn_pos.le).trans_lt hdiv_lt
  exact ⟨⟨_, hf⟩, fun a ↦ ⟨qf a, congrFun hf.letterFrequency_eq a⟩⟩

/-- A word `w : ℕ → α` has rationally independent letter frequencies if its letter frequencies
exist and are `ℚ`-linearly independent in `ℝ`. -/
def HasRationallyIndependentFrequencies (w : ℕ → α) : Prop :=
  AdmitsLetterFrequencies w ∧ LinearIndependent ℚ (letterFrequency w)

/-- Definitional unfolding of `InfiniteWord.HasRationallyIndependentFrequencies`. -/
theorem hasRationallyIndependentFrequencies_def (w : ℕ → α) :
    HasRationallyIndependentFrequencies w =
      (AdmitsLetterFrequencies w ∧ LinearIndependent ℚ (letterFrequency w)) := by rfl

/-- Characterization of `InfiniteWord.HasRationallyIndependentFrequencies`. -/
@[simp, grind =]
theorem hasRationallyIndependentFrequencies_iff {w : ℕ → α} :
    HasRationallyIndependentFrequencies w ↔
      AdmitsLetterFrequencies w ∧ LinearIndependent ℚ (letterFrequency w) := by rfl

/-- Equivalence invariance of `HasRationallyIndependentFrequencies`. -/
theorem hasRationallyIndependentFrequencies_comp_equiv [Finite α] [Finite β]
    (e : α ≃ β) (w : ℕ → α) :
    HasRationallyIndependentFrequencies (e ∘ w) ↔ HasRationallyIndependentFrequencies w := by
  simp only [hasRationallyIndependentFrequencies_iff, admitsLetterFrequencies_comp_equiv]
  refine and_congr_right fun hw ↦ ?_
  have hfreq : letterFrequency (e ∘ w) ∘ e = letterFrequency w := by
    ext a; exact letterFrequency_comp_equiv e hw a
  exact (linearIndependent_equiv' (R := ℚ) e hfreq).symm

omit [DecidableEq α] in
/-- If `f : α → ℝ` satisfies `∑ a, f a = 1` over a finite alphabet of size `≥ 2` and at least one
coordinate `f a₀` is rational, then `f` is `ℚ`-linearly dependent. -/
theorem not_linearIndependent_rat_of_sum_eq_one_of_exists_rat [Fintype α] {f : α → ℝ}
    (hcard : 2 ≤ Fintype.card α) (hsum : ∑ a : α, f a = 1)
    (hrat : ∃ a : α, ¬ Irrational (f a)) : ¬ LinearIndependent ℚ f := by
  classical
  obtain ⟨a₀, ha₀⟩ := hrat
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational ha₀
  intro hli
  rw [Fintype.linearIndependent_iff] at hli
  have h1 : ∃ b : α, b ≠ a₀ := by
    have hlt : 1 < (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
    obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.1 hlt
    by_cases hx : x = a₀
    · exact ⟨y, hx ▸ hxy.symm⟩
    · exact ⟨x, hx⟩
  obtain ⟨b, hba⟩ := h1
  by_cases hq0 : q = 0
  · have hfa : f a₀ = 0 := by rw [hq, hq0, Rat.cast_zero]
    have hsum0 : ∑ a : α, (if a = a₀ then (1 : ℚ) else 0) • f a = 0 := by
      rw [Fintype.sum_eq_single a₀]
      · simp [hfa]
      · intro x hx; simp [hx]
    have hg := hli (fun a ↦ if a = a₀ then (1 : ℚ) else 0) hsum0 a₀
    simp at hg
  · let c : α → ℚ := fun a ↦ if a = a₀ then q - 1 else q
    have hcomb : ∑ a : α, c a • f a = 0 := by
      have hsp : ∑ a : α, c a • f a = (q - 1) • f a₀ + ∑ a ∈ Finset.univ.erase a₀, q • f a := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
        congr 1
        · simp [c]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp [c, Finset.ne_of_mem_erase ha]
      rw [hsp]
      have her : ∑ a ∈ Finset.univ.erase a₀, q • f a = (q : ℝ) * (1 - f a₀) := by
        have hs := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)
        rw [hsum] at hs
        have hrest : ∑ a ∈ Finset.univ.erase a₀, f a = 1 - f a₀ := by linarith
        have hmul : ∑ a ∈ Finset.univ.erase a₀, q • f a =
            (q : ℝ) * ∑ a ∈ Finset.univ.erase a₀, f a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Rat.smul_def _ _
        rw [hmul, hrest]
      rw [her, Rat.smul_def, hq]
      push_cast
      ring
    have hcb := hli c hcomb b
    simp only [c, hba, ↓reduceIte] at hcb
    exact hq0 hcb

/-- Over an alphabet of size `≥ 2`, an eventually periodic word cannot have rationally independent
letter frequencies. -/
theorem not_hasRationallyIndependentFrequencies_of_isEventuallyPeriodicOneSided [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {w : ℕ → α} (hw : IsEventuallyPeriodicOneSided w) :
    ¬ HasRationallyIndependentFrequencies w := by
  intro ⟨hadm, hli⟩
  obtain ⟨_, hrat⟩ := exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided hw
  have hne : Nonempty α := ⟨w 0⟩
  obtain ⟨a₀⟩ := hne
  have hsum := (hasLetterFrequency_letterFrequency_of_admits hadm).sum_eq_one
  exact not_linearIndependent_rat_of_sum_eq_one_of_exists_rat hcard hsum
    ⟨a₀, fun hirr ↦ by obtain ⟨q, hq⟩ := hrat a₀; exact hirr ⟨q, hq.symm⟩⟩ hli

end Frequencies

/-! ### 5. Concrete Witnesses -/

section Witnesses

private def altBool (n : ℕ) : Bool := decide (n % 2 = 0)

private lemma infSlice_altBool_even (i m : ℕ) :
    (infSlice altBool i (2 * m)).abelianVector =
      (infSlice altBool 0 (2 * m)).abelianVector := by
  have hper : ∀ k : ℕ, altBool (k + 2) = altBool k := fun k ↦ by simp [altBool]
  exact List.abelianVector_eq_of_perm (by
    have h1 := oneSidedAbelianComplexity_mul_eq_one_of_period (w := altBool) (p := 2)
      (by decide) hper m
    have hset : (oneSidedAbelianVectors altBool (m * 2)).Subsingleton := fun _ hx _ hy ↦
      (Set.ncard_le_one_iff (oneSidedAbelianVectors_finite altBool _)).1
        (by rw [← oneSidedAbelianComplexity_def]; omega) hx hy
    rw [mul_comm] at hset
    exact List.abelianVector_eq_iff_perm.1
      (hset (abelianVector_infSlice_mem altBool i (2 * m))
        (abelianVector_infSlice_mem altBool 0 (2 * m))))

/-- The alternating binary word has abelian complexity `1` at even lengths and `2` at odd
lengths, is `1`-balanced, and does not have rationally independent frequencies. -/
theorem altBool_witness_properties :
    (∀ m : ℕ, oneSidedAbelianComplexity (fun n : ℕ ↦ decide (n % 2 = 0)) (2 * m) = 1) ∧
    (∀ m : ℕ, oneSidedAbelianComplexity (fun n : ℕ ↦ decide (n % 2 = 0)) (2 * m + 1) = 2) ∧
    IsBalancedWord (fun n : ℕ ↦ decide (n % 2 = 0)) 1 ∧
    ¬ HasRationallyIndependentFrequencies (fun n : ℕ ↦ decide (n % 2 = 0)) := by
  have hper : ∀ k : ℕ, altBool (k + 2) = altBool k := fun k ↦ by simp [altBool]
  have hev : ∀ m : ℕ, oneSidedAbelianComplexity altBool (2 * m) = 1 := fun m ↦ by
    simpa [Nat.mul_comm] using
      oneSidedAbelianComplexity_mul_eq_one_of_period (w := altBool) (p := 2) (by decide) hper m
  have hodd : ∀ m : ℕ, oneSidedAbelianComplexity altBool (2 * m + 1) = 2 := fun m ↦ by
    have hlang : oneSidedAbelianVectors altBool (2 * m + 1) =
        {(infSlice altBool 0 (2 * m + 1)).abelianVector,
          (infSlice altBool 1 (2 * m + 1)).abelianVector} := by
      ext v
      simp only [mem_oneSidedAbelianVectors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        have hsplit : ∀ k : ℕ, infSlice altBool k (2 * m + 1) =
            infSlice altBool k (2 * m) ++ [altBool (k + 2 * m)] := fun k ↦ by
          simpa [infSlice_one] using infSlice_add altBool k (2 * m) 1
        rw [hsplit i, List.abelianVector_append, infSlice_altBool_even i m]
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi
        · left
          rw [hsplit 0, List.abelianVector_append]
          congr 2
          simp [altBool, hi]
        · right
          rw [hsplit 1, List.abelianVector_append, infSlice_altBool_even 1 m]
          congr 2
          simp [altBool, hi]
      · rintro (h | h) <;> [exact ⟨0, h.symm⟩; exact ⟨1, h.symm⟩]
    have hne : (infSlice altBool 0 (2 * m + 1)).abelianVector ≠
        (infSlice altBool 1 (2 * m + 1)).abelianVector := by
      intro h
      have hc := congrArg (fun v : Bool →₀ ℕ ↦ v true) h
      simp only [List.abelianVector_apply] at hc
      have h0 : (infSlice altBool 0 (2 * m + 1)).count true = m + 1 := by
        clear h hc hlang
        induction m with
        | zero => simp [altBool]
        | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, infSlice_add, List.count_append,
            ih, Nat.zero_add]
          have h2 : infSlice altBool (2 * m + 1) 2 = [false, true] := by
            refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
            simp only [length_infSlice] at hj
            interval_cases j <;> simp [altBool, Nat.add_mod]
          rw [h2]
          rfl
      have h1 : (infSlice altBool 1 (2 * m + 1)).count true = m := by
        clear h hc hlang h0
        induction m with
        | zero => simp [altBool]
        | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, infSlice_add, List.count_append,
            ih]
          have h2 : infSlice altBool (1 + (2 * m + 1)) 2 = [true, false] := by
            refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
            simp only [length_infSlice] at hj
            interval_cases j <;> simp [altBool, Nat.add_mod]
          rw [h2]
          rfl
      omega
    rw [oneSidedAbelianComplexity_def, hlang, Set.ncard_pair hne]
  have hbal : IsBalancedWord altBool 1 :=
    isBalancedWord_of_oneSidedAbelianComplexity_le fun n _ ↦ by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [hev m]; omega
    · rw [hodd m]
  have hri : ¬ HasRationallyIndependentFrequencies altBool :=
    not_hasRationallyIndependentFrequencies_of_isEventuallyPeriodicOneSided (by decide)
      ⟨2, by decide, 0, fun i _ ↦ hper i⟩
  exact ⟨hev, hodd, hbal, hri⟩

end Witnesses

end InfiniteWord
