module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev

/-!
# Gowers Box Norms and Generalized von Neumann Inequality

This module develops Gowers box norms on finite product spaces `∀ i : ι, X i` and proves the
generalized von Neumann inequality (`Finset.norm_avg_prod_le_boxNorm`):

1. **Box norm**: `Finset.boxNormAvg f` and `Finset.boxNorm f = ((boxNormAvg f).re) ^ ((2 ^ |ι|)⁻¹)`.
2. **Splitting & positivity**: `Finset.boxNormAvg_splitAt`, `Finset.boxNormAvg_reindex`,
   `Finset.boxNormAvg_empty`, `Finset.boxNormAvg_unique`, and `[Nonempty ι]` bounds.
3. **Algebraic API**: `Finset.boxNorm_pow_two_pow`, `Finset.boxNorm_of_card_eq_one`, homogeneity,
   conjugation, constant evaluation, `1`-boundedness, and `Finset.boxNormAvg_cexp`.
4. **Generalized von Neumann**: `Finset.norm_avg_prod_pow_le_boxNormAvg_re`,
   `Finset.norm_avg_prod_le_boxNorm`, and `Finset.norm_sum_prod_le_card_mul_boxNorm`.
5. **Witnesses**: evaluations and a nontrivial witness on `Fin 1 → Bool` and `Fin 2 → Bool`.

## Main declarations

* `Finset.boxNormAvg`, `Finset.boxNormAvg_def`, `Finset.boxNorm`, `Finset.boxNorm_def`
* `Finset.boxNormAvg_empty`, `Finset.boxNormAvg_unique`, `Finset.boxNormAvg_splitAt`,
  `Finset.boxNormAvg_reindex`
* `Finset.boxNormAvg_im_eq_zero`, `Finset.boxNormAvg_re_nonneg`, `Finset.boxNormAvg_eq_re`,
  `Finset.boxNorm_nonneg`, `Finset.boxNorm_pow_two_pow`, `Finset.boxNorm_unique`,
  `Finset.boxNorm_of_card_eq_one`
* `Finset.boxNorm_zero`, `Finset.boxNorm_neg`, `Finset.boxNorm_const_mul`, `Finset.boxNorm_smul`,
  `Finset.boxNorm_conj`, `Finset.boxNorm_const`, `Finset.boxNorm_le_one`, `Finset.boxNormAvg_cexp`
* `Finset.norm_avg_prod_pow_le_boxNormAvg_re`, `Finset.norm_avg_prod_le_boxNorm`,
  `Finset.norm_sum_prod_le_card_mul_boxNorm`
* `Finset.boxNorm_fin_one_bool_witness`, `Finset.boxNorm_fin_two_bool_witness`,
  `Finset.boxNorm_fin_two_bool_complex_witness`, `Finset.norm_avg_prod_le_boxNorm_fin_two_witness`

## References

* Ben Green, *Waring's problem with restricted digits*, arXiv:2309.09383 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Finset

section BoxNormDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- The `2 ^ |ι|`-th power of the Gowers box norm of `f : (∀ i, X i) → ℂ`, defined as the
normalized double sum over `x₀, x₁ : ∀ i, X i` of `∏ ω : ι → Bool, C^{|ω|} f(x_ω)`, where `C` is
complex conjugation and `|ω|` is the number of `true` coordinates of `ω`. -/
noncomputable def boxNormAvg (f : (∀ i, X i) → ℂ) : ℂ :=
  ((Fintype.card (∀ i, X i) : ℂ) ^ 2)⁻¹ *
    ∑ x₀ : ∀ i, X i, ∑ x₁ : ∀ i, X i,
      ∏ ω : ι → Bool,
        if Odd #(Finset.univ.filter fun i ↦ ω i = true)
        then starRingEnd ℂ (f fun i ↦ if ω i then x₁ i else x₀ i)
        else f fun i ↦ if ω i then x₁ i else x₀ i

/-- Definitional unfolding of `Finset.boxNormAvg`. -/
theorem boxNormAvg_def (f : (∀ i, X i) → ℂ) :
    boxNormAvg f =
      ((Fintype.card (∀ i, X i) : ℂ) ^ 2)⁻¹ *
        ∑ x₀ : ∀ i, X i, ∑ x₁ : ∀ i, X i,
          ∏ ω : ι → Bool,
            if Odd #(Finset.univ.filter fun i ↦ ω i = true)
            then starRingEnd ℂ (f fun i ↦ if ω i then x₁ i else x₀ i)
            else f fun i ↦ if ω i then x₁ i else x₀ i :=
  rfl

/-- The Gowers box norm of `f : (∀ i, X i) → ℂ`, defined as `((boxNormAvg f).re) ^ ((2 ^ |ι|)⁻¹)`.
For nonempty `ι`, `boxNormAvg f` is real and nonnegative, so this is the unique nonnegative
`2 ^ |ι|`-th root of `boxNormAvg f`. -/
noncomputable def boxNorm (f : (∀ i, X i) → ℂ) : ℝ :=
  (boxNormAvg f).re ^ ((2 ^ Fintype.card ι : ℝ)⁻¹)

/-- Definitional unfolding of `Finset.boxNorm`. -/
theorem boxNorm_def (f : (∀ i, X i) → ℂ) :
    boxNorm f = (boxNormAvg f).re ^ ((2 ^ Fintype.card ι : ℝ)⁻¹) :=
  rfl

end BoxNormDefs

/-! ### Private algebraic and splitting helpers -/

section Helpers

private def conjIfOdd (k : ℕ) : ℂ →+* ℂ :=
  if Odd k then starRingEnd ℂ else RingHom.id ℂ

private lemma conjIfOdd_apply (k : ℕ) (z : ℂ) :
    (if Odd k then starRingEnd ℂ z else z) = conjIfOdd k z := by
  by_cases hk : Odd k <;> simp [conjIfOdd, hk]

private lemma conjIfOdd_one_add (k : ℕ) (z : ℂ) :
    conjIfOdd (1 + k) z = conjIfOdd k (starRingEnd ℂ z) := by
  cases Nat.even_or_odd k with
  | inl hk =>
    have h1 : Odd (1 + k) := by simpa [add_comm] using hk.add_one
    simp [conjIfOdd, h1, Nat.not_odd_iff_even.mpr hk]
  | inr hk =>
    have h1 : ¬ Odd (1 + k) := Nat.not_odd_iff_even.mpr (by simpa [add_comm] using hk.add_one)
    simp [conjIfOdd, hk, h1]

private lemma norm_conjIfOdd (k : ℕ) (z : ℂ) : ‖conjIfOdd k z‖ = ‖z‖ := by
  by_cases hk : Odd k <;> simp [conjIfOdd, hk]

private lemma conjIfOdd_conj (k : ℕ) (z : ℂ) :
    conjIfOdd k (starRingEnd ℂ z) = starRingEnd ℂ (conjIfOdd k z) := by
  by_cases hk : Odd k <;> simp [conjIfOdd, hk]

private lemma card_filter_true_splitAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι) (b : Bool) (ω' : {j : ι // j ≠ α} → Bool) :
    #(Finset.univ.filter fun i ↦ (Equiv.funSplitAt α Bool).symm (b, ω') i = true) =
      (if b = true then 1 else 0) +
        #(Finset.univ.filter fun j : {j : ι // j ≠ α} ↦ ω' j = true) := by
  rw [Finset.card_filter, Finset.card_filter]
  have hsum := Fintype.sum_equiv (Equiv.optionSubtypeNe α)
    (fun o : Option {j : ι // j ≠ α} ↦
      if (Equiv.funSplitAt α Bool).symm (b, ω') (Equiv.optionSubtypeNe α o) = true then 1 else 0)
    (fun i : ι ↦ if (Equiv.funSplitAt α Bool).symm (b, ω') i = true then 1 else 0) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_option]
  simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]
  congr 1
  · simp [Equiv.funSplitAt]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [Equiv.funSplitAt, j.property]

private lemma piSplitAt_choose {ι : Type*} [DecidableEq ι] {X : ι → Type*} (α : ι)
    (a₀ a₁ : X α) (y₀ y₁ : ∀ j : {j : ι // j ≠ α}, X j.val)
    (b : Bool) (ω' : {j : ι // j ≠ α} → Bool) :
    (fun i ↦
      if (Equiv.funSplitAt α Bool).symm (b, ω') i
      then (Equiv.piSplitAt α X).symm (a₁, y₁) i
      else (Equiv.piSplitAt α X).symm (a₀, y₀) i) =
      (Equiv.piSplitAt α X).symm
        (if b then a₁ else a₀, fun j ↦ if ω' j then y₁ j else y₀ j) := by
  ext i; by_cases hi : i = α
  · subst hi; cases b <;> simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, hi]

private lemma avg_pow_two_pow_le {β : Type*} (s : Finset β) (u : β → ℝ)
    (hu : ∀ b ∈ s, 0 ≤ u b) :
    ∀ m : ℕ, ((#s : ℝ)⁻¹ * ∑ b ∈ s, u b) ^ (2 ^ m) ≤ (#s : ℝ)⁻¹ * ∑ b ∈ s, u b ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    have ih := avg_pow_two_pow_le s u hu m
    have hnn : 0 ≤ (#s : ℝ)⁻¹ * ∑ b ∈ s, u b :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hu)
    have hcs : (∑ b ∈ s, u b ^ (2 ^ m)) ^ 2 ≤ (#s : ℝ) * ∑ b ∈ s, (u b ^ (2 ^ m)) ^ 2 := by
      simpa using _root_.sq_sum_le_card_mul_sum_sq (s := s) (f := fun b ↦ u b ^ (2 ^ m))
    calc
      ((#s : ℝ)⁻¹ * ∑ b ∈ s, u b) ^ (2 ^ (m + 1))
          = (((#s : ℝ)⁻¹ * ∑ b ∈ s, u b) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ((#s : ℝ)⁻¹ * ∑ b ∈ s, u b ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ (pow_nonneg hnn _) ih 2
      _ = ((#s : ℝ) ^ 2)⁻¹ * (∑ b ∈ s, u b ^ (2 ^ m)) ^ 2 := by ring
      _ ≤ ((#s : ℝ) ^ 2)⁻¹ * ((#s : ℝ) * ∑ b ∈ s, (u b ^ (2 ^ m)) ^ 2) := by gcongr
      _ = (#s : ℝ)⁻¹ * ∑ b ∈ s, u b ^ (2 ^ (m + 1)) := by
            by_cases hcard : #s = 0
            · simp [Finset.card_eq_zero.mp hcard]
            · have hcardR : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
              simp_rw [← pow_mul, ← pow_succ]; field_simp

end Helpers

/-! ### Structural evaluations and coordinate splitting -/

section Structural

/-- On an empty index type `ι`, `Finset.boxNormAvg f` reduces to the single value
`f isEmptyElim` (which need not be real). -/
@[simp]
theorem boxNormAvg_empty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) :
    boxNormAvg f = f isEmptyElim := by
  have hcard : Fintype.card (∀ i, X i) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨isEmptyElim, fun x ↦ funext fun i ↦ isEmptyElim i⟩
  rw [boxNormAvg_def, hcard]
  simp only [Nat.cast_one, one_pow, inv_one, one_mul, Fintype.sum_unique, Fintype.prod_unique,
    Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.not_odd_zero, ↓reduceIte]
  congr 1; exact funext fun i ↦ isEmptyElim i

/-- On a singleton index type `[Unique ι]`, `Finset.boxNormAvg f` equals the squared norm of
the average of `f`. -/
theorem boxNormAvg_unique {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) :
    boxNormAvg f =
      ((‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, f x‖ ^ 2 : ℝ) : ℂ) := by
  let ω₀ : ι → Bool := fun _ ↦ false; let ω₁ : ι → Bool := fun _ ↦ true
  have hω_univ : (Finset.univ : Finset (ι → Bool)) = {ω₀, ω₁} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : ω (default : ι) with
    | false => left; ext i; rw [Unique.eq_default i]; exact h
    | true => right; ext i; rw [Unique.eq_default i]; exact h
  have hne : ω₀ ≠ ω₁ := fun h ↦ by simpa [ω₀, ω₁] using congrFun h (default : ι)
  have hcard₀ : #(Finset.univ.filter fun i : ι ↦ ω₀ i = true) = 0 := by simp [ω₀]
  have hcard₁ : #(Finset.univ.filter fun i : ι ↦ ω₁ i = true) = 1 := by simp [ω₁, Unique.eq_default]
  have hprod : ∀ x₀ x₁ : ∀ i, X i,
      (∏ ω : ι → Bool,
        if Odd #(Finset.univ.filter fun i ↦ ω i = true)
        then starRingEnd ℂ (f fun i ↦ if ω i then x₁ i else x₀ i)
        else f fun i ↦ if ω i then x₁ i else x₀ i) = f x₀ * starRingEnd ℂ (f x₁) := fun x₀ x₁ ↦ by
    rw [hω_univ, Finset.prod_pair hne, hcard₀, hcard₁]
    simp only [Nat.not_odd_zero, ↓reduceIte, odd_one]
    rfl
  rw [boxNormAvg_def]; simp_rw [hprod]
  calc
    ((Fintype.card (∀ i, X i) : ℂ) ^ 2)⁻¹ * ∑ x₀ : ∀ i, X i, ∑ x₁ : ∀ i, X i,
        f x₀ * starRingEnd ℂ (f x₁)
        = ((Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x₀ : ∀ i, X i, f x₀) *
            starRingEnd ℂ ((Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x₁ : ∀ i, X i, f x₁) := by
          simp only [map_mul, map_inv₀, map_natCast, map_sum]
          rw [mul_mul_mul_comm, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ((‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Coordinate splitting of `Finset.boxNormAvg`: choosing `α : ι` expresses `boxNormAvg f` as
the normalized double average over `a₀, a₁ : X α` of `boxNormAvg` of the conjugated slice
product on `{j : ι // j ≠ α}`. -/
theorem boxNormAvg_splitAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (α : ι) (f : (∀ i, X i) → ℂ) :
    boxNormAvg f =
      ((Fintype.card (X α) : ℂ) ^ 2)⁻¹ *
        ∑ a₀ : X α, ∑ a₁ : X α,
          boxNormAvg (fun y : ∀ j : {j : ι // j ≠ α}, X j.val ↦
            f ((Equiv.piSplitAt α X).symm (a₀, y)) *
              starRingEnd ℂ (f ((Equiv.piSplitAt α X).symm (a₁, y)))) := by
  let ι' := {j : ι // j ≠ α}
  let X' : ι' → Type _ := fun j ↦ X j.val
  let eX : (∀ i, X i) ≃ X α × (∀ j : ι', X' j) := Equiv.piSplitAt α X
  let eω : (ι → Bool) ≃ Bool × (ι' → Bool) := Equiv.funSplitAt α Bool
  have hcard : (Fintype.card (∀ i, X i) : ℂ) =
      (Fintype.card (X α) : ℂ) * (Fintype.card (∀ j : ι', X' j) : ℂ) := by
    have hc : Fintype.card (∀ i, X i) = Fintype.card (X α) * Fintype.card (∀ j : ι', X' j) := by
      rw [Fintype.card_congr eX, Fintype.card_prod]
    exact_mod_cast hc
  have hprod : ∀ (a₀ a₁ : X α) (y₀ y₁ : ∀ j : ι', X' j),
      (∏ ω : ι → Bool, conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true)
        (f fun i ↦ if ω i then eX.symm (a₁, y₁) i else eX.symm (a₀, y₀) i)) =
        ∏ ω' : ι' → Bool, conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true)
          (f (eX.symm (a₀, fun j ↦ if ω' j then y₁ j else y₀ j)) *
            starRingEnd ℂ (f (eX.symm (a₁, fun j ↦ if ω' j then y₁ j else y₀ j)))) := by
    intro a₀ a₁ y₀ y₁
    have heω := Fintype.prod_equiv eω.symm
      (fun p : Bool × (ι' → Bool) ↦ conjIfOdd #(Finset.univ.filter fun i ↦ eω.symm p i = true)
        (f fun i ↦ if eω.symm p i then eX.symm (a₁, y₁) i else eX.symm (a₀, y₀) i))
      (fun ω : ι → Bool ↦ conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true)
        (f fun i ↦ if ω i then eX.symm (a₁, y₁) i else eX.symm (a₀, y₀) i)) (fun _ ↦ rfl)
    rw [← heω, Fintype.prod_prod_type, Fintype.prod_bool]
    have ht : ∀ ω' : ι' → Bool,
        conjIfOdd #(Finset.univ.filter fun i ↦ eω.symm (true, ω') i = true)
          (f fun i ↦ if eω.symm (true, ω') i then eX.symm (a₁, y₁) i else eX.symm (a₀, y₀) i) =
          conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true)
            (starRingEnd ℂ (f (eX.symm (a₁, fun j ↦ if ω' j then y₁ j else y₀ j)))) := fun ω' ↦ by
      rw [card_filter_true_splitAt α true ω', show (if true = true then 1 else 0) = 1 from rfl,
        conjIfOdd_one_add, piSplitAt_choose]; rfl
    have hf : ∀ ω' : ι' → Bool,
        conjIfOdd #(Finset.univ.filter fun i ↦ eω.symm (false, ω') i = true)
          (f fun i ↦ if eω.symm (false, ω') i then eX.symm (a₁, y₁) i else eX.symm (a₀, y₀) i) =
          conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true)
            (f (eX.symm (a₀, fun j ↦ if ω' j then y₁ j else y₀ j))) := fun ω' ↦ by
      rw [card_filter_true_splitAt α false ω', show (if false = true then 1 else 0) = 0 from rfl,
        zero_add, piSplitAt_choose]; rfl
    simp_rw [ht, hf]; rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ω' _ ↦ (map_mul _ _ _).symm
  let F : (∀ i, X i) → (∀ i, X i) → ℂ := fun x₀ x₁ ↦
    ∏ ω : ι → Bool, conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true)
      (f fun i ↦ if ω i then x₁ i else x₀ i)
  have hsum₀ : (∑ x₀ : ∀ i, X i, ∑ x₁ : ∀ i, X i, F x₀ x₁) =
      ∑ p₀ : X α × (∀ j : ι', X' j), ∑ p₁ : X α × (∀ j : ι', X' j),
        F (eX.symm p₀) (eX.symm p₁) := by
    rw [← Fintype.sum_equiv eX.symm _ (fun x₀ ↦ ∑ x₁, F x₀ x₁) fun _ ↦ rfl]
    exact Finset.sum_congr rfl fun p₀ _ ↦
      (Fintype.sum_equiv eX.symm _ (fun x₁ ↦ F (eX.symm p₀) x₁) fun _ ↦ rfl).symm
  rw [boxNormAvg_def]; simp_rw [conjIfOdd_apply]
  change ((Fintype.card (∀ i, X i) : ℂ) ^ 2)⁻¹ * ∑ x₀, ∑ x₁, F x₀ x₁ = _
  rw [hsum₀]; simp_rw [Fintype.sum_prod_type]
  have hrearrange :
      (∑ x : X α, ∑ y : ∀ j : ι', X' j, ∑ x₁ : X α, ∑ y₁ : ∀ j : ι', X' j,
        F (eX.symm (x, y)) (eX.symm (x₁, y₁))) =
        ∑ a₀ : X α, ∑ a₁ : X α, ∑ y₀ : ∀ j : ι', X' j, ∑ y₁ : ∀ j : ι', X' j,
          ∏ ω' : ι' → Bool, conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true)
            (f (eX.symm (a₀, fun j ↦ if ω' j then y₁ j else y₀ j)) *
              starRingEnd ℂ (f (eX.symm (a₁, fun j ↦ if ω' j then y₁ j else y₀ j)))) :=
    Finset.sum_congr rfl fun a₀ _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦
        Finset.sum_congr rfl fun y₁ _ ↦ hprod a₀ a₁ y₀ y₁
  rw [hrearrange, hcard]; simp_rw [boxNormAvg_def, conjIfOdd_apply, ← Finset.mul_sum]; ring

/-- Reindexing invariance of `Finset.boxNormAvg` along an index equivalence `e : ι' ≃ ι`. -/
theorem boxNormAvg_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {X : ι → Type*} [∀ i, Fintype (X i)] (e : ι' ≃ ι) (f : (∀ i, X i) → ℂ) :
    boxNormAvg (fun y : ∀ j, X (e j) ↦ f (Equiv.piCongrLeft X e y)) = boxNormAvg f := by
  let eX : (∀ j, X (e j)) ≃ ∀ i, X i := Equiv.piCongrLeft X e
  let eω : (ι' → Bool) ≃ (ι → Bool) := Equiv.piCongrLeft (fun _ ↦ Bool) e
  have hchoose : ∀ (y₀ y₁ : ∀ j, X (e j)) (ω' : ι' → Bool),
      eX (fun j ↦ if ω' j then y₁ j else y₀ j) =
        fun i ↦ if eω ω' i then eX y₁ i else eX y₀ i := fun y₀ y₁ ω' ↦ by
    apply eX.symm.injective; ext j
    simp only [eX, eω, Equiv.piCongrLeft_symm_apply, Equiv.piCongrLeft_apply_apply]
  have hfilter : ∀ ω' : ι' → Bool,
      #(Finset.univ.filter fun j ↦ ω' j = true) =
        #(Finset.univ.filter fun i ↦ eω ω' i = true) := fun ω' ↦ by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv e (fun j ↦ if ω' j = true then 1 else 0)
      (fun i ↦ if eω ω' i = true then 1 else 0) fun j ↦ by
        simp only [eω, Equiv.piCongrLeft_apply_apply]
  rw [boxNormAvg_def, boxNormAvg_def, Fintype.card_congr eX]; congr 1
  refine Fintype.sum_equiv eX _ _ fun y₀ ↦ Fintype.sum_equiv eX _ _ fun y₁ ↦
    Fintype.prod_equiv eω _ _ fun ω' ↦ ?_
  change (if Odd #(Finset.univ.filter fun j ↦ ω' j = true)
    then starRingEnd ℂ (f (eX fun j ↦ if ω' j then y₁ j else y₀ j))
    else f (eX fun j ↦ if ω' j then y₁ j else y₀ j)) =
    if Odd #(Finset.univ.filter fun i ↦ eω ω' i = true)
    then starRingEnd ℂ (f fun i ↦ if eω ω' i then eX y₁ i else eX y₀ i)
    else f fun i ↦ if eω ω' i then eX y₁ i else eX y₀ i
  rw [hchoose, hfilter]

end Structural

/-! ### Reality, nonnegativity, and base-case properties -/

section Nonnegativity

private theorem boxNormAvg_im_eq_zero_and_re_nonneg_aux :
    ∀ n : ℕ, 1 ≤ n →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)],
        Fintype.card ι = n →
        ∀ f : (∀ i, X i) → ℂ, (boxNormAvg f).im = 0 ∧ 0 ≤ (boxNormAvg f).re := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by decide)
  | succ k ih =>
    intro ι _ _ X _ hcard f
    cases k with
    | zero =>
      obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
      rw [boxNormAvg_unique]; exact ⟨Complex.ofReal_im _, sq_nonneg _⟩
    | succ m =>
      obtain ⟨α⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      have hcard' : Fintype.card {j : ι // j ≠ α} = m + 1 := by
        have hopt := Fintype.card_congr (Equiv.optionSubtypeNe α)
        rw [Fintype.card_option, hcard] at hopt; omega
      rw [boxNormAvg_splitAt α]
      have hih : ∀ a₀ a₁ : X α,
          (boxNormAvg (fun y : ∀ j : {j : ι // j ≠ α}, X j.val ↦
            f ((Equiv.piSplitAt α X).symm (a₀, y)) *
              starRingEnd ℂ (f ((Equiv.piSplitAt α X).symm (a₁, y))))).im = 0 ∧
          0 ≤ (boxNormAvg (fun y : ∀ j : {j : ι // j ≠ α}, X j.val ↦
            f ((Equiv.piSplitAt α X).symm (a₀, y)) *
              starRingEnd ℂ (f ((Equiv.piSplitAt α X).symm (a₁, y))))).re :=
        fun a₀ a₁ ↦ ih (by omega) hcard' _
      have hcoeff : (((Fintype.card (X α) : ℂ) ^ 2)⁻¹ : ℂ) =
          ((((Fintype.card (X α) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcoeff, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp only [Complex.im_sum, Complex.re_sum, zero_mul, sub_zero, add_zero]
      exact ⟨mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a₀ _ ↦ Finset.sum_eq_zero fun a₁ _ ↦
        (hih a₀ a₁).1), mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (Finset.sum_nonneg fun a₀ _ ↦ Finset.sum_nonneg fun a₁ _ ↦ (hih a₀ a₁).2)⟩

/-- For nonempty `ι`, `Finset.boxNormAvg f` has zero imaginary part. -/
@[simp]
theorem boxNormAvg_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) : (boxNormAvg f).im = 0 :=
  (boxNormAvg_im_eq_zero_and_re_nonneg_aux (Fintype.card ι) Fintype.card_pos rfl f).1

/-- For nonempty `ι`, the real part of `Finset.boxNormAvg f` is nonnegative. -/
theorem boxNormAvg_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) : 0 ≤ (boxNormAvg f).re :=
  (boxNormAvg_im_eq_zero_and_re_nonneg_aux (Fintype.card ι) Fintype.card_pos rfl f).2

/-- For nonempty `ι`, `Finset.boxNormAvg f` equals the complex cast of its real part. -/
theorem boxNormAvg_eq_re {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) :
    boxNormAvg f = ((boxNormAvg f).re : ℂ) :=
  Complex.ext rfl (boxNormAvg_im_eq_zero f)

/-- For nonempty `ι`, `Finset.boxNorm f` is nonnegative. -/
theorem boxNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) : 0 ≤ boxNorm f :=
  Real.rpow_nonneg (boxNormAvg_re_nonneg f) _

/-- For nonempty `ι`, raising `Finset.boxNorm f` to the `2 ^ Fintype.card ι` power recovers
`(Finset.boxNormAvg f).re`. -/
@[simp]
theorem boxNorm_pow_two_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) :
    boxNorm f ^ (2 ^ Fintype.card ι) = (boxNormAvg f).re := by
  rw [boxNorm_def]
  have hcast : (2 : ℝ) ^ Fintype.card ι = ((2 ^ Fintype.card ι : ℕ) : ℝ) := by norm_cast
  rw [hcast]; exact Real.rpow_inv_natCast_pow (boxNormAvg_re_nonneg f) (pow_ne_zero _ (by decide))

/-- On a singleton index type `[Unique ι]`, `Finset.boxNorm f` equals the norm of the average of
`f`. -/
theorem boxNorm_unique {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) :
    boxNorm f = ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, f x‖ := by
  rw [boxNorm_def, boxNormAvg_unique, Complex.ofReal_re, Fintype.card_unique (α := ι), pow_one]
  exact_mod_cast Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide : 2 ≠ 0)

/-- Whenever `Fintype.card ι = 1`, `Finset.boxNorm f` equals the norm of the average of `f`. -/
theorem boxNorm_of_card_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 1) {X : ι → Type*} [∀ i, Fintype (X i)] (f : (∀ i, X i) → ℂ) :
    boxNorm f = ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, f x‖ := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard; exact boxNorm_unique f

end Nonnegativity

/-! ### Algebraic API, homogeneity, and exponential expansion -/

section AlgebraAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- `Finset.boxNormAvg 0 = 0`. -/
@[simp]
theorem boxNormAvg_zero : boxNormAvg (0 : (∀ i, X i) → ℂ) = 0 := by
  rw [boxNormAvg_def]
  simp [Finset.prod_eq_zero (Finset.mem_univ (fun _ : ι ↦ false))]

/-- `Finset.boxNorm 0 = 0`. -/
@[simp]
theorem boxNorm_zero : boxNorm (0 : (∀ i, X i) → ℂ) = 0 := by
  rw [boxNorm_def, boxNormAvg_zero, Complex.zero_re]
  exact Real.zero_rpow (inv_ne_zero (by positivity))

private lemma prod_conjIfOdd_const [Nonempty ι] (c : ℂ) :
    (∏ ω : ι → Bool, conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true) c) =
      ((‖c‖ ^ (2 ^ Fintype.card ι) : ℝ) : ℂ) := by
  obtain ⟨α⟩ := ‹Nonempty ι›
  let ι' := {j : ι // j ≠ α}
  let eω : (ι → Bool) ≃ Bool × (ι' → Bool) := Equiv.funSplitAt α Bool
  have hsplit := Fintype.prod_equiv eω.symm
    (fun p : Bool × (ι' → Bool) ↦ conjIfOdd #(Finset.univ.filter fun i ↦ eω.symm p i = true) c)
    (fun ω : ι → Bool ↦ conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true) c) (fun _ ↦ rfl)
  rw [← hsplit, Fintype.prod_prod_type, Fintype.prod_bool]
  have ht : ∀ ω' : ι' → Bool,
      conjIfOdd #(Finset.univ.filter fun i ↦ eω.symm (true, ω') i = true) c =
        conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true) (starRingEnd ℂ c) := fun ω' ↦ by
    rw [card_filter_true_splitAt α true ω', show (if true = true then 1 else 0) = 1 from rfl,
      conjIfOdd_one_add]
  have hf : ∀ ω' : ι' → Bool,
      conjIfOdd #(Finset.univ.filter fun i ↦ eω.symm (false, ω') i = true) c =
        conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true) c := fun ω' ↦ by
    rw [card_filter_true_splitAt α false ω', show (if false = true then 1 else 0) = 0 from rfl,
      zero_add]
  simp_rw [ht, hf]; rw [mul_comm, ← Finset.prod_mul_distrib]
  have hmul : ∀ ω' : ι' → Bool,
      conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true) c *
        conjIfOdd #(Finset.univ.filter fun j : ι' ↦ ω' j = true) (starRingEnd ℂ c) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) := fun ω' ↦ by
    rw [← map_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    by_cases hk : Odd #(Finset.univ.filter fun j : ι' ↦ ω' j = true) <;> simp [conjIfOdd, hk]
  simp_rw [hmul, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hcard : Fintype.card ι' + 1 = Fintype.card ι := by
    have hopt := Fintype.card_congr (Equiv.optionSubtypeNe α)
    rw [Fintype.card_option] at hopt; exact hopt
  rw [← hcard]; push_cast; rw [pow_succ _ (Fintype.card ι'), mul_comm _ 2, pow_mul]

/-- Scalar homogeneity of `Finset.boxNormAvg`: for nonempty `ι`, scaling `f` by `c : ℂ` scales
`boxNormAvg f` by `‖c‖ ^ (2 ^ Fintype.card ι)`. -/
theorem boxNormAvg_const_mul [Nonempty ι] (c : ℂ) (f : (∀ i, X i) → ℂ) :
    boxNormAvg (fun x ↦ c * f x) = ((‖c‖ ^ (2 ^ Fintype.card ι) : ℝ) : ℂ) * boxNormAvg f := by
  rw [boxNormAvg_def, boxNormAvg_def]
  have hprod : ∀ x₀ x₁ : ∀ i, X i,
      (∏ ω : ι → Bool, conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true)
        (c * f fun i ↦ if ω i then x₁ i else x₀ i)) =
        ((‖c‖ ^ (2 ^ Fintype.card ι) : ℝ) : ℂ) *
          ∏ ω : ι → Bool, conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true)
            (f fun i ↦ if ω i then x₁ i else x₀ i) := fun x₀ x₁ ↦ by
    simp_rw [map_mul, Finset.prod_mul_distrib, prod_conjIfOdd_const]
  simp_rw [conjIfOdd_apply, hprod, ← Finset.mul_sum]; ring

/-- Scalar homogeneity of `Finset.boxNorm` for pointwise multiplication by `c : ℂ`. -/
@[simp]
theorem boxNorm_const_mul [Nonempty ι] (c : ℂ) (f : (∀ i, X i) → ℂ) :
    boxNorm (fun x ↦ c * f x) = ‖c‖ * boxNorm f := by
  rw [boxNorm_def, boxNormAvg_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (boxNormAvg_re_nonneg f)]
  have hcast : (2 : ℝ) ^ Fintype.card ι = ((2 ^ Fintype.card ι : ℕ) : ℝ) := by norm_cast
  rw [hcast, Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ (by decide)), ← hcast,
    ← boxNorm_def]

/-- Scalar homogeneity of `Finset.boxNorm` for `c • f`. -/
theorem boxNorm_smul [Nonempty ι] (c : ℂ) (f : (∀ i, X i) → ℂ) :
    boxNorm (c • f) = ‖c‖ * boxNorm f :=
  boxNorm_const_mul c f

/-- Negation invariance of `Finset.boxNormAvg` for nonempty `ι`. -/
@[simp]
theorem boxNormAvg_neg [Nonempty ι] (f : (∀ i, X i) → ℂ) : boxNormAvg (-f) = boxNormAvg f := by
  have hneg : (-f : (∀ i, X i) → ℂ) = fun x ↦ (-1 : ℂ) * f x := by ext x; simp
  rw [hneg, boxNormAvg_const_mul]; simp

/-- Negation invariance of `Finset.boxNorm` for nonempty `ι`. -/
@[simp]
theorem boxNorm_neg [Nonempty ι] (f : (∀ i, X i) → ℂ) : boxNorm (-f) = boxNorm f := by
  rw [boxNorm_def, boxNormAvg_neg, ← boxNorm_def]

/-- Conjugation equivariance of `Finset.boxNormAvg`. -/
theorem boxNormAvg_conj (f : (∀ i, X i) → ℂ) :
    boxNormAvg (fun x ↦ starRingEnd ℂ (f x)) = starRingEnd ℂ (boxNormAvg f) := by
  rw [boxNormAvg_def, boxNormAvg_def, map_mul, map_inv₀, map_pow, map_natCast]
  congr 1; simp_rw [map_sum, map_prod]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [conjIfOdd_apply, conjIfOdd_apply, conjIfOdd_conj]

/-- Conjugation invariance of `Finset.boxNorm`. -/
@[simp]
theorem boxNorm_conj (f : (∀ i, X i) → ℂ) :
    boxNorm (fun x ↦ starRingEnd ℂ (f x)) = boxNorm f := by
  rw [boxNorm_def, boxNormAvg_conj, Complex.conj_re, ← boxNorm_def]

/-- Evaluation of `Finset.boxNormAvg` on a constant function when `∀ i, X i` is nonempty. -/
theorem boxNormAvg_const [Nonempty ι] [∀ i, Nonempty (X i)] (c : ℂ) :
    boxNormAvg (fun _ : ∀ i, X i ↦ c) = ((‖c‖ ^ (2 ^ Fintype.card ι) : ℝ) : ℂ) := by
  rw [boxNormAvg_def]
  simp_rw [conjIfOdd_apply, prod_conjIfOdd_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card (∀ i, X i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Evaluation of `Finset.boxNorm` on a constant function when `∀ i, X i` is nonempty. -/
@[simp]
theorem boxNorm_const [Nonempty ι] [∀ i, Nonempty (X i)] (c : ℂ) :
    boxNorm (fun _ : ∀ i, X i ↦ c) = ‖c‖ := by
  rw [boxNorm_def, boxNormAvg_const, Complex.ofReal_re]
  have hcast : (2 : ℝ) ^ Fintype.card ι = ((2 ^ Fintype.card ι : ℕ) : ℝ) := by norm_cast
  rw [hcast]; exact Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ (by decide))

/-- Reindexing invariance of `Finset.boxNorm` along an index equivalence `e : ι' ≃ ι`. -/
theorem boxNorm_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (f : (∀ i, X i) → ℂ) :
    boxNorm (fun y : ∀ j, X (e j) ↦ f (Equiv.piCongrLeft X e y)) = boxNorm f := by
  rw [boxNorm_def, boxNormAvg_reindex, Fintype.card_congr e, ← boxNorm_def]

/-- If `∀ x, ‖f x‖ ≤ 1`, then `(Finset.boxNormAvg f).re ≤ 1`. -/
theorem boxNormAvg_re_le_one (f : (∀ i, X i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (boxNormAvg f).re ≤ 1 := by
  refine (Complex.re_le_norm (boxNormAvg f)).trans ?_
  rw [boxNormAvg_def, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum :
      ‖∑ x₀ : ∀ i, X i, ∑ x₁ : ∀ i, X i,
        ∏ ω : ι → Bool, conjIfOdd #(Finset.univ.filter fun i ↦ ω i = true)
          (f fun i ↦ if ω i then x₁ i else x₀ i)‖ ≤ (Fintype.card (∀ i, X i) : ℝ) ^ 2 :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun _ _ ↦ (norm_prod _ _).trans_le <|
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
          (norm_conjIfOdd _ _).trans_le (hf _)).trans_eq (by simp [sq])
  simp_rw [conjIfOdd_apply]
  by_cases hcard : Fintype.card (∀ i, X i) = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card (∀ i, X i) : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel₀ hpos.ne')

/-- If `∀ x, ‖f x‖ ≤ 1` and `ι` is nonempty, then `Finset.boxNorm f ≤ 1`. -/
theorem boxNorm_le_one [Nonempty ι] (f : (∀ i, X i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    boxNorm f ≤ 1 := by
  rw [boxNorm_def]
  exact Real.rpow_le_one (boxNormAvg_re_nonneg f) (boxNormAvg_re_le_one f hf)
    (inv_nonneg.mpr (by positivity))

/-- Evaluation of `Finset.boxNormAvg` on a complex exponential phase `e(g x) = exp (2 π i g x)`,
converting the conjugated product into `exp (2 π i ∑ ω, (-1)^{|ω|} g(x_ω))`. -/
theorem boxNormAvg_cexp (g : (∀ i, X i) → ℝ) :
    boxNormAvg (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))) =
      ((Fintype.card (∀ i, X i) : ℂ) ^ 2)⁻¹ *
        ∑ x₀ : ∀ i, X i, ∑ x₁ : ∀ i, X i,
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ ω : ι → Bool,
              (if Odd #(Finset.univ.filter fun i ↦ ω i = true) then (-1 : ℂ) else 1) *
                (g (fun i ↦ if ω i then x₁ i else x₀ i) : ℂ)) := by
  rw [boxNormAvg_def]; congr 1
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
  have hterm : ∀ ω : ι → Bool,
      (if Odd #(Finset.univ.filter fun i ↦ ω i = true)
       then starRingEnd ℂ
         (Complex.exp (2 * Real.pi * Complex.I * (g (fun i ↦ if ω i then x₁ i else x₀ i) : ℂ)))
       else Complex.exp (2 * Real.pi * Complex.I *
         (g (fun i ↦ if ω i then x₁ i else x₀ i) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((if Odd #(Finset.univ.filter fun i ↦ ω i = true) then (-1 : ℂ) else 1) *
            (g (fun i ↦ if ω i then x₁ i else x₀ i) : ℂ))) := fun ω ↦ by
    by_cases hω : Odd #(Finset.univ.filter fun i ↦ ω i = true)
    · simp only [hω, ↓reduceIte, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    · simp [hω]
  simp_rw [hterm, ← Complex.exp_sum, Finset.mul_sum]

end AlgebraAPI

/-! ### Generalized von Neumann inequality -/

section GeneralizedVonNeumann

private lemma norm_avg_prod_sq_le_sum_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (α : ι) [Nonempty (∀ i, X i)]
    {Ψ : ι → (∀ j, X j) → ℂ} (hΨ_norm : ∀ i x, ‖Ψ i x‖ ≤ 1)
    (hΨ_indep : ∀ i x x', (∀ j ≠ i, x j = x' j) → Ψ i x = Ψ i x')
    (f : (∀ i, X i) → ℂ) :
    ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ^ 2 ≤
      ((Fintype.card (X α) : ℝ) ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α,
        ‖(Fintype.card (∀ j : {j : ι // j ≠ α}, X j.val) : ℂ)⁻¹ *
          ∑ y : ∀ j : {j : ι // j ≠ α}, X j.val,
            (∏ j : {j : ι // j ≠ α},
              Ψ j.val ((Equiv.piSplitAt α X).symm (a₀, y)) *
                starRingEnd ℂ (Ψ j.val ((Equiv.piSplitAt α X).symm (a₁, y)))) *
              (f ((Equiv.piSplitAt α X).symm (a₀, y)) *
                starRingEnd ℂ (f ((Equiv.piSplitAt α X).symm (a₁, y))))‖ := by
  let ι' := {j : ι // j ≠ α}
  let X' : ι' → Type _ := fun j ↦ X j.val
  let eX : (∀ i, X i) ≃ X α × (∀ j : ι', X' j) := Equiv.piSplitAt α X
  obtain ⟨x₀⟩ := ‹Nonempty (∀ i, X i)›
  let a_ref : X α := x₀ α
  let Nα : ℝ := Fintype.card (X α)
  let N' : ℝ := Fintype.card (∀ j : ι', X' j)
  have hN'_pos : 0 < N' := by
    have : Nonempty (∀ j : ι', X' j) := ⟨fun j ↦ (eX x₀).2 j⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hN_cast : (Fintype.card (∀ i, X i) : ℂ) = (Nα : ℂ) * (N' : ℂ) := by
    have hc : Fintype.card (∀ i, X i) = Fintype.card (X α) * Fintype.card (∀ j : ι', X' j) := by
      rw [Fintype.card_congr eX, Fintype.card_prod]
    dsimp only [Nα, N']; exact_mod_cast hc
  let G : (∀ j : ι', X' j) → ℂ := fun y ↦
    (Nα : ℂ)⁻¹ * ∑ a : X α, (∏ j : ι', Ψ j.val (eX.symm (a, y))) * f (eX.symm (a, y))
  have hprod_split : ∀ (a : X α) (y : ∀ j : ι', X' j),
      (∏ i : ι, Ψ i (eX.symm (a, y))) =
        Ψ α (eX.symm (a_ref, y)) * ∏ j : ι', Ψ j.val (eX.symm (a, y)) := fun a y ↦ by
    have he := Fintype.prod_equiv (Equiv.optionSubtypeNe α)
      (fun o : Option ι' ↦ Ψ (Equiv.optionSubtypeNe α o) (eX.symm (a, y)))
      (fun i : ι ↦ Ψ i (eX.symm (a, y))) (fun _ ↦ rfl)
    rw [← he, Fintype.prod_option]
    simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]
    exact congrArg (· * _) (hΨ_indep α _ _ fun j hj ↦ by simp [eX, Equiv.piSplitAt, hj])
  have havg_eq :
      (Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x =
        (N' : ℂ)⁻¹ * ∑ y : ∀ j : ι', X' j, Ψ α (eX.symm (a_ref, y)) * G y := by
    have hsum := (Fintype.sum_equiv eX.symm
      (fun p : X α × (∀ j : ι', X' j) ↦ (∏ i, Ψ i (eX.symm p)) * f (eX.symm p))
      (fun x : ∀ i, X i ↦ (∏ i, Ψ i x) * f x) (fun _ ↦ rfl)).symm
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm, hN_cast, mul_inv]
    simp_rw [hprod_split, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm ((Nα : ℂ)⁻¹), mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [G]; ring
  have hstep1 :
      ‖(N' : ℂ)⁻¹ * ∑ y : ∀ j : ι', X' j, Ψ α (eX.symm (a_ref, y)) * G y‖ ≤
        N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN'_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun y _ ↦ ?_) (inv_nonneg.mpr hN'_pos.le)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hΨ_norm α _) (norm_nonneg _)).trans_eq (one_mul _)
  have hstep2 :
      ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ^ 2 ≤
        N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2 := by
    rw [havg_eq]
    have hcs : (∑ y : ∀ j : ι', X' j, ‖G y‖) ^ 2 ≤ N' * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2 := by
      simpa [N'] using _root_.sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun y : ∀ j : ι', X' j ↦ ‖G y‖)
    calc
      ‖(N' : ℂ)⁻¹ * ∑ y : ∀ j : ι', X' j, Ψ α (eX.symm (a_ref, y)) * G y‖ ^ 2
          ≤ (N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep1 2
      _ = (N' ^ 2)⁻¹ * (∑ y : ∀ j : ι', X' j, ‖G y‖) ^ 2 := by ring
      _ ≤ (N' ^ 2)⁻¹ * (N' * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2) := by gcongr
      _ = N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2 := by field_simp
  let A : X α → X α → ℂ := fun a₀ a₁ ↦
    (N' : ℂ)⁻¹ * ∑ y : ∀ j : ι', X' j,
      (∏ j : ι', (Ψ j.val (eX.symm (a₀, y)) * starRingEnd ℂ (Ψ j.val (eX.symm (a₁, y))))) *
        (f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y))))
  have hexpand : ∀ y : ∀ j : ι', X' j, ((‖G y‖ ^ 2 : ℝ) : ℂ) =
      ((Nα : ℂ) ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α,
        (∏ j : ι', (Ψ j.val (eX.symm (a₀, y)) * starRingEnd ℂ (Ψ j.val (eX.symm (a₁, y))))) *
          (f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y)))) := fun y ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; dsimp only [G]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, map_prod]
    rw [mul_mul_mul_comm, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hGsq_eq : ((N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2 : ℝ) : ℂ) =
      ((Nα : ℂ) ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α, A a₀ a₁ := by
    have hcast : ((N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2 : ℝ) : ℂ) =
        (N' : ℂ)⁻¹ * ∑ y : ∀ j : ι', X' j, ((‖G y‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hswap :
        (∑ y : ∀ j : ι', X' j, ∑ a₀ : X α, ∑ a₁ : X α,
          (∏ j : ι', (Ψ j.val (eX.symm (a₀, y)) * starRingEnd ℂ (Ψ j.val (eX.symm (a₁, y))))) *
            (f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y))))) =
          ∑ a₀ : X α, ∑ a₁ : X α, ∑ y : ∀ j : ι', X' j,
            (∏ j : ι', (Ψ j.val (eX.symm (a₀, y)) * starRingEnd ℂ (Ψ j.val (eX.symm (a₁, y))))) *
              (f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y)))) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcast]; simp_rw [hexpand, ← Finset.mul_sum]; rw [hswap]
    dsimp only [A]; simp_rw [← Finset.mul_sum]; ring
  have hnn : 0 ≤ N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hN'_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine hstep2.trans ?_
  calc
    N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2
        = ‖((N'⁻¹ * ∑ y : ∀ j : ι', X' j, ‖G y‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖((Nα : ℂ) ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α, A a₀ a₁‖ := by rw [hGsq_eq]
    _ ≤ (Nα ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α, ‖A a₀ a₁‖ := by
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
            (inv_nonneg.mpr (sq_nonneg _))

private lemma norm_avg_prod_pow_le_boxNormAvg_re_aux :
    ∀ n : ℕ, 1 ≤ n →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)],
        Fintype.card ι = n →
        ∀ {Ψ : ι → (∀ j, X j) → ℂ}, (∀ i x, ‖Ψ i x‖ ≤ 1) →
          (∀ i x x', (∀ j ≠ i, x j = x' j) → Ψ i x = Ψ i x') →
          ∀ f : (∀ i, X i) → ℂ,
            ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ *
              ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ^ (2 ^ n) ≤ (boxNormAvg f).re := by
  intro n hn; induction n with
  | zero => exact absurd hn (by decide)
  | succ k ih =>
    intro ι _ _ X _ hcard Ψ hΨ_norm hΨ_indep f
    by_cases hX : Nonempty (∀ i, X i)
    swap
    · have hcardX : Fintype.card (∀ i, X i) = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hX ⟨x⟩⟩
      simp [hcardX, boxNormAvg_def]
    have : Nonempty (∀ i, X i) := hX
    cases k with
    | zero =>
      obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
      obtain ⟨x₀⟩ := hX
      have hΨ_const : ∀ x : ∀ i, X i, (∏ i : ι, Ψ i x) = Ψ default x₀ := fun x ↦ by
        rw [Fintype.prod_unique]
        exact hΨ_indep default x x₀ fun j hj ↦ absurd (Unique.eq_default j) hj
      have hsum : (Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x =
          Ψ default x₀ * ((Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, f x) := by
        simp_rw [hΨ_const, ← Finset.mul_sum]; ring
      rw [hsum, norm_mul, pow_one, boxNormAvg_unique, Complex.ofReal_re]
      have hbd : ‖Ψ default x₀‖ * ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, f x‖ ≤
          ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, f x‖ :=
        (mul_le_mul_of_nonneg_right (hΨ_norm default x₀) (norm_nonneg _)).trans_eq (one_mul _)
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbd 2
    | succ m =>
      obtain ⟨α⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      let ι' := {j : ι // j ≠ α}; let X' : ι' → Type _ := fun j ↦ X j.val
      let eX : (∀ i, X i) ≃ X α × (∀ j : ι', X' j) := Equiv.piSplitAt α X
      have hcard' : Fintype.card ι' = m + 1 := by
        have hopt := Fintype.card_congr (Equiv.optionSubtypeNe α)
        rw [Fintype.card_option, hcard] at hopt; dsimp only [ι']; omega
      let Nα : ℝ := Fintype.card (X α)
      let A : X α → X α → ℂ := fun a₀ a₁ ↦
        (Fintype.card (∀ j : ι', X' j) : ℂ)⁻¹ * ∑ y : ∀ j : ι', X' j,
          (∏ j : ι', Ψ j.val (eX.symm (a₀, y)) * starRingEnd ℂ (Ψ j.val (eX.symm (a₁, y)))) *
            (f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y))))
      have hstep := norm_avg_prod_sq_le_sum_norm α hΨ_norm hΨ_indep f
      have hjensen :
          ((Nα ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α, ‖A a₀ a₁‖) ^ (2 ^ (m + 1)) ≤
            (Nα ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α, ‖A a₀ a₁‖ ^ (2 ^ (m + 1)) := by
        simpa [Nα, sq, Fintype.sum_prod_type] using avg_pow_two_pow_le
          (Finset.univ : Finset (X α × X α)) (fun p ↦ ‖A p.1 p.2‖)
          (fun _ _ ↦ norm_nonneg _) (m + 1)
      have hih : ∀ a₀ a₁ : X α, ‖A a₀ a₁‖ ^ (2 ^ (m + 1)) ≤
          (boxNormAvg (fun y : ∀ j : ι', X' j ↦
            f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y))))).re := fun a₀ a₁ ↦ by
        refine ih (by omega) hcard'
          (Ψ := fun j y ↦ Ψ j.val (eX.symm (a₀, y)) * starRingEnd ℂ (Ψ j.val (eX.symm (a₁, y))))
          (fun j y ↦ ?_) (fun j y y' hy ↦ ?_) _
        · rw [norm_mul, Complex.norm_conj]
          exact (mul_le_mul (hΨ_norm _ _) (hΨ_norm _ _) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        · have hind : ∀ a : X α, ∀ i ≠ j.val, eX.symm (a, y) i = eX.symm (a, y') i :=
          fun a i hi ↦ by
            by_cases hiα : i = α
            · subst hiα; simp [eX, Equiv.piSplitAt]
            · have hne : (⟨i, hiα⟩ : ι') ≠ j := fun h ↦ hi (congrArg Subtype.val h)
              simpa [eX, Equiv.piSplitAt, hiα] using hy ⟨i, hiα⟩ hne
          rw [hΨ_indep j.val _ _ (hind a₀), hΨ_indep j.val _ _ (hind a₁)]
      have hbox_split : (boxNormAvg f).re = (Nα ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α,
          (boxNormAvg (fun y : ∀ j : ι', X' j ↦
            f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y))))).re := by
        rw [boxNormAvg_splitAt α]
        have hcoeff : (((Fintype.card (X α) : ℂ) ^ 2)⁻¹ : ℂ) = (((Nα ^ 2)⁻¹ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp only [Complex.re_sum]; rfl
      calc
        ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ^ (2 ^ (m + 2))
            = (‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ *
                ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ^ 2) ^ (2 ^ (m + 1)) := by
              rw [pow_succ', pow_mul]
        _ ≤ ((Nα ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α, ‖A a₀ a₁‖) ^ (2 ^ (m + 1)) :=
              pow_le_pow_left₀ (sq_nonneg _) hstep _
        _ ≤ (Nα ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α, ‖A a₀ a₁‖ ^ (2 ^ (m + 1)) := hjensen
        _ ≤ (Nα ^ 2)⁻¹ * ∑ a₀ : X α, ∑ a₁ : X α,
              (boxNormAvg (fun y : ∀ j : ι', X' j ↦
                f (eX.symm (a₀, y)) * starRingEnd ℂ (f (eX.symm (a₁, y))))).re := by
              gcongr with a₀ _ a₁ _; exact hih a₀ a₁
        _ = (boxNormAvg f).re := hbox_split.symm

/-- **Generalized von Neumann inequality (power form)**: for a nonempty finite index type `ι`,
a family of finite types `X : ι → Type*`, `1`-bounded functions `Ψ i : (∀ j, X j) → ℂ` each
independent of coordinate `i`, and any `f : (∀ i, X i) → ℂ`, the `2 ^ |ι|`-th power of the
norm of `𝔼_x (∏ i, Ψ i x) f(x)` is at most `(Finset.boxNormAvg f).re`. -/
theorem norm_avg_prod_pow_le_boxNormAvg_re
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {Ψ : ι → (∀ j, X j) → ℂ}
    (hΨ_norm : ∀ i x, ‖Ψ i x‖ ≤ 1)
    (hΨ_indep : ∀ i x x', (∀ j ≠ i, x j = x' j) → Ψ i x = Ψ i x') (f : (∀ i, X i) → ℂ) :
    ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ^
        (2 ^ Fintype.card ι) ≤ (boxNormAvg f).re :=
  norm_avg_prod_pow_le_boxNormAvg_re_aux (Fintype.card ι) Fintype.card_pos rfl hΨ_norm hΨ_indep f

/-- **Generalized von Neumann inequality (`Finset.boxNorm` form)**: for a nonempty finite index
type `ι`, a family of finite types `X : ι → Type*`, `1`-bounded functions `Ψ i : (∀ j, X j) → ℂ`
each independent of coordinate `i`, and any `f : (∀ i, X i) → ℂ`,
`‖𝔼_x (∏ i, Ψ i x) f(x)‖ ≤ Finset.boxNorm f`. -/
theorem norm_avg_prod_le_boxNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {Ψ : ι → (∀ j, X j) → ℂ}
    (hΨ_norm : ∀ i x, ‖Ψ i x‖ ≤ 1)
    (hΨ_indep : ∀ i x x', (∀ j ≠ i, x j = x' j) → Ψ i x = Ψ i x') (f : (∀ i, X i) → ℂ) :
    ‖(Fintype.card (∀ i, X i) : ℂ)⁻¹ * ∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ≤ boxNorm f := by
  have hpow := norm_avg_prod_pow_le_boxNormAvg_re hΨ_norm hΨ_indep f
  have hcast : (2 : ℝ) ^ Fintype.card ι = ((2 ^ Fintype.card ι : ℕ) : ℝ) := by norm_cast
  have hr := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 ^ Fintype.card ι : ℕ)))
  rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ (by decide)), ← hcast,
    ← boxNorm_def] at hr
  exact hr

/-- **Generalized von Neumann inequality (unnormalized sum form)**:
`‖∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ≤ Fintype.card (∀ i, X i) * Finset.boxNorm f`. -/
theorem norm_sum_prod_le_card_mul_boxNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {Ψ : ι → (∀ j, X j) → ℂ}
    (hΨ_norm : ∀ i x, ‖Ψ i x‖ ≤ 1)
    (hΨ_indep : ∀ i x x', (∀ j ≠ i, x j = x' j) → Ψ i x = Ψ i x') (f : (∀ i, X i) → ℂ) :
    ‖∑ x : ∀ i, X i, (∏ i, Ψ i x) * f x‖ ≤ Fintype.card (∀ i, X i) * boxNorm f := by
  by_cases hcard : Fintype.card (∀ i, X i) = 0
  · obtain ⟨hE⟩ := Fintype.card_eq_zero_iff.mp hcard; have : IsEmpty (∀ i, X i) := ⟨hE⟩
    simp [Finset.univ_eq_empty]
  · have hpos : (0 : ℝ) < Fintype.card (∀ i, X i) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have havg := norm_avg_prod_le_boxNorm hΨ_norm hΨ_indep f
    rw [norm_mul, norm_inv, Complex.norm_natCast] at havg
    have hmul := mul_le_mul_of_nonneg_left havg hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

end GeneralizedVonNeumann

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private def finTwoNeZeroEquiv : ({j : Fin 2 // j ≠ 0} → Bool) ≃ Bool :=
  ⟨fun y ↦ y ⟨1, by decide⟩, fun b _ ↦ b, fun y ↦ funext fun j ↦ by
    have hj : j = ⟨1, by decide⟩ := by ext; fin_cases j; simp_all
    subst hj; rfl, fun _ ↦ rfl⟩

@[instance_reducible]
private def uniqueFinTwoNeZero : Unique {j : Fin 2 // j ≠ 0} :=
  ⟨⟨⟨1, by decide⟩⟩, fun j ↦ by ext; fin_cases j; simp_all⟩

private lemma boxNormAvg_fin_two_bool_eval (f : (Fin 2 → Bool) → ℂ) :
    boxNormAvg f =
      (4 : ℂ)⁻¹ * ∑ a₀ : Bool, ∑ a₁ : Bool,
        ((‖(2 : ℂ)⁻¹ * ∑ b : Bool,
          f (fun i ↦ if i = 0 then a₀ else b) *
            starRingEnd ℂ (f (fun i ↦ if i = 0 then a₁ else b))‖ ^ 2 : ℝ) : ℂ) := by
  rw [boxNormAvg_splitAt (0 : Fin 2) f, Fintype.card_bool]; norm_num only; congr 1
  refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [@boxNormAvg_unique _ _ _ uniqueFinTwoNeZero]
  have hcard' : Fintype.card (∀ j : {j : Fin 2 // j ≠ 0}, Bool) = 2 := by
    rw [Fintype.card_congr finTwoNeZeroEquiv, Fintype.card_bool]
  have hsum_e :
      (∑ y : ∀ j : {j : Fin 2 // j ≠ 0}, Bool,
        f ((Equiv.piSplitAt (0 : Fin 2) (fun _ ↦ Bool)).symm (a₀, y)) *
          starRingEnd ℂ (f ((Equiv.piSplitAt (0 : Fin 2) (fun _ ↦ Bool)).symm (a₁, y)))) =
        ∑ b : Bool, f (fun i ↦ if i = 0 then a₀ else b) *
          starRingEnd ℂ (f (fun i ↦ if i = 0 then a₁ else b)) :=
    Fintype.sum_equiv finTwoNeZeroEquiv _ _ fun y ↦ by
      have heq : ∀ a : Bool, ((Equiv.piSplitAt (0 : Fin 2) (fun _ ↦ Bool)).symm (a, y)) =
          fun i ↦ if i = 0 then a else finTwoNeZeroEquiv y := fun a ↦ by
        ext i; fin_cases i <;> simp [Equiv.piSplitAt, finTwoNeZeroEquiv]
      rw [heq a₀, heq a₁]
  rw [hcard', hsum_e]; norm_num

/-- Concrete witness on `Fin 1 → Bool`: `f x = if x 0 then 3 else 1` has `boxNormAvg f = 4`
and `boxNorm f = 2`. -/
theorem boxNorm_fin_one_bool_witness :
    let f : (Fin 1 → Bool) → ℂ := fun x ↦ if x 0 then 3 else 1
    boxNormAvg f = 4 ∧ boxNorm f = 2 := by
  intro f
  have hcard : Fintype.card (Fin 1 → Bool) = 2 := by decide
  let e : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun x ↦ x 0, fun b _ ↦ b, fun x ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  have hsum : (∑ x : Fin 1 → Bool, f x) = 4 := by
    rw [Fintype.sum_equiv e f (fun b ↦ if b = true then 3 else 1) (fun _ ↦ rfl), Fintype.sum_bool]
    norm_num
  exact ⟨by rw [boxNormAvg_unique, hcard, hsum]; norm_num,
    by rw [boxNorm_unique, hcard, hsum]; norm_num⟩

/-- Concrete witness on `Fin 2 → Bool`: the indicator `f x = if x 0 && x 1 then 1 else 0` has
`boxNormAvg f = 1 / 16` and `boxNorm f = 1 / 2`. -/
theorem boxNorm_fin_two_bool_witness :
    let f : (Fin 2 → Bool) → ℂ := fun x ↦ if x 0 && x 1 then 1 else 0
    boxNormAvg f = 1 / 16 ∧ boxNorm f = 1 / 2 := by
  intro f
  have havg : boxNormAvg f = 1 / 16 := by
    rw [boxNormAvg_fin_two_bool_eval]
    simp only [f, Fintype.univ_bool, Fin.isValue, mem_singleton, Bool.true_eq_false,
      not_false_eq_true, sum_insert, Bool.ite_true_right, sum_singleton, Bool.ite_false_right,
      Bool.and_true, Bool.and_false]
    norm_num
  have hpow : boxNorm f ^ 4 = (1 / 2 : ℝ) ^ 4 := by
    have h22 : 2 ^ Fintype.card (Fin 2) = 4 := by decide
    rw [← h22, boxNorm_pow_two_pow, havg]; norm_num
  have hnn : 0 ≤ boxNorm f := boxNorm_nonneg f
  exact ⟨havg, by
    nlinarith [sq_nonneg (boxNorm f ^ 2 - (1 / 2 : ℝ) ^ 2), sq_nonneg (boxNorm f - 1 / 2)]⟩

/-- Concrete complex-valued witness on `Fin 2 → Bool` where complex conjugation is active:
`f x = if x 0 && x 1 then Complex.I else 1` has `boxNormAvg f = 3 / 4` and
`boxNorm f ^ 4 = 3 / 4`. -/
theorem boxNorm_fin_two_bool_complex_witness :
    let f : (Fin 2 → Bool) → ℂ := fun x ↦ if x 0 && x 1 then Complex.I else 1
    boxNormAvg f = 3 / 4 ∧ boxNorm f ^ 4 = 3 / 4 := by
  intro f
  have hsub : ‖(-Complex.I + 1 : ℂ)‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_mk]; norm_num
  have hadd : ‖(Complex.I + 1 : ℂ)‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_mk]; norm_num
  have hslice : ∀ a₀ a₁ : Bool,
      ‖(2 : ℂ)⁻¹ * ∑ b : Bool,
        f (fun i ↦ if i = 0 then a₀ else b) *
          starRingEnd ℂ (f (fun i ↦ if i = 0 then a₁ else b))‖ ^ 2 =
        if a₀ == a₁ then 1 else 1 / 2 := fun a₀ a₁ ↦ by
    have hs :
        (∑ b : Bool, f (fun i ↦ if i = 0 then a₀ else b) *
            starRingEnd ℂ (f (fun i ↦ if i = 0 then a₁ else b))) =
          if a₀ == a₁ then (2 : ℂ) else if a₀ then (Complex.I + 1) else (-Complex.I + 1) := by
      cases a₀ <;> cases a₁ <;> simp [f, one_add_one_eq_two]
    rw [hs]; cases a₀ <;> cases a₁
    · norm_num
    · rw [show (false == true) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, norm_mul, norm_inv, Complex.norm_ofNat,
        mul_pow, hsub]; norm_num
    · rw [show (true == false) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, norm_mul, norm_inv, Complex.norm_ofNat,
        mul_pow, hadd]; norm_num
    · norm_num
  have havg : boxNormAvg f = 3 / 4 := by
    rw [boxNormAvg_fin_two_bool_eval]; simp_rw [hslice]
    simp only [Fintype.sum_bool, beq_self_eq_true, ↓reduceIte,
      show (true == false) = false from rfl, show (false == true) = false from rfl,
      Bool.false_eq_true]; norm_num
  have h22 : 2 ^ Fintype.card (Fin 2) = 4 := by decide
  exact ⟨havg, by rw [← h22, boxNorm_pow_two_pow, havg]; norm_num⟩

/-- Active `[Nontrivial]` witness of `Finset.norm_avg_prod_le_boxNorm` on `Fin 2 → Bool` with
nonconstant coordinate-independent `1`-bounded weights `Ψ₀, Ψ₁` and positive box norm. -/
theorem norm_avg_prod_le_boxNorm_fin_two_witness :
    ∃ (Ψ : ∀ _ : Fin 2, (Fin 2 → Bool) → ℂ) (f : (Fin 2 → Bool) → ℂ),
      (∀ i x, ‖Ψ i x‖ ≤ 1) ∧
      (∀ i x x', (∀ j ≠ i, x j = x' j) → Ψ i x = Ψ i x') ∧ 0 < boxNorm f ∧
      ‖(Fintype.card (Fin 2 → Bool) : ℂ)⁻¹ * ∑ x : Fin 2 → Bool, (∏ i, Ψ i x) * f x‖ ≤
        boxNorm f := by
  let Ψ : ∀ _ : Fin 2, (Fin 2 → Bool) → ℂ := fun i x ↦
    if i = 0 then (if x 1 then 1 else -1) else (if x 0 then Complex.I else 1)
  let f : (Fin 2 → Bool) → ℂ := fun x ↦ if x 0 && x 1 then 1 else 0
  have hΨ_norm : ∀ i x, ‖Ψ i x‖ ≤ 1 := fun i x ↦ by
    fin_cases i <;> · dsimp [Ψ]; split_ifs <;> norm_num
  have hΨ_indep : ∀ i x x', (∀ j ≠ i, x j = x' j) → Ψ i x = Ψ i x' := fun i x x' h ↦ by
    fin_cases i
    · have h1 := h 1 (by decide); simp [Ψ, h1]
    · have h0 := h 0 (by decide); simp [Ψ, h0]
  refine ⟨Ψ, f, hΨ_norm, hΨ_indep, ?_, norm_avg_prod_le_boxNorm hΨ_norm hΨ_indep f⟩
  rw [boxNorm_fin_two_bool_witness.2]; norm_num

end Witnesses

end Finset
