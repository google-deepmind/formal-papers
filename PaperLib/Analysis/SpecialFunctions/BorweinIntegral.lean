module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.Contour.Residue.SimplePole
public import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.HalfResidue
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Borwein Sinc-Product Integrals, Residue Formula, and Multinomial Sign Sums

This module develops reusable theory for Borwein sinc-product integrals on `Mathlib` and
`TauCeti`:

1. **Signed frequency sums and parity characters**: `Real.signWeight`, `Real.borweinFreq`,
   `Real.borweinParity`, exponential expansion of finite sine products
   `Complex.prod_sin_eq_sum_exp`, vanishing of sub-degree signed power sums
   `Real.sum_borweinParity_mul_borweinFreq_pow_eq_zero`, and the fixed-coordinate multinomial
   sign-sum evaluation `Real.sum_borweinParity_mul_pow_eq_ite_odd`.
2. **Higher-order pole residue and upper/lower half-plane contour reduction**: exact residue of
   `z ↦ c * exp (I * lam * z) * z ^ (-n)` at the origin (`Complex.residue_exp_mul_zpow_zero`), and
   the semicircular contour reduction evaluating improper and Lebesgue integrals of entire
   functions split into upper and lower half-plane decaying parts
   (`Complex.tendsto_integral_neg_self_eq_residue_of_semicircles` and
   `Complex.integral_eq_residue_of_semicircles`).
3. **Master Borwein sinc-product formula**: Lebesgue integrability of products of `n ≥ 2` rescaled
   `Real.sinc` factors (`Real.integrable_prod_sinc`), and exact evaluation of both the symmetric
   improper integral for all `n ≥ 1` (`Real.tendsto_integral_prod_sinc_atTop`) and the Lebesgue
   integral for all `n ≥ 2` (`Real.integral_prod_sinc`) in closed form.

## Main declarations

* `Real.signWeight`, `Real.borweinFreq`, `Real.borweinParity`: sign weights, signed frequency
  combinations, and parity characters on `Fin n → Bool`.
* `Complex.prod_sin_eq_sum_exp`: exponential expansion of `∏ j : Fin n, Real.sin (a j * x)`.
* `Real.sum_borweinParity_mul_borweinFreq_pow_eq_zero`: vanishing of signed power sums for `k < n`.
* `Real.sum_borweinParity_mul_pow_eq_ite_odd`: closed-form boolean product sum on fixed
  coordinates.
* `Complex.residue_exp_mul_zpow_zero`, `Complex.two_pi_I_mul_residue_exp_mul_zpow_zero`:
  exact residue formulas for `c * exp (I * lam * z) * z ^ (-n)` at `0`.
* `Complex.tendsto_integral_neg_self_eq_residue_of_semicircles`,
  `Complex.integral_eq_residue_of_semicircles`: semicircular contour residue evaluation.
* `Real.integrable_prod_sinc`, `Real.borweinIntegralValue`,
  `Real.tendsto_integral_prod_sinc_atTop`, `Real.integral_prod_sinc`: Lebesgue integrability and
  closed-form evaluation of general Borwein sinc-product integrals.

## References

* Daniel Cao Labora, Gonzalo Cao Labora, *An approach to Borwein integrals from the point of
  view of residue theory*, arXiv:2407.15856 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Nat Real

/-! ### Signed Frequency Sums and Parity Characters -/

namespace Real

/-- The sign weight `+1` for `true` and `-1` for `false` in `ℝ`. -/
def signWeight (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `Real.signWeight`. -/
theorem signWeight_def (b : Bool) : signWeight b = if b then 1 else -1 := rfl

@[simp]
theorem signWeight_true : signWeight true = 1 := rfl

@[simp]
theorem signWeight_false : signWeight false = -1 := rfl

@[simp]
theorem signWeight_not (b : Bool) : signWeight (!b) = -signWeight b := by
  cases b <;> norm_num

@[simp]
theorem signWeight_sq (b : Bool) : signWeight b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Sum of `(signWeight b) ^ (p + 1)` over `b : Bool` is `2` for odd `p` and `0` for even `p`. -/
theorem sum_signWeight_pow_succ (p : ℕ) :
    (∑ b : Bool, signWeight b ^ (p + 1)) = if Odd p then (2 : ℝ) else 0 := by
  rw [Fintype.sum_bool]
  rcases Nat.even_or_odd p with hp | hp
  · have hodd : ¬Odd p := Nat.not_odd_iff_even.mpr hp
    simp only [hodd, ↓reduceIte, signWeight_true, one_pow, signWeight_false]
    rw [pow_succ, hp.neg_one_pow]
    norm_num
  · simp only [hp, ↓reduceIte, signWeight_true, one_pow, signWeight_false]
    rw [pow_succ, hp.neg_one_pow]
    norm_num

/-- The signed frequency combination `∑ j : Fin n, signWeight (σ j) * a j`. -/
def borweinFreq {n : ℕ} (a : Fin n → ℝ) (σ : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, signWeight (σ j) * a j

/-- Definitional unfolding of `Real.borweinFreq`. -/
theorem borweinFreq_def {n : ℕ} (a : Fin n → ℝ) (σ : Fin n → Bool) :
    borweinFreq a σ = ∑ j : Fin n, signWeight (σ j) * a j := rfl

theorem borweinFreq_apply {n : ℕ} (a : Fin n → ℝ) (σ : Fin n → Bool) :
    borweinFreq a σ = ∑ j : Fin n, signWeight (σ j) * a j := rfl

@[simp]
theorem borweinFreq_not {n : ℕ} (a : Fin n → ℝ) (σ : Fin n → Bool) :
    borweinFreq a (fun j ↦ !σ j) = -borweinFreq a σ := by
  simp [borweinFreq, ← Finset.sum_neg_distrib]

/-- The parity character `∏ j : Fin n, signWeight (σ j) ∈ {-1, 1}`. -/
def borweinParity {n : ℕ} (σ : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, signWeight (σ j)

/-- Definitional unfolding of `Real.borweinParity`. -/
theorem borweinParity_def {n : ℕ} (σ : Fin n → Bool) :
    borweinParity σ = ∏ j : Fin n, signWeight (σ j) := rfl

theorem borweinParity_apply {n : ℕ} (σ : Fin n → Bool) :
    borweinParity σ = ∏ j : Fin n, signWeight (σ j) := rfl

@[simp]
theorem borweinParity_not {n : ℕ} (σ : Fin n → Bool) :
    borweinParity (fun j ↦ !σ j) = (-1 : ℝ) ^ n * borweinParity σ := by
  simp [borweinParity, Finset.prod_neg]

@[simp]
theorem borweinParity_sq {n : ℕ} (σ : Fin n → Bool) :
    borweinParity σ ^ 2 = 1 := by
  simp [borweinParity, ← Finset.prod_pow]

theorem borweinParity_eq_one_or_neg_one {n : ℕ} (σ : Fin n → Bool) :
    borweinParity σ = 1 ∨ borweinParity σ = -1 :=
  sq_eq_one_iff.mp (borweinParity_sq σ)

end Real

/-! ### Exponential Expansion, Vanishing Sub-Degree Sums, and Multinomial Sign Sums -/

namespace Complex

/-- Exponential expansion of a finite product of rescaled real sines:
`∏ j : Fin n, sin (a j * x) = (2 * I)⁻¹ ^ n * ∑ σ, borweinParity σ * exp (I * borweinFreq a σ * x)`.
-/
theorem prod_sin_eq_sum_exp (n : ℕ) (a : Fin n → ℝ) (x : ℝ) :
    (∏ j : Fin n, ((Real.sin (a j * x) : ℝ) : ℂ)) =
      (2 * Complex.I)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          (Real.borweinParity σ : ℂ) *
            Complex.exp (Complex.I * (Real.borweinFreq a σ : ℂ) * (x : ℂ)) := by
  induction n with
  | zero =>
    simp [Real.borweinParity, Real.borweinFreq]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun j ↦ a j.succ)]
    have hsin : ((Real.sin (a 0 * x) : ℝ) : ℂ) =
        (2 * Complex.I)⁻¹ *
          ∑ b : Bool,
            (Real.signWeight b : ℂ) *
              Complex.exp (Complex.I * ((Real.signWeight b * a 0 : ℝ) : ℂ) * (x : ℂ)) := by
      rw [Fintype.sum_bool, Real.signWeight_true, Real.signWeight_false]
      have h1 : Complex.exp (Complex.I * (((1 * a 0 : ℝ) : ℂ)) * (x : ℂ)) =
          ((Real.cos (a 0 * x) : ℝ) : ℂ) + ((Real.sin (a 0 * x) : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (((1 * a 0 : ℝ) : ℂ)) * (x : ℂ) =
          ((a 0 * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have h2 : Complex.exp (Complex.I * (((-1 * a 0 : ℝ) : ℂ)) * (x : ℂ)) =
          ((Real.cos (a 0 * x) : ℝ) : ℂ) - ((Real.sin (a 0 * x) : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (((-1 * a 0 : ℝ) : ℂ)) * (x : ℂ) =
          -((a 0 * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [h1, h2]
      push_cast
      field_simp
      ring
    rw [hsin]
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun ⟨b, τ⟩ ↦ Fin.cons b τ
        invFun := fun σ ↦ (σ 0, fun j ↦ σ j.succ)
        left_inv := fun ⟨b, τ⟩ ↦ by ext <;> rfl
        right_inv := fun σ ↦ by
          ext i
          exact Fin.cases rfl (fun j ↦ rfl) i }
    have hsplit :
        (∑ σ : Fin (n + 1) → Bool,
          (Real.borweinParity σ : ℂ) *
            Complex.exp (Complex.I * (Real.borweinFreq a σ : ℂ) * (x : ℂ))) =
        ∑ b : Bool, ∑ τ : Fin n → Bool,
          (Real.signWeight b : ℂ) *
            Complex.exp (Complex.I * ((Real.signWeight b * a 0 : ℝ) : ℂ) * (x : ℂ)) *
            ((Real.borweinParity τ : ℂ) *
              Complex.exp
                (Complex.I * (Real.borweinFreq (fun j ↦ a j.succ) τ : ℂ) * (x : ℂ))) := by
      rw [← (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      change (Real.borweinParity (Fin.cons b τ) : ℂ) *
          Complex.exp (Complex.I * (Real.borweinFreq a (Fin.cons b τ) : ℂ) * (x : ℂ)) = _
      rw [Real.borweinParity_apply, Fin.prod_univ_succ, Real.borweinFreq_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Real.borweinParity_apply, Real.borweinFreq_apply,
        Complex.ofReal_prod, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
        mul_add, add_mul, Complex.exp_add]
      ring
    have hpull : ∀ b : Bool,
        (∑ τ : Fin n → Bool,
          (Real.signWeight b : ℂ) *
            Complex.exp (Complex.I * ((Real.signWeight b * a 0 : ℝ) : ℂ) * (x : ℂ)) *
            ((Real.borweinParity τ : ℂ) *
              Complex.exp
                (Complex.I * (Real.borweinFreq (fun j ↦ a j.succ) τ : ℂ) * (x : ℂ)))) =
        ((Real.signWeight b : ℂ) *
            Complex.exp (Complex.I * ((Real.signWeight b * a 0 : ℝ) : ℂ) * (x : ℂ))) *
          (∑ τ : Fin n → Bool,
            (Real.borweinParity τ : ℂ) *
              Complex.exp
                (Complex.I * (Real.borweinFreq (fun j ↦ a j.succ) τ : ℂ) * (x : ℂ))) :=
      fun b ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit]
    simp_rw [hpull, ← Finset.sum_mul]
    rw [pow_succ']
    ring

end Complex

namespace Real

private lemma sum_eq_zero_of_invol {α : Type*} [Fintype α] (f : α → ℝ) (τ : α → α)
    (hτ : Function.Involutive τ) (hf : ∀ σ, f (τ σ) = -f σ) :
    (∑ σ : α, f σ) = 0 := by
  have hperm : (∑ σ : α, f (τ σ)) = ∑ σ : α, f σ :=
    hτ.bijective.sum_comp f
  have hneg : (∑ σ : α, f (τ σ)) = -(∑ σ : α, f σ) := by
    simp_rw [hf, Finset.sum_neg_distrib]
  linarith

/-- For every `k < n`, the signed frequency power sum `∑ σ, borweinParity σ * borweinFreq a σ ^ k`
vanishes identically by toggling any omitted coordinate. -/
theorem sum_borweinParity_mul_borweinFreq_pow_eq_zero (n k : ℕ) (hk : k < n) (a : Fin n → ℝ) :
    (∑ σ : Fin n → Bool, borweinParity σ * borweinFreq a σ ^ k) = 0 := by
  have hexp : ∀ σ : Fin n → Bool,
      borweinParity σ * borweinFreq a σ ^ k =
        ∑ f : Fin k → Fin n,
          (∏ m : Fin k, a (f m)) * (borweinParity σ * ∏ m : Fin k, signWeight (σ (f m))) := by
    intro σ
    rw [borweinFreq_apply, Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have hex : ∃ j₀ : Fin n, ∀ m : Fin k, f m ≠ j₀ := by
    by_contra! hsurj
    have himg : Finset.univ.image f = Finset.univ := by
      ext j
      simp [hsurj j]
    have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin k) := by
      rw [← Finset.card_univ, ← himg]
      exact Finset.card_image_le.trans_eq Finset.card_univ
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hzero :
      (∑ σ : Fin n → Bool, borweinParity σ * ∏ m : Fin k, signWeight (σ (f m))) = 0 := by
    refine sum_eq_zero_of_invol _ (fun σ ↦ Function.update σ j₀ (!σ j₀)) ?_ ?_
    · intro σ
      ext j
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
    · intro σ
      have hpar : borweinParity (Function.update σ j₀ (!σ j₀)) = -borweinParity σ := by
        rw [borweinParity_apply, borweinParity_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ signWeight (σ j)) (Finset.mem_univ j₀)]
        have hprod : (∏ x ∈ Finset.univ.erase j₀, signWeight (Function.update σ j₀ (!σ j₀) x)) =
            ∏ x ∈ Finset.univ.erase j₀, signWeight (σ x) :=
          Finset.prod_congr rfl fun x hx ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
        rw [Function.update_self, signWeight_not, hprod]
        ring
      have hfm : (∏ m : Fin k, signWeight (Function.update σ j₀ (!σ j₀) (f m))) =
          ∏ m : Fin k, signWeight (σ (f m)) :=
        Finset.prod_congr rfl fun m _ ↦ by
          rw [Function.update_of_ne (hj₀ m)]
      rw [hpar, hfm]
      ring
  rw [← Finset.mul_sum, hzero, mul_zero]

/-- For any subset `S : Finset (Fin n)` and exponent tuple `p : Fin n → ℕ`, summing
`∏ j, signWeight (σ j) ^ (p j + 1)` over all `σ : Fin n → Bool` equal to `true` on `S` yields
`2 ^ (n - S.card)` if `p j` is odd for every `j ∉ S`, and `0` otherwise. -/
theorem sum_borweinParity_mul_pow_eq_ite_odd (n : ℕ) (S : Finset (Fin n)) (p : Fin n → ℕ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ j ∈ S, σ j = true),
        ∏ j : Fin n, signWeight (σ j) ^ (p j + 1)) =
      if ∀ j ∉ S, Odd (p j) then (2 : ℝ) ^ (n - S.card) else 0 := by
  let T : Finset (Fin n) := Finset.univ.filter (· ∉ S)
  let e : (Fin n → Bool) ≃ ((j : S) → Bool) × ((j : T) → Bool) :=
    { toFun := fun σ ↦ (fun j ↦ σ j.val, fun j ↦ σ j.val)
      invFun := fun pST j ↦
        if hj : j ∈ S then pST.1 ⟨j, hj⟩
        else pST.2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      left_inv := fun σ ↦ by
        ext j
        dsimp only
        split_ifs <;> rfl
      right_inv := fun pST ↦ by
        rcases pST with ⟨σS, σT⟩
        ext ⟨j, hj⟩
        · simp [hj]
        · have hjS : j ∉ S := (Finset.mem_filter.mp hj).2
          simp [hjS] }
  let U : Finset (((j : S) → Bool) × ((j : T) → Bool)) :=
    Finset.image (fun σT : (j : T) → Bool ↦ ((fun _ : S ↦ true), σT)) Finset.univ
  have hemem : ∀ σ : Fin n → Bool,
      σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ j ∈ S, σ j = true) ↔ e σ ∈ U := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, U, e]
    constructor
    · intro hσ
      refine ⟨fun j ↦ σ j.val, ?_⟩
      ext ⟨j, hj⟩
      · exact (hσ j hj).symm
      · rfl
    · rintro ⟨σT, h⟩ j hj
      exact (congr_fun (congrArg Prod.fst h) ⟨j, hj⟩).symm
  have hsum_e :
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ j ∈ S, σ j = true),
        ∏ j : Fin n, signWeight (σ j) ^ (p j + 1)) =
      ∑ x ∈ U, ∏ j : Fin n, signWeight (e.symm x j) ^ (p j + 1) := by
    refine Finset.sum_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ (hemem σ).mp hσ)
      (fun _ _ _ _ h ↦ e.injective h) (fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩)
      (fun σ _ ↦ ?_)
    · rw [hemem, e.apply_symm_apply]
      exact hx
    · simp_rw [e.symm_apply_apply]
  rw [hsum_e]
  have hinj : Function.Injective (fun σT : (j : T) → Bool ↦ ((fun _ : S ↦ true), σT)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  rw [Finset.sum_image (fun σ₁ _ σ₂ _ h ↦ hinj h)]
  have hprod_split : ∀ σT : (j : T) → Bool,
      (∏ j : Fin n, signWeight (e.symm (fun _ ↦ true, σT) j) ^ (p j + 1)) =
        ∏ j : T, signWeight (σT j) ^ (p j.val + 1) := by
    intro σT
    have hdisj : Disjoint S T :=
      Finset.disjoint_left.mpr fun j hjS hjT ↦ (Finset.mem_filter.mp hjT).2 hjS
    have huniv : S ∪ T = Finset.univ := by
      ext j
      by_cases hj : j ∈ S <;> simp [T, hj]
    rw [← huniv, Finset.prod_union hdisj]
    have hS1 : (∏ j ∈ S, signWeight (e.symm (fun _ ↦ true, σT) j) ^ (p j + 1)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [e, hj]
    rw [hS1, one_mul, ← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hjS : j.val ∉ S := (Finset.mem_filter.mp j.property).2
    simp [e, hjS]
  simp_rw [hprod_split]
  rw [← Fintype.prod_sum (fun j : T ↦ fun b : Bool ↦ signWeight b ^ (p j.val + 1))]
  simp_rw [sum_signWeight_pow_succ]
  have hTcard : Fintype.card T = n - S.card := by
    rw [Fintype.card_coe, show T = Finset.univ \ S by ext j; simp [T],
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  split_ifs with h
  · have hprod2 : (∏ j : T, if Odd (p j.val) then (2 : ℝ) else 0) = ∏ _ : T, (2 : ℝ) :=
      Finset.prod_congr rfl fun j _ ↦ by
        simp [h j.val (Finset.mem_filter.mp j.property).2]
    rw [hprod2, Finset.prod_const, Finset.card_univ, hTcard]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp h
    obtain ⟨hj₀S, hj₀not⟩ := not_imp.mp hj₀
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j₀, hj₀S⟩⟩) (by simp [hj₀not])

end Real

/-! ### Higher-Order Pole Residue and Semicircular Contour Reduction -/

namespace Complex

/-- At `z = 0`, for any `c, lam : ℂ` and `1 ≤ n`, the residue of
`z ↦ c * exp (I * lam * z) * z ^ (-n)` equals `c / (n - 1)! * (I * lam) ^ (n - 1)`. -/
theorem residue_exp_mul_zpow_zero (c lam : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ c * Complex.exp (Complex.I * lam * z) * z ^ (-(n : ℤ))) 0 =
      c / (Nat.factorial (n - 1) : ℂ) * (Complex.I * lam) ^ (n - 1) := by
  let G : ℂ → ℂ := fun z ↦ c * Complex.exp ((Complex.I * lam) * z)
  have hG : AnalyticAt ℂ G 0 := by fun_prop
  have hfg : (fun z : ℂ ↦ c * Complex.exp (Complex.I * lam * z) * z ^ (-(n : ℤ))) =ᶠ[𝓝[≠] 0]
      fun z : ℂ ↦ G z / (z - 0) ^ ((n - 1) + 1) :=
    .of_forall fun z ↦ by
      simp only [G, sub_zero, zpow_neg, zpow_natCast, Nat.sub_add_cancel hn, div_eq_mul_inv,
        mul_assoc]
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hG,
    iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_cexp_const_mul]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring

/-- Closed form for `2 * π * I * Res(a_prod * (2 * I)⁻¹ ^ n * exp (I * lam * z) * z ^ (-n), 0)`:
equals `π * a_prod / (n - 1)! * (lam / 2) ^ (n - 1)` for all `1 ≤ n`. -/
theorem two_pi_I_mul_residue_exp_mul_zpow_zero (a_prod lam : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue
          (fun z : ℂ ↦
            a_prod * (2 * Complex.I)⁻¹ ^ n *
              Complex.exp (Complex.I * lam * z) * z ^ (-(n : ℤ))) 0 =
      (Real.pi : ℂ) * a_prod / (Nat.factorial (n - 1) : ℂ) * (lam / 2) ^ (n - 1) := by
  rw [residue_exp_mul_zpow_zero _ lam n hn]
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have h2I_pow : (2 * Complex.I)⁻¹ ^ n = (2 * Complex.I)⁻¹ ^ (n - 1) * (2 * Complex.I)⁻¹ := by
    conv_lhs =>
      arg 2
      rw [hn1]
    exact pow_succ ((2 * Complex.I)⁻¹) (n - 1)
  have hIlam_pow : (Complex.I * lam) ^ (n - 1) = Complex.I ^ (n - 1) * lam ^ (n - 1) :=
    mul_pow Complex.I lam (n - 1)
  have hIinv : (2 * Complex.I)⁻¹ * Complex.I = 2⁻¹ := by
    field_simp
  rw [h2I_pow, hIlam_pow]
  calc
    2 * (Real.pi : ℂ) * Complex.I *
        (a_prod * ((2 * Complex.I)⁻¹ ^ (n - 1) * (2 * Complex.I)⁻¹) /
          (Nat.factorial (n - 1) : ℂ) * (Complex.I ^ (n - 1) * lam ^ (n - 1)))
        = (Real.pi : ℂ) * a_prod / (Nat.factorial (n - 1) : ℂ) *
            ((2 : ℂ) * ((2 * Complex.I)⁻¹ * Complex.I) *
              ((2 * Complex.I)⁻¹ ^ (n - 1) * Complex.I ^ (n - 1)) * lam ^ (n - 1)) := by
          ring
    _ = (Real.pi : ℂ) * a_prod / (Nat.factorial (n - 1) : ℂ) *
          ((2 : ℂ) * 2⁻¹ * (lam ^ (n - 1) * (2⁻¹) ^ (n - 1))) := by
          rw [← mul_pow, hIinv]
          ring
    _ = (Real.pi : ℂ) * a_prod / (Nat.factorial (n - 1) : ℂ) * (lam / 2) ^ (n - 1) := by
          rw [mul_inv_cancel₀ two_ne_zero, one_mul, ← mul_pow, ← div_eq_mul_inv]

private lemma integral_circleMap_lower_semicircle_eq_segment (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    {R : ℝ} (hR : 0 < R) :
    (∫ θ in Real.pi..(2 * Real.pi), g (circleMap 0 R θ) * deriv (circleMap 0 R) θ) =
      ∫ x in (-R)..R, g (x : ℂ) := by
  have hdiff_off : DifferentiableOn ℂ (fun z ↦ g (-z)) (univ \ {0}) :=
    (hg.comp differentiable_neg).differentiableOn
  have han0 : AnalyticAt ℂ (fun z ↦ g (-z)) 0 :=
    (hg.comp differentiable_neg).analyticAt 0
  have hpv := TauCeti.Contour.hasCauchyPV_realSegment_diameter hR hdiff_off
    han0.meromorphicAt
    (le_trans (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ 0) han0.meromorphicOrderAt_nonneg)
  have hres0 : TauCeti.Contour.residue (fun z ↦ g (-z)) 0 = 0 :=
    TauCeti.Contour.residue_eq_zero_of_analyticAt han0
  rw [hres0, mul_zero, zero_sub] at hpv
  have hdirect :
      TauCeti.Contour.HasCauchyPV (fun t : ℝ ↦ (t : ℂ)) (-R) R (fun z ↦ g (-z))
        (∫ t in (-R)..R, g (-(t : ℂ))) := by
    have hderiv1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ (s : ℂ)) t = 1 := fun t ↦ by
      simpa using (hasDerivAt_id t).ofReal_comp.deriv
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ g (-(t : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ)) t) volume (-R) R := by
      simp_rw [hderiv1, mul_one]
      exact ((hg.comp differentiable_neg).continuous.comp
        Complex.continuous_ofReal).intervalIntegrable (-R) R
    have hpv' := (TauCeti.Contour.HasCauchyPVWith.of_integrable
      (f := fun z : ℂ ↦ g (-z)) (γ := fun t : ℝ ↦ (t : ℂ)) ∅ hint).hasCauchyPV
    simpa only [hderiv1, mul_one] using hpv'
  have huniq := hpv.unique hdirect
  have hseg : (∫ t in (-R)..R, g (-(t : ℂ))) = ∫ x in (-R)..R, g (x : ℂ) := by
    simp_rw [← Complex.ofReal_neg]
    simpa using (intervalIntegral.integral_comp_neg (a := (-R : ℝ)) (b := R)
      (fun t : ℝ ↦ g (t : ℂ)))
  have harc :
      (∫ θ in (0 : ℝ)..Real.pi, g (-circleMap 0 R θ) * deriv (circleMap 0 R) θ) =
      -(∫ θ in Real.pi..(2 * Real.pi), g (circleMap 0 R θ) * deriv (circleMap 0 R) θ) := by
    have hshift :
        (∫ θ in (0 : ℝ)..Real.pi, g (-circleMap 0 R θ) * deriv (circleMap 0 R) θ) =
        ∫ u in Real.pi..(Real.pi + Real.pi),
          g (-circleMap 0 R (u - Real.pi)) * deriv (circleMap 0 R) (u - Real.pi) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun θ : ℝ ↦ g (-circleMap 0 R θ) * deriv (circleMap 0 R) θ)
        (a := Real.pi) (b := Real.pi + Real.pi) Real.pi
      simpa only [sub_self, add_sub_cancel_left] using h.symm
    rw [hshift, show Real.pi + Real.pi = 2 * Real.pi by ring]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hc : circleMap 0 R (u - Real.pi) = -circleMap 0 R u := by
      simp only [circleMap, zero_add, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        Complex.exp_pi_mul_I]
      ring
    have hd : deriv (circleMap 0 R) (u - Real.pi) = -deriv (circleMap 0 R) u := by
      rw [deriv_circleMap, deriv_circleMap, hc]
      ring
    rw [hc, hd, neg_neg]
    ring
  rw [hseg, harc, neg_neg] at huniq
  exact huniq

/-- **Semicircular contour reduction.** If `g : ℂ → ℂ` is entire and decomposes on
`ℂ \ {0}` as `g z = g₁ z + g₂ z` where `g₁, g₂` are meromorphic on `ℂ`, analytic on `ℂ \ {0}`,
and have vanishing integrals along the upper and lower semicircles of radius `R` as `R → ∞`, then
`∫_{-R}^R g(x) dx → 2 * π * I * Res(g₁, 0)` as `R → ∞`. -/
theorem tendsto_integral_neg_self_eq_residue_of_semicircles (g g₁ g₂ : ℂ → ℂ)
    (hg : Differentiable ℂ g) (hsplit : ∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = g z)
    (hg₁_mero : MeromorphicOn g₁ Set.univ) (hg₁_off : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g₁ z)
    (hg₂_off : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g₂ z)
    (hupper : Tendsto (fun R : ℝ ↦
      ∫ θ in (0 : ℝ)..Real.pi, g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) atTop (𝓝 0))
    (hlower : Tendsto (fun R : ℝ ↦
      ∫ θ in Real.pi..(2 * Real.pi), g₂ (circleMap 0 R θ) * deriv (circleMap 0 R) θ)
      atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, g (x : ℂ)) atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0)) := by
  have hid : ∀ᶠ R : ℝ in atTop,
      (∫ x in (-R)..R, g (x : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 -
          (∫ θ in (0 : ℝ)..Real.pi, g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) +
          (∫ θ in Real.pi..(2 * Real.pi), g₂ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hcirc : circleIntegral g₁ 0 R =
        2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 := by
      have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
        (c := (0 : ℂ)) hR {0} (fun z _ ↦ hg₁_mero z (Set.mem_univ z)) (by simp [hR])
        (fun z _ hz ↦ by
          by_contra hz0
          have hne : z ≠ 0 := by simpa using hz0
          exact hz.not_ge (hg₁_off z hne).meromorphicOrderAt_nonneg)
      simpa only [Finset.sum_singleton] using hres
    have hderiv_cm : deriv (circleMap 0 R) = fun θ : ℝ ↦ circleMap 0 R θ * Complex.I :=
      funext (deriv_circleMap 0 R)
    have hcont_deriv : Continuous (deriv (circleMap 0 R)) :=
      hderiv_cm ▸ ((continuous_circleMap 0 R).mul continuous_const)
    have hne : ∀ θ : ℝ, circleMap 0 R θ ≠ 0 := fun θ ↦ by
      simpa using circleMap_ne_center (c := (0 : ℂ)) (θ := θ) hR.ne'
    have hint1 : IntervalIntegrable
        (fun θ : ℝ ↦ g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) volume 0 Real.pi := by
      refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
      exact ((hg₁_off _ (hne θ)).continuousAt.comp_continuousWithinAt
        (continuous_circleMap 0 R).continuousWithinAt).mul hcont_deriv.continuousWithinAt
    have hint2 : IntervalIntegrable
        (fun θ : ℝ ↦ g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ)
        volume Real.pi (2 * Real.pi) := by
      refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
      exact ((hg₁_off _ (hne θ)).continuousAt.comp_continuousWithinAt
        (continuous_circleMap 0 R).continuousWithinAt).mul hcont_deriv.continuousWithinAt
    have hcircle_split : circleIntegral g₁ 0 R =
        (∫ θ in (0 : ℝ)..Real.pi, g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) +
        (∫ θ in Real.pi..(2 * Real.pi), g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) := by
      have hcs : circleIntegral g₁ 0 R =
          ∫ θ in (0 : ℝ)..2 * Real.pi, g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ := by
        simp [circleIntegral, smul_eq_mul, mul_comm]
      rw [hcs]
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hg1_eq : (∫ θ in Real.pi..(2 * Real.pi), g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) =
        (∫ θ in Real.pi..(2 * Real.pi), g (circleMap 0 R θ) * deriv (circleMap 0 R) θ) -
        (∫ θ in Real.pi..(2 * Real.pi), g₂ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) := by
      have hintg : IntervalIntegrable
          (fun θ : ℝ ↦ g (circleMap 0 R θ) * deriv (circleMap 0 R) θ)
          volume Real.pi (2 * Real.pi) :=
        ((hg.continuous.comp (continuous_circleMap 0 R)).mul hcont_deriv).intervalIntegrable _ _
      have hintg2 : IntervalIntegrable
          (fun θ : ℝ ↦ g₂ (circleMap 0 R θ) * deriv (circleMap 0 R) θ)
          volume Real.pi (2 * Real.pi) := by
        refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
        exact ((hg₂_off _ (hne θ)).continuousAt.comp_continuousWithinAt
          (continuous_circleMap 0 R).continuousWithinAt).mul hcont_deriv.continuousWithinAt
      rw [← intervalIntegral.integral_sub hintg hintg2]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← hsplit _ (hne θ)]
      ring
    rw [hcirc, hg1_eq, integral_circleMap_lower_semicircle_eq_segment g hg hR] at hcircle_split
    linear_combination -hcircle_split
  have hlim : Tendsto (fun R : ℝ ↦
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 -
        (∫ θ in (0 : ℝ)..Real.pi, g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) +
        (∫ θ in Real.pi..(2 * Real.pi), g₂ (circleMap 0 R θ) * deriv (circleMap 0 R) θ))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0)) := by
    simpa using (tendsto_const_nhds.sub hupper).add hlower
  exact hlim.congr' (hid.mono fun _ h ↦ h.symm)

/-- When the real restriction of `g` is Lebesgue integrable, the semicircular contour reduction
evaluates the global Lebesgue integral `∫ x : ℝ, g x = 2 * π * I * Res(g₁, 0)`. -/
theorem integral_eq_residue_of_semicircles (g g₁ g₂ : ℂ → ℂ)
    (hg : Differentiable ℂ g) (hsplit : ∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = g z)
    (hg₁_mero : MeromorphicOn g₁ Set.univ) (hg₁_off : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g₁ z)
    (hg₂_off : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g₂ z)
    (hupper : Tendsto (fun R : ℝ ↦
      ∫ θ in (0 : ℝ)..Real.pi, g₁ (circleMap 0 R θ) * deriv (circleMap 0 R) θ) atTop (𝓝 0))
    (hlower : Tendsto (fun R : ℝ ↦
      ∫ θ in Real.pi..(2 * Real.pi), g₂ (circleMap 0 R θ) * deriv (circleMap 0 R) θ)
      atTop (𝓝 0))
    (hint : Integrable (fun x : ℝ ↦ g (x : ℂ))) :
    (∫ x : ℝ, g (x : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id)
    (tendsto_integral_neg_self_eq_residue_of_semicircles g g₁ g₂ hg hsplit
      hg₁_mero hg₁_off hg₂_off hupper hlower)

end Complex

/-! ### Master General Borwein Integral Formula -/

namespace Real

/-- Lebesgue integrability of the product of `n` rescaled `Real.sinc` factors whenever `2 ≤ n`
and every frequency `a j` is strictly positive. -/
theorem integrable_prod_sinc {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ j : Fin n, 0 < a j) :
    Integrable (fun x : ℝ ↦ ∏ j : Fin n, Real.sinc (a j * x)) := by
  have hcont : Continuous (fun x : ℝ ↦ ∏ j : Fin n, Real.sinc (a j * x)) := by
    fun_prop
  let a₀ : ℝ := a ⟨0, by omega⟩
  let a₁ : ℝ := a ⟨1, by omega⟩
  have ha₀ : 0 < a₀ := ha ⟨0, by omega⟩
  have ha₁ : 0 < a₁ := ha ⟨1, by omega⟩
  let C : ℝ := 2 * max 1 (a₀ * a₁)⁻¹
  have hdom : Integrable (fun x : ℝ ↦ C * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁]
  have hsub : {j₀, j₁} ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have hsplit : (∏ j : Fin n, |Real.sinc (a j * x)|) =
      (|Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)|) *
        ∏ j ∈ Finset.univ \ {j₀, j₁}, |Real.sinc (a j * x)| := by
    rw [← Finset.prod_sdiff hsub, Finset.prod_pair hj₀₁]
    ring
  have hrest : (∏ j ∈ Finset.univ \ {j₀, j₁}, |Real.sinc (a j * x)|) ≤ 1 := by
    induction (Finset.univ \ {j₀, j₁}) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans
        ((mul_one _).trans_le (Real.abs_sinc_le_one _))
  have hfirst : |Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)| ≤ C * (1 + x ^ 2)⁻¹ := by
    have h1xsq : 0 < 1 + x ^ 2 := by positivity
    rw [le_mul_inv_iff₀ h1xsq]
    rcases le_total (|x|) 1 with hx | hx
    · have hx2 : 1 + x ^ 2 ≤ 2 := by
        have hsq : x ^ 2 ≤ 1 := by
          rw [← sq_abs x]
          nlinarith [abs_nonneg x]
        linarith
      have hprod1 : |Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)| ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg _)).trans
          ((mul_one _).trans_le (Real.abs_sinc_le_one _))
      have hC2 : 2 ≤ C := by
        have hm : 1 ≤ max (1 : ℝ) (a₀ * a₁)⁻¹ := le_max_left 1 _
        linarith
      nlinarith
    · have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
      have hxne : x ≠ 0 := abs_pos.mp hxpos
      have hs0 : |Real.sinc (a₀ * x)| ≤ (a₀ * |x|)⁻¹ := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero ha₀.ne' hxne), abs_div, abs_mul,
          abs_of_pos ha₀, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
      have hs1 : |Real.sinc (a₁ * x)| ≤ (a₁ * |x|)⁻¹ := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero ha₁.ne' hxne), abs_div, abs_mul,
          abs_of_pos ha₁, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
      have hprod_le : |Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)| ≤ (a₀ * a₁)⁻¹ * (x ^ 2)⁻¹ := by
        have h1 : |Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)| ≤
            (a₀ * |x|)⁻¹ * (a₁ * |x|)⁻¹ :=
          mul_le_mul hs0 hs1 (abs_nonneg _) (by positivity)
        have h2 : (a₀ * |x|)⁻¹ * (a₁ * |x|)⁻¹ = (a₀ * a₁)⁻¹ * (x ^ 2)⁻¹ := by
          rw [← sq_abs x]
          field_simp
        linarith
      have hfrac : (1 + x ^ 2) * (x ^ 2)⁻¹ ≤ 2 := by
        have hx2pos : 0 < x ^ 2 := by nlinarith [sq_abs x]
        rw [mul_inv_le_iff₀ hx2pos]
        have hx2ge : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
        linarith
      have hm : (a₀ * a₁)⁻¹ ≤ max (1 : ℝ) (a₀ * a₁)⁻¹ := le_max_right 1 _
      calc
        |Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)| * (1 + x ^ 2)
            ≤ ((a₀ * a₁)⁻¹ * (x ^ 2)⁻¹) * (1 + x ^ 2) := by gcongr
        _ = (a₀ * a₁)⁻¹ * ((1 + x ^ 2) * (x ^ 2)⁻¹) := by ring
        _ ≤ max (1 : ℝ) (a₀ * a₁)⁻¹ * 2 := by gcongr
        _ = C := by ring
  calc
    (∏ j : Fin n, |Real.sinc (a j * x)|)
        = (|Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)|) *
            ∏ j ∈ Finset.univ \ {j₀, j₁}, |Real.sinc (a j * x)| := hsplit
    _ ≤ (|Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)|) * 1 := by gcongr
    _ = |Real.sinc (a₀ * x)| * |Real.sinc (a₁ * x)| := mul_one _
    _ ≤ C * (1 + x ^ 2)⁻¹ := hfirst

/-- Closed-form value of the Borwein integral for `n` positive frequencies `a`:
`π / (2 ^ (n - 1) * (n - 1)! * ∏ j, a j)` times the positive-frequency signed power sum. -/
noncomputable def borweinIntegralValue {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  Real.pi / ((2 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * ∏ j : Fin n, a j) *
    ∑ σ : Fin n → Bool,
      if 0 < borweinFreq a σ then borweinFreq a σ ^ (n - 1) * borweinParity σ else 0

/-- Definitional unfolding of `Real.borweinIntegralValue`. -/
theorem borweinIntegralValue_def {n : ℕ} (a : Fin n → ℝ) :
    borweinIntegralValue a =
      Real.pi / ((2 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * ∏ j : Fin n, a j) *
        ∑ σ : Fin n → Bool,
          if 0 < borweinFreq a σ then borweinFreq a σ ^ (n - 1) * borweinParity σ else 0 := rfl

private noncomputable def borweinJ (n : ℕ) (a : Fin n → ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (2 * Complex.I)⁻¹ ^ n *
    ∑ σ : Fin n → Bool,
      (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
        (x : ℂ) ^ (-((n - k : ℕ) : ℤ)) *
        Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))

private noncomputable def borweinB (n : ℕ) (a : Fin n → ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (2 * Complex.I)⁻¹ ^ n *
    ∑ σ : Fin n → Bool,
      (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
        (x : ℂ) ^ (-((n - 1 - k : ℕ) : ℤ)) *
        Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))

private lemma borweinJ_continuousOn (n k : ℕ) (a : Fin n → ℝ) :
    ContinuousOn (borweinJ n a k) (Set.Ioi (0 : ℝ)) := by
  refine continuousOn_const.mul ?_
  have hsum : ∀ s : Finset (Fin n → Bool), ContinuousOn
      (fun x : ℝ ↦ ∑ σ ∈ s,
        (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
          (x : ℂ) ^ (-((n - k : ℕ) : ℤ)) *
          Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert σ s hσ ih =>
      simp only [Finset.sum_insert hσ]
      refine ContinuousOn.add ((continuousOn_const.mul ?_).mul ?_) ih
      · exact ContinuousOn.zpow₀ continuous_ofReal.continuousOn (-((n - k : ℕ) : ℤ))
          fun x hx ↦ Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
      · exact (Complex.continuous_exp.comp
          (continuous_const.mul continuous_ofReal)).continuousOn
  exact hsum Finset.univ

private lemma hasDerivAt_borweinB {n k : ℕ} (hk : k < n - 1) (a : Fin n → ℝ) {x : ℝ}
    (hx : x ≠ 0) :
    HasDerivAt (borweinB n a k)
      (borweinJ n a (k + 1) x - (((n - 1 - k : ℕ) : ℂ) * borweinJ n a k x)) x := by
  let m : ℕ := n - 1 - k
  have hterm : ∀ σ : Fin n → Bool,
      HasDerivAt
        (fun t : ℝ ↦
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (t : ℂ) ^ (-(m : ℤ)) *
            Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (t : ℂ)))
        ((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (k + 1) *
          (x : ℂ) ^ (-((n - (k + 1) : ℕ) : ℤ)) *
          Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) -
          ((m : ℂ) * ((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (x : ℂ) ^ (-((n - k : ℕ) : ℤ)) *
            Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))))) x := by
    intro σ
    have hd_pow_real : HasDerivAt (fun t : ℝ ↦ t ^ (-(m : ℤ)))
        (((-(m : ℤ) : ℤ) : ℝ) * x ^ (-(m : ℤ) - 1)) x :=
      hasDerivAt_zpow (-(m : ℤ)) x (Or.inl hx)
    have hd_pow := hd_pow_real.ofReal_comp
    have hd_exp : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (t : ℂ)))
        ((Complex.I * (borweinFreq a σ : ℂ)) *
          Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (borweinFreq a σ : ℂ) * (t : ℂ))
          (Complex.I * (borweinFreq a σ : ℂ)) x := by
        simpa using (hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * (borweinFreq a σ : ℂ))
      have h := hlin.cexp
      rwa [mul_comm _ (Complex.I * (borweinFreq a σ : ℂ))] at h
    have hprod := (hd_pow.mul hd_exp).const_mul
      ((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k)
    refine hprod.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Function.comp_def, Pi.mul_apply]
      rw [Complex.ofReal_zpow]
      ring
    · have hz1 : (-(m : ℤ) : ℤ) = -((n - (k + 1) : ℕ) : ℤ) := by omega
      have hpow_eq : (((((-(m : ℤ) : ℤ) : ℝ) * x ^ (-(m : ℤ) - 1)) : ℝ) : ℂ) =
          -((m : ℂ) * (x : ℂ) ^ (-((n - k : ℕ) : ℤ))) := by
        have hz2 : (-(m : ℤ) - 1 : ℤ) = -((n - k : ℕ) : ℤ) := by omega
        rw [Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_neg, Int.cast_natCast,
          Complex.ofReal_zpow, hz2]
        ring
      rw [hpow_eq, hz1, Complex.ofReal_zpow, pow_succ]
      ring
  have hsum : HasDerivAt
      (fun t : ℝ ↦ (2 * Complex.I)⁻¹ ^ n *
        (∑ σ ∈ (Finset.univ : Finset (Fin n → Bool)),
          fun t : ℝ ↦ (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (t : ℂ) ^ (-(m : ℤ)) *
            Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (t : ℂ))) t)
      ((2 * Complex.I)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          ((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (k + 1) *
            (x : ℂ) ^ (-((n - (k + 1) : ℕ) : ℤ)) *
            Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) -
            ((m : ℂ) * ((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
              (x : ℂ) ^ (-((n - k : ℕ) : ℤ)) *
              Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)))))) x :=
    (HasDerivAt.sum fun σ _ ↦ hterm σ).const_mul ((2 * Complex.I)⁻¹ ^ n)
  refine hsum.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp only [borweinB, m, Finset.sum_apply]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    simp only [borweinJ, m]
    ring

private lemma tendsto_borweinB_zero {n k : ℕ} (hk : k < n - 1) (a : Fin n → ℝ) :
    Tendsto (borweinB n a k) (𝓝[>] 0) (𝓝 0) := by
  let m : ℕ := n - 1 - k
  have hm_eq : ∀ ε : ℝ, ε ≠ 0 →
      borweinB n a k ε = (2 * Complex.I)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (ε : ℂ) ^ (-(m : ℤ)) *
            (Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) -
              ∑ r ∈ Finset.range (m + 1),
                (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) ^ r / (Nat.factorial r : ℂ)) := by
    intro ε hε
    have hpoly_zero : (2 * Complex.I)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (ε : ℂ) ^ (-(m : ℤ)) *
            (∑ r ∈ Finset.range (m + 1),
              (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) ^ r / (Nat.factorial r : ℂ)) = 0 := by
      have hterm : ∀ σ : Fin n → Bool,
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (ε : ℂ) ^ (-(m : ℤ)) *
            (∑ r ∈ Finset.range (m + 1),
              (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) ^ r / (Nat.factorial r : ℂ)) =
          ∑ r ∈ Finset.range (m + 1),
            (Complex.I ^ (k + r) * (ε : ℂ) ^ (-(m : ℤ) + r) / (Nat.factorial r : ℂ)) *
              ((borweinParity σ * borweinFreq a σ ^ (k + r) : ℝ) : ℂ) := by
        intro σ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_add, mul_pow, mul_pow, pow_add, zpow_add₀ (Complex.ofReal_ne_zero.mpr hε),
          zpow_natCast]
        push_cast
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hzero_in : ∀ r ∈ Finset.range (m + 1),
          (∑ σ : Fin n → Bool, ((borweinParity σ * borweinFreq a σ ^ (k + r) : ℝ) : ℂ)) = 0 := by
        intro r hr
        rw [← Complex.ofReal_sum]
        have hkr : k + r < n := by
          have := Finset.mem_range.mp hr
          omega
        rw [sum_borweinParity_mul_borweinFreq_pow_eq_zero n (k + r) hkr a, Complex.ofReal_zero]
      have hsum0 : (∑ r ∈ Finset.range (m + 1),
          ∑ σ : Fin n → Bool,
            (Complex.I ^ (k + r) * (ε : ℂ) ^ (-(m : ℤ) + r) / (Nat.factorial r : ℂ)) *
              ((borweinParity σ * borweinFreq a σ ^ (k + r) : ℝ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [← Finset.mul_sum, hzero_in r hr, mul_zero]
      rw [hsum0, mul_zero]
    have hdiff_eq : borweinB n a k ε - (2 * Complex.I)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (ε : ℂ) ^ (-(m : ℤ)) *
            (∑ r ∈ Finset.range (m + 1),
              (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) ^ r / (Nat.factorial r : ℂ)) =
        (2 * Complex.I)⁻¹ ^ n *
          ∑ σ : Fin n → Bool,
            (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
              (ε : ℂ) ^ (-(m : ℤ)) *
              (Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) -
                ∑ r ∈ Finset.range (m + 1),
                  (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) ^ r / (Nat.factorial r : ℂ)) := by
      simp only [borweinB, m]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ by ring)
    simpa only [hpoly_zero, sub_zero] using hdiff_eq
  let M : ℝ := (2 : ℝ)⁻¹ ^ n *
    ∑ σ : Fin n → Bool, |borweinFreq a σ| ^ (k + (m + 1)) * Real.exp |borweinFreq a σ|
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖borweinB n a k ε‖ ≤ M * ε := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
    filter_upwards [hIoo] with ε ⟨hε0, hε1⟩
    rw [hm_eq ε hε0.ne', norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
    have hsum_le :
        ‖∑ σ : Fin n → Bool,
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (ε : ℂ) ^ (-(m : ℤ)) *
            (Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) -
              ∑ r ∈ Finset.range (m + 1),
                (Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)) ^ r / (Nat.factorial r : ℂ))‖ ≤
        ∑ σ : Fin n → Bool,
          (|borweinFreq a σ| ^ (k + (m + 1)) * Real.exp |borweinFreq a σ|) * ε := by
      refine norm_sum_le_of_le Finset.univ fun σ _ ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_zpow, Complex.norm_real]
      have hpar1 : ‖borweinParity σ‖ = 1 := by
        rw [norm_eq_abs]
        rcases borweinParity_eq_one_or_neg_one σ with h | h <;> rw [h] <;> norm_num
      rw [hpar1, one_mul]
      let w : ℂ := Complex.I * (borweinFreq a σ : ℂ) * (ε : ℂ)
      have hw_norm : ‖w‖ = |borweinFreq a σ| * ε := by
        dsimp only [w]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          norm_eq_abs, norm_eq_abs, abs_of_pos hε0]
      have hrem : ‖Complex.exp w - ∑ r ∈ Finset.range (m + 1), w ^ r / (Nat.factorial r : ℂ)‖ ≤
          (|borweinFreq a σ| * ε) ^ (m + 1) * Real.exp |borweinFreq a σ| := by
        have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp w (m + 1)
        rw [hw_norm] at h1
        have hexp_le : Real.exp (|borweinFreq a σ| * ε) ≤ Real.exp |borweinFreq a σ| :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) hε1.le)
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have hpow_simp :
          ‖borweinFreq a σ‖ ^ k * ‖ε‖ ^ (-(m : ℤ)) *
            ((|borweinFreq a σ| * ε) ^ (m + 1) * Real.exp |borweinFreq a σ|) =
          (|borweinFreq a σ| ^ (k + (m + 1)) * Real.exp |borweinFreq a σ|) * ε := by
        rw [norm_eq_abs, norm_eq_abs, abs_of_pos hε0, mul_pow, zpow_neg, zpow_natCast]
        have hpow_m : (ε ^ m)⁻¹ * ε ^ (m + 1) = ε := by
          rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hε0.ne'), one_mul]
        calc
          |borweinFreq a σ| ^ k * (ε ^ m)⁻¹ *
              ((|borweinFreq a σ| ^ (m + 1) * ε ^ (m + 1)) * Real.exp |borweinFreq a σ|)
              = (|borweinFreq a σ| ^ k * |borweinFreq a σ| ^ (m + 1)) *
                  ((ε ^ m)⁻¹ * ε ^ (m + 1)) * Real.exp |borweinFreq a σ| := by ring
          _ = (|borweinFreq a σ| ^ (k + (m + 1)) * Real.exp |borweinFreq a σ|) * ε := by
                rw [← pow_add, hpow_m]
                ring
      exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq hpow_simp
    calc
      (2 : ℝ)⁻¹ ^ n * _ ≤ (2 : ℝ)⁻¹ ^ n * _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M * ε := by simp only [M, ← Finset.sum_mul]; ring
  have hlim : Tendsto (fun ε : ℝ ↦ M * ε) (𝓝[>] (0 : ℝ)) (𝓝 (M * 0)) :=
    (tendsto_const_nhds (x := M)).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at hlim
  exact squeeze_zero_norm' hbound hlim

private lemma tendsto_borweinB_atTop {n k : ℕ} (hk : k < n - 1) (a : Fin n → ℝ) :
    Tendsto (borweinB n a k) atTop (𝓝 0) := by
  let m : ℕ := n - 1 - k
  have hm_ge : 1 ≤ m := by omega
  let M : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, |borweinFreq a σ| ^ k
  have hbound : ∀ᶠ R : ℝ in atTop, ‖borweinB n a k R‖ ≤ M * R⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    rw [borweinB, norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
    have hsum_le :
        ‖∑ σ : Fin n → Bool,
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ k *
            (R : ℂ) ^ (-(m : ℤ)) *
            Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (R : ℂ))‖ ≤
        ∑ σ : Fin n → Bool, |borweinFreq a σ| ^ k * R⁻¹ := by
      refine norm_sum_le_of_le Finset.univ fun σ _ ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_zpow, Complex.norm_real]
      have hpar1 : ‖borweinParity σ‖ = 1 := by
        rw [norm_eq_abs]
        rcases borweinParity_eq_one_or_neg_one σ with h | h <;> rw [h] <;> norm_num
      have hexp1 : ‖Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (R : ℂ))‖ = 1 := by
        have hex : Complex.I * (borweinFreq a σ : ℂ) * (R : ℂ) =
            ((borweinFreq a σ * R : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hex, Complex.norm_exp_ofReal_mul_I]
      have hR_le : ‖R‖ ^ (-(m : ℤ)) ≤ R⁻¹ := by
        rw [norm_eq_abs, abs_of_pos hR0, zpow_neg, zpow_natCast, ← inv_pow]
        exact (pow_le_pow_of_le_one (inv_nonneg.mpr hR0.le)
          (inv_le_one_of_one_le₀ hR) hm_ge).trans_eq (pow_one R⁻¹)
      rw [hpar1, one_mul, hexp1, mul_one, norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hR_le (by positivity)
    calc
      (2 : ℝ)⁻¹ ^ n * _ ≤ (2 : ℝ)⁻¹ ^ n * _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M * R⁻¹ := by simp only [M, ← Finset.sum_mul]; ring
  have hlim : Tendsto (fun R : ℝ ↦ M * R⁻¹) atTop (𝓝 (M * 0)) :=
    (tendsto_const_nhds (x := M)).mul tendsto_inv_atTop_zero
  rw [mul_zero] at hlim
  exact squeeze_zero_norm' hbound hlim

private lemma borweinJ_top_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    borweinJ n a (n - 1) x =
      (2 : ℂ)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          ((borweinParity σ * borweinFreq a σ ^ (n - 1) : ℝ) : ℂ) *
            ((Real.sin (borweinFreq a σ * x) / x : ℝ) : ℂ) := by
  let τ : (Fin n → Bool) → (Fin n → Bool) := fun σ j ↦ !σ j
  have hτ : Function.Involutive τ := fun σ ↦ by ext j; simp [τ]
  have hsymm :
      (∑ σ : Fin n → Bool,
        (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (n - 1) *
          (x : ℂ) ^ (-((n - (n - 1) : ℕ) : ℤ)) *
          Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))) =
      ∑ σ : Fin n → Bool,
        (borweinParity (τ σ) : ℂ) * (Complex.I * (borweinFreq a (τ σ) : ℂ)) ^ (n - 1) *
          (x : ℂ) ^ (-((n - (n - 1) : ℕ) : ℤ)) *
          Complex.exp (Complex.I * (borweinFreq a (τ σ) : ℂ) * (x : ℂ)) :=
    (hτ.bijective.sum_comp _).symm
  have hdouble :
      2 * borweinJ n a (n - 1) x =
      (2 * Complex.I)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          ((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (n - 1) * (x : ℂ)⁻¹ *
            (Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) -
              Complex.exp (-(Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))))) := by
    rw [two_mul]
    conv_lhs =>
      arg 2
      rw [borweinJ, hsymm]
    rw [borweinJ, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hzpow : -((n - (n - 1) : ℕ) : ℤ) = -1 := by omega
    rw [hzpow, zpow_neg_one]
    simp only [τ, borweinParity_not, borweinFreq_not]
    have hneg_pow :
        ((-1 : ℝ) ^ n * borweinParity σ : ℂ) *
          (Complex.I * ((-borweinFreq a σ : ℝ) : ℂ)) ^ (n - 1) =
        -((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (n - 1)) := by
      have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [show (Complex.I * ((-borweinFreq a σ : ℝ) : ℂ)) =
        (-1 : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) by push_cast; ring, mul_pow]
      have hodd : Odd (n + (n - 1)) := ⟨n - 1, by omega⟩
      push_cast
      calc
        (-1 : ℂ) ^ n * (borweinParity σ : ℂ) *
            ((-1 : ℂ) ^ (n - 1) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (n - 1))
            = (-1 : ℂ) ^ (n + (n - 1)) *
                ((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (n - 1)) := by
              rw [pow_add]; ring
        _ = -((borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ (n - 1)) := by
              rw [hodd.neg_one_pow]; ring
    rw [show Complex.I * ((-borweinFreq a σ : ℝ) : ℂ) * (x : ℂ) =
      -(Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) by push_cast; ring]
    push_cast at hneg_pow ⊢
    rw [hneg_pow]
    ring
  have hI_pow : (Complex.I)⁻¹ ^ n * Complex.I ^ (n - 1) * Complex.I = 1 := by
    rw [mul_assoc, ← pow_succ Complex.I (n - 1), Nat.sub_add_cancel hn, ← mul_pow,
      inv_mul_cancel₀ Complex.I_ne_zero, one_pow]
  have h2_pow : (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ ^ n * 2) = (2 : ℂ)⁻¹ ^ n := by
    rw [mul_left_comm, inv_mul_cancel₀ two_ne_zero, mul_one]
  have hdiv2 : borweinJ n a (n - 1) x = 2⁻¹ * (2 * borweinJ n a (n - 1) x) := by ring
  rw [hdiv2, hdouble, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsin : Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) -
      Complex.exp (-(Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))) =
      2 * Complex.I * ((Real.sin (borweinFreq a σ * x) : ℝ) : ℂ) := by
    have harg1 : Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) =
        ((Real.cos (borweinFreq a σ * x) : ℝ) : ℂ) +
          ((Real.sin (borweinFreq a σ * x) : ℝ) : ℂ) * Complex.I := by
      rw [show Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ) =
        ((borweinFreq a σ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have harg2 : Complex.exp (-(Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))) =
        ((Real.cos (borweinFreq a σ * x) : ℝ) : ℂ) -
          ((Real.sin (borweinFreq a σ * x) : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) =
        -((borweinFreq a σ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [harg1, harg2]
    ring
  rw [hsin, mul_inv, mul_pow, mul_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
  calc
    (2 : ℂ)⁻¹ *
        ((2 : ℂ)⁻¹ ^ n * Complex.I⁻¹ ^ n *
          ((borweinParity σ : ℂ) * (Complex.I ^ (n - 1) * (borweinFreq a σ : ℂ) ^ (n - 1)) *
            (x : ℂ)⁻¹ * (2 * Complex.I * (Real.sin (borweinFreq a σ * x) : ℂ))))
        = ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ ^ n * 2)) *
            (Complex.I⁻¹ ^ n * Complex.I ^ (n - 1) * Complex.I) *
            ((borweinParity σ : ℂ) * (borweinFreq a σ : ℂ) ^ (n - 1) *
              ((Real.sin (borweinFreq a σ * x) : ℂ) / (x : ℂ))) := by ring
    _ = (2 : ℂ)⁻¹ ^ n *
          ((borweinParity σ : ℂ) * (borweinFreq a σ : ℂ) ^ (n - 1) *
            ((Real.sin (borweinFreq a σ * x) : ℂ) / (x : ℂ))) := by
          rw [h2_pow, hI_pow, mul_one]

private lemma tendsto_finsetSum {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {F : Filter ι} (s : Finset ℕ) (f : ℕ → ι → α) (a : ℕ → α)
    (h : ∀ k ∈ s, Tendsto (f k) F (𝓝 (a k))) :
    Tendsto (fun x ↦ ∑ k ∈ s, f k x) F (𝓝 (∑ k ∈ s, a k)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finsetSum_univ {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {G : Filter ℝ}
    (f : ι → ℝ → α) (a : ι → α)
    (h : ∀ k : ι, Tendsto (f k) G (𝓝 (a k))) :
    Tendsto (fun x ↦ ∑ k : ι, f k x) G (𝓝 (∑ k : ι, a k)) := by
  classical
  have h1 : ∀ s : Finset ι, (∀ k ∈ s, Tendsto (f k) G (𝓝 (a k))) →
      Tendsto (fun x ↦ ∑ k ∈ s, f k x) G (𝓝 (∑ k ∈ s, a k)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hs k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  exact h1 Finset.univ fun k _ ↦ h k

/-- **Master General Borwein Integral Formula (Improper Integral).** For every `n ≥ 1` and every
tuple of strictly positive frequencies `a : Fin n → ℝ`,
`∫ x in (-R)..R, ∏ j, Real.sinc (a j * x) → borweinIntegralValue a` as `R → ∞`. -/
theorem tendsto_integral_prod_sinc_atTop {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (ha : ∀ j : Fin n, 0 < a j) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, ∏ j : Fin n, Real.sinc (a j * x)) atTop
      (𝓝 (borweinIntegralValue a)) := by
  let f : ℝ → ℝ := fun x ↦ ∏ j : Fin n, Real.sinc (a j * x)
  have hf_cont : Continuous f := by fun_prop
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
    simp [f, mul_neg, Real.sinc_neg]
  let P : ℂ := ((∏ j : Fin n, a j : ℝ) : ℂ)
  have hP0 : P ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ha j).ne'
  have hmul_sinc : ∀ {x : ℝ}, x ≠ 0 → ∀ c : ℝ, c * Real.sinc (c * x) = Real.sin (c * x) / x := by
    intro x hx c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hc hx)]
      field_simp [hc, hx]
  have hJ0_eq : ∀ {x : ℝ}, x ≠ 0 → borweinJ n a 0 x = P * ((f x : ℝ) : ℂ) := by
    intro x hx
    have hprod : P * ((f x : ℝ) : ℂ) =
        (x : ℂ) ^ (-((n - 0 : ℕ) : ℤ)) *
          ∏ j : Fin n, ((Real.sin (a j * x) : ℝ) : ℂ) := by
      have hxn : (x : ℂ) ^ (-((n - 0 : ℕ) : ℤ)) = ((∏ _j : Fin n, x⁻¹ : ℝ) : ℂ) := by
        simp [zpow_neg, zpow_natCast]
      rw [hxn, ← Complex.ofReal_prod]
      simp only [f, P, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hmul_sinc hx (a j), div_eq_inv_mul]
    have hsum_eq : (2 * Complex.I)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          (borweinParity σ : ℂ) * (Complex.I * (borweinFreq a σ : ℂ)) ^ 0 *
            (x : ℂ) ^ (-((n - 0 : ℕ) : ℤ)) *
            Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ)) =
        (x : ℂ) ^ (-((n - 0 : ℕ) : ℤ)) *
          ((2 * Complex.I)⁻¹ ^ n *
            ∑ σ : Fin n → Bool,
              (borweinParity σ : ℂ) *
                Complex.exp (Complex.I * (borweinFreq a σ : ℂ) * (x : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [pow_zero, mul_one]
      ring
    rw [borweinJ, hsum_eq, ← Complex.prod_sin_eq_sum_exp n a x, ← hprod]
  have hstep : ∀ k ∈ Finset.range (n - 1), ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      (((n - 1 - k).factorial : ℂ) * (∫ x in ε..R, borweinJ n a k x)) -
        (((n - 1 - (k + 1)).factorial : ℂ) * (∫ x in ε..R, borweinJ n a (k + 1) x)) =
        -(((n - 2 - k).factorial : ℂ) * (borweinB n a k R - borweinB n a k ε)) := by
    intro k hk ε R hε hεR
    have hkm : k < n - 1 := Finset.mem_range.mp hk
    have hsub : Set.Icc ε R ⊆ Set.Ioi 0 := (Set.Icc_subset_Ioi_iff hεR).mpr hε
    have hint_j : IntervalIntegrable (borweinJ n a k) volume ε R :=
      ((borweinJ_continuousOn n k a).mono hsub).intervalIntegrable_of_Icc hεR
    have hint_j1 : IntervalIntegrable (borweinJ n a (k + 1)) volume ε R :=
      ((borweinJ_continuousOn n (k + 1) a).mono hsub).intervalIntegrable_of_Icc hεR
    have hderiv : ∀ x ∈ Set.uIcc ε R,
        HasDerivAt (borweinB n a k)
          (borweinJ n a (k + 1) x - (((n - 1 - k : ℕ) : ℂ) * borweinJ n a k x)) x := by
      intro x hx
      rw [Set.uIcc_of_le hεR] at hx
      exact hasDerivAt_borweinB hkm a (ne_of_gt (lt_of_lt_of_le hε hx.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_j1.sub (hint_j.const_mul _))
    rw [intervalIntegral.integral_sub hint_j1 (hint_j.const_mul _),
      intervalIntegral.integral_const_mul] at hftc
    have hfact_eq : n - 1 - k = (n - 2 - k) + 1 := by omega
    have hfact1 : ((n - 1 - k).factorial : ℂ) =
        (((n - 1 - k : ℕ) : ℂ)) * ((n - 2 - k).factorial : ℂ) := by
      conv_lhs => rw [hfact_eq, Nat.factorial_succ]
      have hk2 : n - 2 - k + 1 = n - 1 - k := by omega
      rw [hk2]
      push_cast
      ring
    have hfact2 : n - 1 - (k + 1) = n - 2 - k := by omega
    rw [hfact1, hfact2]
    linear_combination -(((n - 2 - k).factorial : ℂ) * hftc)
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  have hibp_eps : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      P * (Nat.factorial (n - 1) : ℂ) * ((∫ x in ε..R, f x : ℝ) : ℂ) =
        (∫ x in ε..R, borweinJ n a (n - 1) x) -
          ∑ k ∈ Finset.range (n - 1),
            ((n - 2 - k).factorial : ℂ) * (borweinB n a k R - borweinB n a k ε) := by
    intro ε R hε hεR
    have htel := Finset.sum_range_sub'
      (fun k : ℕ ↦ ((n - 1 - k).factorial : ℂ) * (∫ x in ε..R, borweinJ n a k x)) (n - 1)
    have hsum_eq : (∑ k ∈ Finset.range (n - 1),
        ((((n - 1 - k).factorial : ℂ) * (∫ x in ε..R, borweinJ n a k x)) -
          (((n - 1 - (k + 1)).factorial : ℂ) * (∫ x in ε..R, borweinJ n a (k + 1) x)))) =
        ∑ k ∈ Finset.range (n - 1),
          -(((n - 2 - k).factorial : ℂ) * (borweinB n a k R - borweinB n a k ε)) :=
      Finset.sum_congr rfl fun k hk ↦ hstep k hk hε hεR
    rw [hsum_eq, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero] at htel
    have hJ0_int : (∫ x in ε..R, borweinJ n a 0 x) = P * ((∫ x in ε..R, f x : ℝ) : ℂ) := by
      have hcongr : (∫ x in ε..R, borweinJ n a 0 x) = ∫ x in ε..R, P * ((f x : ℝ) : ℂ) :=
        intervalIntegral.integral_congr_ae (hae_ne.mono fun x hx _ ↦ hJ0_eq hx)
      rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hJ0_int] at htel
    simp only [Finset.sum_neg_distrib] at htel
    linear_combination -htel
  let topSmooth : ℝ → ℝ := fun x ↦
    (2 : ℝ)⁻¹ ^ n *
      ∑ σ : Fin n → Bool,
        (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
          (borweinFreq a σ * Real.sinc (borweinFreq a σ * x))
  have htop_cont : Continuous topSmooth := by fun_prop
  have htop_eq : ∀ {x : ℝ}, x ≠ 0 → borweinJ n a (n - 1) x = ((topSmooth x : ℝ) : ℂ) := by
    intro x hx
    rw [borweinJ_top_eq hn a x]
    simp only [topSmooth, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum,
      Complex.ofReal_inv, Complex.ofReal_ofNat, hmul_sinc hx]
  have hR_eq : ∀ R : ℝ, 0 < R →
      P * (Nat.factorial (n - 1) : ℂ) * ((∫ x in (0 : ℝ)..R, f x : ℝ) : ℂ) =
        ((∫ x in (0 : ℝ)..R, topSmooth x : ℝ) : ℂ) -
          ∑ k ∈ Finset.range (n - 1), ((n - 2 - k).factorial : ℂ) * borweinB n a k R := by
    intro R hR
    have hIoo : Set.Ioo (0 : ℝ) R ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hR))
    have hfilt : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        P * (Nat.factorial (n - 1) : ℂ) * ((∫ x in ε..R, f x : ℝ) : ℂ) =
          ((∫ x in ε..R, topSmooth x : ℝ) : ℂ) -
            ∑ k ∈ Finset.range (n - 1),
              ((n - 2 - k).factorial : ℂ) * (borweinB n a k R - borweinB n a k ε) := by
      filter_upwards [hIoo] with ε ⟨hε0, hεR⟩
      have heq := hibp_eps hε0 hεR.le
      have htop_int : (∫ x in ε..R, borweinJ n a (n - 1) x) =
          ((∫ x in ε..R, topSmooth x : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_congr_ae (hae_ne.mono fun x hx _ ↦ htop_eq hx),
          intervalIntegral.integral_ofReal]
      rwa [htop_int] at heq
    have htend_left : ∀ g : ℝ → ℝ, Continuous g →
        Tendsto (fun ε : ℝ ↦ ∫ x in ε..R, g x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, g x)) := by
      intro g hg
      have hcont0 : ContinuousOn (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, g x) (Set.Icc 0 R) := by
        rw [← Set.uIcc_of_le hR.le]
        exact intervalIntegral.continuousOn_primitive_interval hg.continuousOn.integrableOn_uIcc
      have h0 : Tendsto (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, g x) (𝓝[Set.Icc 0 R] 0) (𝓝 0) := by
        have hc := hcont0.continuousWithinAt (Set.left_mem_Icc.mpr hR.le)
        rwa [ContinuousWithinAt, intervalIntegral.integral_same] at hc
      have h0' : Tendsto (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, g x) (𝓝[>] 0) (𝓝 0) := by
        refine h0.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
        filter_upwards [hIoo] with x hx
        exact ⟨hx.1.le, hx.2.le⟩
      have hsub : Tendsto (fun ε : ℝ ↦ (∫ x in (0 : ℝ)..R, g x) - ∫ x in (0 : ℝ)..ε, g x)
          (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, g x)) := by
        simpa using tendsto_const_nhds.sub h0'
      refine hsub.congr' ?_
      filter_upwards [hIoo] with ε _
      exact intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable 0 R) (hg.intervalIntegrable 0 ε)
    have hlhs : Tendsto (fun ε : ℝ ↦
        P * (Nat.factorial (n - 1) : ℂ) * ((∫ x in ε..R, f x : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (P * (Nat.factorial (n - 1) : ℂ) * ((∫ x in (0 : ℝ)..R, f x : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp (htend_left f hf_cont))
    have hrhs_int : Tendsto (fun ε : ℝ ↦ ((∫ x in ε..R, topSmooth x : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((∫ x in (0 : ℝ)..R, topSmooth x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.tendsto _ |>.comp (htend_left topSmooth htop_cont)
    have hrhs_B : Tendsto (fun ε : ℝ ↦
        ∑ k ∈ Finset.range (n - 1),
          ((n - 2 - k).factorial : ℂ) * (borweinB n a k R - borweinB n a k ε))
        (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.range (n - 1),
          ((n - 2 - k).factorial : ℂ) * borweinB n a k R)) := by
      refine tendsto_finsetSum (Finset.range (n - 1)) _ _ fun k hk ↦ ?_
      simpa using tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (tendsto_borweinB_zero (Finset.mem_range.mp hk) a))
    exact tendsto_nhds_unique hlhs ((hrhs_int.sub hrhs_B).congr' (hfilt.mono fun _ h ↦ h.symm))
  have htop_lim : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, topSmooth x) atTop
      (𝓝 ((2 : ℝ)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
            (if 0 < borweinFreq a σ then Real.pi / 2
             else if borweinFreq a σ < 0 then -Real.pi / 2 else 0))) := by
    have hsplit_int : ∀ R : ℝ, (∫ x in (0 : ℝ)..R, topSmooth x) =
        (2 : ℝ)⁻¹ ^ n *
          ∑ σ : Fin n → Bool,
            (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
              ∫ x in (0 : ℝ)..R, Real.sin (borweinFreq a σ * x) / x := by
      intro R
      simp only [topSmooth]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hint_term : ∀ σ ∈ (Finset.univ : Finset (Fin n → Bool)), IntervalIntegrable
          (fun x : ℝ ↦ (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
            (borweinFreq a σ * Real.sinc (borweinFreq a σ * x))) volume 0 R :=
        fun σ _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 R
      rw [intervalIntegral.integral_finsetSum hint_term]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr_ae
        (hae_ne.mono fun x hx _ ↦ hmul_sinc hx (borweinFreq a σ))
    simp_rw [hsplit_int]
    refine tendsto_const_nhds.mul
      (tendsto_finsetSum_univ _ _ fun σ ↦ tendsto_const_nhds.mul ?_)
    rcases lt_trichotomy (borweinFreq a σ) 0 with hlt | heq | hgt
    · simp only [not_lt.mpr hlt.le, ↓reduceIte, hlt]
      have hpos : 0 < -borweinFreq a σ := neg_pos.mpr hlt
      have hneg_lim :
          Tendsto (fun R : ℝ ↦ -∫ x in (0 : ℝ)..R, Real.sin ((-borweinFreq a σ) * x) / x)
            atTop (𝓝 (-Real.pi / 2)) := by
        simpa [neg_div] using (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hpos).neg
      have hcongr : (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (borweinFreq a σ * x) / x) =
          fun R : ℝ ↦ -∫ x in (0 : ℝ)..R, Real.sin ((-borweinFreq a σ) * x) / x := by
        ext R
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [neg_mul, Real.sin_neg, neg_div, neg_neg]
      exact hneg_lim.congr' (Eventually.of_forall (congr_fun hcongr.symm))
    · simp only [heq, lt_irrefl, ↓reduceIte]
      have hz : (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (0 * x) / x) = fun _ ↦ 0 := by
        ext R; simp
      rw [hz]
      exact tendsto_const_nhds
    · simp only [hgt, ↓reduceIte]
      exact TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hgt
  have hsum_pos_eq :
      ((2 : ℝ)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
            (if 0 < borweinFreq a σ then Real.pi / 2
             else if borweinFreq a σ < 0 then -Real.pi / 2 else 0)) =
      (2 : ℝ)⁻¹ * Real.pi / (2 : ℝ) ^ (n - 1) *
        ∑ σ : Fin n → Bool,
          if 0 < borweinFreq a σ then borweinFreq a σ ^ (n - 1) * borweinParity σ else 0 := by
    let gpos : (Fin n → Bool) → ℝ := fun σ ↦
      if 0 < borweinFreq a σ then borweinFreq a σ ^ (n - 1) * borweinParity σ else 0
    have hsplit3 :
        (∑ σ : Fin n → Bool,
          (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
            (if 0 < borweinFreq a σ then Real.pi / 2
             else if borweinFreq a σ < 0 then -Real.pi / 2 else 0)) =
        (Real.pi / 2) * (∑ σ : Fin n → Bool, gpos σ) +
        (Real.pi / 2) * (∑ σ : Fin n → Bool, gpos (fun j ↦ !σ j)) := by
      have hperm : (∑ σ : Fin n → Bool, gpos (fun j ↦ !σ j)) =
          ∑ σ : Fin n → Bool,
            if borweinFreq a σ < 0 then -(borweinFreq a σ ^ (n - 1) * borweinParity σ) else 0 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [gpos, borweinFreq_not, neg_pos, borweinParity_not]
        split_ifs
        · rw [neg_eq_neg_one_mul, mul_pow]
          have hodd : Odd ((n - 1) + n) := ⟨n - 1, by omega⟩
          calc
            (-1 : ℝ) ^ (n - 1) * borweinFreq a σ ^ (n - 1) * ((-1 : ℝ) ^ n * borweinParity σ)
                = (-1 : ℝ) ^ ((n - 1) + n) * (borweinFreq a σ ^ (n - 1) * borweinParity σ) := by
                  rw [pow_add]; ring
            _ = -(borweinFreq a σ ^ (n - 1) * borweinParity σ) := by
                  rw [hodd.neg_one_pow]; ring
        · rfl
      rw [hperm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [gpos]
      rcases lt_trichotomy (borweinFreq a σ) 0 with hlt | heq | hgt
      · simp only [not_lt.mpr hlt.le, ↓reduceIte, hlt]; ring
      · simp only [heq, lt_irrefl, ↓reduceIte, mul_zero, add_zero]
      · simp only [hgt, ↓reduceIte, not_lt.mpr hgt.le]; ring
    let τ : (Fin n → Bool) → (Fin n → Bool) := fun σ j ↦ !σ j
    have hτ : Function.Involutive τ := fun σ ↦ by ext j; simp [τ]
    have hinv_sum : (∑ σ : Fin n → Bool, gpos (τ σ)) = ∑ σ : Fin n → Bool, gpos σ :=
      hτ.bijective.sum_comp gpos
    have h2n : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n - 1) * (2 : ℝ)⁻¹ := by
      conv_lhs =>
        arg 2
        rw [← Nat.sub_add_cancel hn]
      exact pow_succ ((2 : ℝ)⁻¹) (n - 1)
    rw [hsplit3, hinv_sum, h2n]
    dsimp only [gpos]
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]
    ring
  have hB_lim : Tendsto (fun R : ℝ ↦
      ∑ k ∈ Finset.range (n - 1), ((n - 2 - k).factorial : ℂ) * borweinB n a k R) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _ ∈ Finset.range (n - 1), (0 : ℂ) by simp]
    exact tendsto_finsetSum (Finset.range (n - 1)) _ _ fun k hk ↦ by
      simpa using tendsto_const_nhds.mul (tendsto_borweinB_atTop (Finset.mem_range.mp hk) a)
  have hC_lim : Tendsto (fun R : ℝ ↦
      P * (Nat.factorial (n - 1) : ℂ) * ((∫ x in (0 : ℝ)..R, f x : ℝ) : ℂ)) atTop
      (𝓝 (((2 : ℝ)⁻¹ * borweinIntegralValue a : ℝ) * (P * (Nat.factorial (n - 1) : ℂ)))) := by
    have h1 : Tendsto (fun R : ℝ ↦
        ((∫ x in (0 : ℝ)..R, topSmooth x : ℝ) : ℂ) -
          ∑ k ∈ Finset.range (n - 1), ((n - 2 - k).factorial : ℂ) * borweinB n a k R) atTop
        (𝓝 ((((2 : ℝ)⁻¹ ^ n *
          ∑ σ : Fin n → Bool,
            (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
              (if 0 < borweinFreq a σ then Real.pi / 2
               else if borweinFreq a σ < 0 then -Real.pi / 2 else 0) : ℝ) : ℂ) - 0)) :=
      ((Complex.continuous_ofReal.tendsto _).comp htop_lim).sub hB_lim
    have htarget :
        ((((2 : ℝ)⁻¹ ^ n *
          ∑ σ : Fin n → Bool,
            (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
              (if 0 < borweinFreq a σ then Real.pi / 2
               else if borweinFreq a σ < 0 then -Real.pi / 2 else 0) : ℝ) : ℂ) - 0) =
        (((2 : ℝ)⁻¹ * borweinIntegralValue a : ℝ) : ℂ) * (P * (Nat.factorial (n - 1) : ℂ)) := by
      have hP_ne_real : (∏ j : Fin n, a j : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ha j).ne'
      have hreal : ((2 : ℝ)⁻¹ ^ n *
          ∑ σ : Fin n → Bool,
            (borweinParity σ * borweinFreq a σ ^ (n - 1)) *
              (if 0 < borweinFreq a σ then Real.pi / 2
               else if borweinFreq a σ < 0 then -Real.pi / 2 else 0)) =
          ((2 : ℝ)⁻¹ * borweinIntegralValue a) *
            ((∏ j : Fin n, a j : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
        rw [hsum_pos_eq, borweinIntegralValue_def]
        field_simp [hP_ne_real, Nat.factorial_ne_zero (n - 1)]
      simpa [P] using congrArg Complex.ofReal hreal
    rw [htarget] at h1
    exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (hR_eq R hR).symm)
  have hPfact0 : P * (Nat.factorial (n - 1) : ℂ) ≠ 0 :=
    mul_ne_zero hP0 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))
  have hhalf_lim : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, f x) atTop
      (𝓝 ((2 : ℝ)⁻¹ * borweinIntegralValue a)) := by
    have hmul_inv := (tendsto_const_nhds (x := (P * (Nat.factorial (n - 1) : ℂ))⁻¹)).mul hC_lim
    have hsimp_lhs : (fun R : ℝ ↦
        (P * (Nat.factorial (n - 1) : ℂ))⁻¹ *
          (P * (Nat.factorial (n - 1) : ℂ) * ((∫ x in (0 : ℝ)..R, f x : ℝ) : ℂ))) =
        fun R : ℝ ↦ ((∫ x in (0 : ℝ)..R, f x : ℝ) : ℂ) := by
      ext R; rw [← mul_assoc, inv_mul_cancel₀ hPfact0, one_mul]
    have hsimp_rhs :
        (P * (Nat.factorial (n - 1) : ℂ))⁻¹ *
          ((((2 : ℝ)⁻¹ * borweinIntegralValue a : ℝ) : ℂ) *
            (P * (Nat.factorial (n - 1) : ℂ))) =
        (((2 : ℝ)⁻¹ * borweinIntegralValue a : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm _ ((((2 : ℝ)⁻¹ * borweinIntegralValue a : ℝ) : ℂ)),
        mul_assoc, inv_mul_cancel₀ hPfact0, mul_one]
    rw [hsimp_lhs, hsimp_rhs] at hmul_inv
    simpa [Function.comp_def] using
      (Complex.continuous_re.tendsto (((2 : ℝ)⁻¹ * borweinIntegralValue a : ℝ) : ℂ)).comp hmul_inv
  have hsym_eq : ∀ R : ℝ, (∫ x in (-R)..R, f x) = 2 * ∫ x in (0 : ℝ)..R, f x := by
    intro R
    have hneg : (∫ x in (-R)..0, f x) = ∫ x in (0 : ℝ)..R, f x := by
      simpa only [hf_even, neg_zero] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) f).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-R) 0) (hf_cont.intervalIntegrable 0 R), hneg, two_mul]
  have htwo_lim : Tendsto (fun R : ℝ ↦ 2 * ∫ x in (0 : ℝ)..R, f x) atTop
      (𝓝 (borweinIntegralValue a)) := by
    simpa using hhalf_lim.const_mul (2 : ℝ)
  exact htwo_lim.congr fun R ↦ (hsym_eq R).symm

/-- **Master General Borwein Integral Formula (Lebesgue Integral).** For every `n ≥ 2` and every
tuple of strictly positive frequencies `a : Fin n → ℝ`,
`∫ x : ℝ, ∏ j, Real.sinc (a j * x) = borweinIntegralValue a`. -/
theorem integral_prod_sinc {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ j : Fin n, 0 < a j) :
    (∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) = borweinIntegralValue a :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (integrable_prod_sinc hn a ha)
      tendsto_neg_atTop_atBot tendsto_id)
    (tendsto_integral_prod_sinc_atTop (by omega) a ha)

end Real
