module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generalized Hypergeometric Function `₂F₂` and Luke's Large-Argument Asymptotics

This module extends the positive-argument asymptotic expansion of `Real.kummerM` to all `0 < a, b`,
defines the generalized hypergeometric function `₂F₂(a₁, a₂; b₁, b₂; z)` over `ℂ` and `ℝ`, and
proves Luke's large-argument asymptotic expansion on `(0, ∞)` under standard Lean axioms:

1. **Unrestricted Kummer asymptotics**: `Real.kummerM_eq_add_mul_kummerM` shifts `b - a` up by `1`,
   giving `M(a, b, z) = (Γ(b)/Γ(a)) z^(a - b) e^z (1 + O(z⁻¹))` for all `0 < a` and `0 < b`.
2. **Generalized hypergeometric `₂F₂`**: `Complex.hypergeometric2F2` and `Real.hypergeometric2F2`,
   Gamma bridge to `Complex.regularizedHGFun`, series API, symmetries, cancellation to `kummerM`,
   positivity and monotonicity, Beta integral (`0 < a₂ < b₂`), and contiguous step identity.
3. **Luke's asymptotic expansion**: for all `0 < a₁, a₂, b₁, b₂`,
   `₂F₂(a₁, a₂; b₁, b₂; z) = (Γ(b₁)Γ(b₂)/(Γ(a₁)Γ(a₂))) z^(a₁ + a₂ - b₁ - b₂) e^z (1 + O(z⁻¹))`.

## Main declarations

* `Real.kummerM_eq_add_mul_kummerM`, `Real.kummerM_asymptotic_isBigO`,
  `Real.tendsto_kummerM_div_asymptotic`, `Real.kummerM_isEquivalent_atTop`.
* `Complex.hypergeometric2F2`, `Complex.hypergeometric2F2_eq_Gamma_mul_regularizedHGFun`,
  `Real.hypergeometric2F2`, `Real.hypergeometric2F2_eq_beta_integral_kummerM`,
  `Real.hypergeometric2F2_eq_add_mul_hypergeometric2F2`.
* `Real.hypergeometric2F2_asymptotic_isBigO`, `Real.tendsto_hypergeometric2F2_div_asymptotic`,
  `Real.hypergeometric2F2_isEquivalent_atTop`.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set Topology
open scoped Interval Nat

section Helpers

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n <;> simp [ascPochhammer_succ_eval, *]

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_mono {a a' : ℝ} (ha : 0 ≤ a) (hle : a ≤ a') (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval a' := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_eval_nonneg (ha.trans hle) k)

private lemma div_ascPochhammer_succ_decomp (c : ℝ) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    c / ((ascPochhammer ℝ (k + 1)).eval b * ((k + 1)! : ℝ)) =
      c / ((ascPochhammer ℝ (k + 1)).eval (b + 1) * ((k + 1)! : ℝ)) +
        c / (b * (b + 1) * (ascPochhammer ℝ k).eval (b + 2) * (k ! : ℝ)) := by
  have hstep : (b + 1) * (ascPochhammer ℝ k).eval (b + 2) =
      (ascPochhammer ℝ k).eval (b + 1) * (b + 1 + k) := by
    have hL := eval_ascPochhammer_succ_left k (b + 1)
    rw [show b + 1 + 1 = b + 2 by ring] at hL; rw [← hL, ascPochhammer_succ_eval]
  rw [eval_ascPochhammer_succ_left k b, eval_ascPochhammer_succ_left k (b + 1),
    show b + 1 + 1 = b + 2 by ring, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hb.ne', (by linarith : b + 1 ≠ 0), (by positivity : (k + 1 : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k ! : ℝ) ≠ 0),
    (ascPochhammer_pos k (b + 1) (by linarith)).ne',
    (ascPochhammer_pos k (b + 2) (by linarith)).ne']
  linear_combination c * hstep

private lemma hasSum_shift_one {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else f (n - 1)) S := by
  rw [← hasSum_nat_add_iff' 1]; simpa using hf

private lemma le_of_hasSum_nonneg {f : ℕ → ℝ} {S : ℝ} (hs : HasSum f S) (i : ℕ)
    (hnn : ∀ k, 0 ≤ f k) : f i ≤ S :=
  hasSum_le (fun k ↦ by split_ifs with h <;> [exact h ▸ le_rfl; exact hnn k])
    (hasSum_ite_eq i (f i)) hs

private lemma tendsto_one_of_sub_one_isBigO_inv {Q : ℝ → ℝ}
    (hO : (fun z : ℝ ↦ Q z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹) : Tendsto Q atTop (𝓝 1) := by
  simpa using (hO.trans_tendsto tendsto_inv_atTop_zero).add_const (1 : ℝ)

private lemma isBigO_inv_of_step {F F₁ F₂ A A₁ A₂ : ℝ → ℝ} (c : ℝ)
    (h₁ : (fun z ↦ F₁ z / A₁ z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹)
    (h₂ : (fun z ↦ F₂ z / A₂ z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹)
    (heq : ∀ᶠ z in atTop, F z / A z - 1 = c * z⁻¹ * (F₁ z / A₁ z) + (F₂ z / A₂ z - 1)) :
    (fun z ↦ F z / A z - 1) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  have hbdd := (tendsto_one_of_sub_one_isBigO_inv h₁).isBigO_one ℝ
  have ht1 : (fun z : ℝ ↦ c * z⁻¹ * (F₁ z / A₁ z)) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    simpa only [mul_one] using ((isBigO_refl (fun z : ℝ ↦ z⁻¹) atTop).const_mul_left c).mul hbdd
  exact (ht1.add h₂).congr' (heq.mono fun _ hz ↦ hz.symm) EventuallyEq.rfl

private lemma rpow_le_max_on_Icc_half_one {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) (γ : ℝ) :
    t ^ γ ≤ max 1 ((2 : ℝ) ^ (-γ)) := by
  rcases le_or_gt 0 γ with hγ | hγ
  · exact (Real.rpow_le_one (by linarith) ht2 hγ).trans (le_max_left _ _)
  · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) ht1 hγ.le
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at hle
    exact hle.trans (le_max_right _ _)

end Helpers

/-! ### Part 1: Unrestricted Positive-Argument Asymptotics of `Real.kummerM` -/

namespace Real

private lemma add_natCast_ne_zero_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ofReal_add_natCast_ne_zero {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (b : ℂ) + n ≠ 0 := by exact_mod_cast hb n

private lemma hasSum_real_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
      z ^ n) (kummerM a b z) := by
  rw [kummerM_def]
  refine (Complex.hasSum_re
    (Complex.hasSum_kummerM (a : ℂ) (ofReal_add_natCast_ne_zero hb) (z : ℂ))).congr_fun fun n ↦ ?_
  rw [show (ascPochhammer ℂ n).eval (a : ℂ) / ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) *
      (z : ℂ) ^ n = ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * z ^ n : ℝ)) : ℂ) by
    simp [ofReal_ascPochhammer_eval], Complex.ofReal_re]

/-- **Contiguous step identity for `Real.kummerM`**: for `0 < b`,
`M(a, b, z) = M(a, b + 1, z) + (a / (b * (b + 1))) * z * M(a + 1, b + 2, z)`. -/
theorem kummerM_eq_add_mul_kummerM (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    kummerM a b z = kummerM a (b + 1) z + a / (b * (b + 1)) * z * kummerM (a + 1) (b + 2) z := by
  have hs0 := hasSum_real_kummerM a (add_natCast_ne_zero_of_pos hb) z
  have hs1 := hasSum_real_kummerM a (add_natCast_ne_zero_of_pos (by linarith : 0 < b + 1)) z
  have hs2 := hasSum_shift_one ((hasSum_real_kummerM (a + 1)
    (add_natCast_ne_zero_of_pos (by linarith : 0 < b + 2)) z).mul_left (a / (b * (b + 1)) * z))
  refine hs0.unique ((hs1.add hs2).congr_fun fun n ↦ ?_)
  rcases n with _ | k
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [div_ascPochhammer_succ_decomp ((ascPochhammer ℝ (k + 1)).eval a) hb k, add_mul]
    congr 1; rw [eval_ascPochhammer_succ_left k a, pow_succ']
    simp only [div_eq_mul_inv, mul_inv]; ring

private lemma kummerM_asymptotic_isBigO_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun z : ℝ ↦ kummerM a b z / ((Gamma b / Gamma a) * z ^ (a - b) * exp z) - 1) =O[atTop]
      fun z : ℝ ↦ z⁻¹ := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (Complex.kummerM_ofReal_asymptotic_isBigO ha hab)
  refine isBigO_iff.mpr ⟨|C| + |(b - a) * (1 - a)|, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with z hz hz1
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  let Rz := kummerM a b z / ((Gamma b / Gamma a) * z ^ (a - b) * exp z) - 1
  have heq : Complex.kummerM (a : ℂ) (b : ℂ) (z : ℂ) /
        (((Gamma b / Gamma a) * exp z * z ^ (a - b) : ℝ) : ℂ) -
        (1 + (((b - a) * (1 - a) / z : ℝ) : ℂ)) = ((Rz - (b - a) * (1 - a) / z : ℝ) : ℂ) := by
    dsimp [Rz]; rw [complex_kummerM_ofReal, mul_right_comm (Gamma b / Gamma a) (exp z)]
    push_cast; ring
  rw [heq, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_of_nonneg (by positivity)] at hz
  rw [norm_eq_abs, norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
  have h1 : |Rz - (b - a) * (1 - a) / z| ≤ |C| * z⁻¹ :=
    hz.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hz_pos).mpr (by nlinarith))
        (abs_nonneg C)))
  have htri := abs_add_le (Rz - (b - a) * (1 - a) / z) ((b - a) * (1 - a) / z)
  rw [sub_add_cancel, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hz_pos)] at htri
  rw [div_eq_mul_inv] at h1
  dsimp [Rz] at h1 htri ⊢; rw [add_mul]; linarith

private lemma kummerM_asymptotic_isBigO_aux :
    ∀ (n : ℕ) {a b : ℝ}, 0 < a → 0 < b → a - b ≤ (n : ℝ) →
      (fun z : ℝ ↦ kummerM a b z / ((Gamma b / Gamma a) * z ^ (a - b) * exp z) - 1) =O[atTop]
        fun z : ℝ ↦ z⁻¹
  | 0, _, _, ha, _, hle => kummerM_asymptotic_isBigO_of_le ha (by simp at hle; linarith)
  | n + 1, a, b, ha, hb, hle => by
    have h1 := kummerM_asymptotic_isBigO_aux n ha (b := b + 1) (by linarith)
      (by push_cast at hle; linarith)
    have h2 := kummerM_asymptotic_isBigO_aux n (a := a + 1) (b := b + 2) (by linarith)
      (by linarith) (by push_cast at hle; linarith)
    refine isBigO_inv_of_step b h1 h2 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hb1 : b + 1 ≠ 0 := by linarith
    have hpow : z ^ (a - b) = z * z ^ (a - b - 1) := by
      nth_rw 2 [← rpow_one z]; rw [← rpow_add hz]; congr 1; ring
    rw [kummerM_eq_add_mul_kummerM a hb z, Gamma_add_one ha.ne', Gamma_add_one hb.ne',
      show b + 2 = (b + 1) + 1 by ring, Gamma_add_one hb1, Gamma_add_one hb.ne',
      show a - (b + 1) = a - b - 1 by ring, show a + 1 - ((b + 1) + 1) = a - b - 1 by ring, hpow]
    field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hb).ne', hb.ne', hb1, ha.ne',
      (exp_pos z).ne', (rpow_pos_of_pos hz (a - b - 1)).ne', hz.ne']
    ring

/-- **Large-argument asymptotic expansion of `Real.kummerM` for all `0 < a, b`**:
`kummerM a b z / ((Γ(b) / Γ(a)) * z ^ (a - b) * exp z) - 1 = O(z⁻¹)` as `z → +∞`. -/
theorem kummerM_asymptotic_isBigO {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun z : ℝ ↦ kummerM a b z / ((Gamma b / Gamma a) * z ^ (a - b) * exp z) - 1) =O[atTop]
      fun z : ℝ ↦ z⁻¹ :=
  kummerM_asymptotic_isBigO_aux (Nat.ceil (a - b)) ha hb (Nat.le_ceil (a - b))

/-- Leading-order large-argument ratio limit for `Real.kummerM` when `0 < a` and `0 < b`. -/
theorem tendsto_kummerM_div_asymptotic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun z : ℝ ↦ kummerM a b z / ((Gamma b / Gamma a) * z ^ (a - b) * exp z))
      atTop (𝓝 1) :=
  tendsto_one_of_sub_one_isBigO_inv (kummerM_asymptotic_isBigO ha hb)

/-- Positive-axis asymptotic equivalence `kummerM a b z ~ (Γ(b) / Γ(a)) * z ^ (a - b) * exp z`. -/
theorem kummerM_isEquivalent_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun z : ℝ ↦ kummerM a b z) ~[atTop]
      fun z : ℝ ↦ (Gamma b / Gamma a) * z ^ (a - b) * exp z := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr (tendsto_kummerM_div_asymptotic ha hb)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have := Gamma_pos_of_pos ha; have := Gamma_pos_of_pos hb; positivity

end Real

/-! ### Part 2: Generalized Hypergeometric Function `₂F₂(a₁, a₂; b₁, b₂; z)` -/

namespace Complex

/-- Generalized hypergeometric function
`₂F₂(a₁, a₂; b₁, b₂; z) = ∑' k, (a₁)_k (a₂)_k / ((b₁)_k (b₂)_k k!) * z ^ k`. -/
def hypergeometric2F2 (a₁ a₂ b₁ b₂ z : ℂ) : ℂ :=
  ∑' k : ℕ, (ascPochhammer ℂ k).eval a₁ * (ascPochhammer ℂ k).eval a₂ /
    ((ascPochhammer ℂ k).eval b₁ * (ascPochhammer ℂ k).eval b₂ * (k ! : ℂ)) * z ^ k

/-- Defining power-series formula for `Complex.hypergeometric2F2`. -/
theorem hypergeometric2F2_def (a₁ a₂ b₁ b₂ z : ℂ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z =
      ∑' k : ℕ, (ascPochhammer ℂ k).eval a₁ * (ascPochhammer ℂ k).eval a₂ /
        ((ascPochhammer ℂ k).eval b₁ * (ascPochhammer ℂ k).eval b₂ * (k ! : ℂ)) * z ^ k := by
  unfold hypergeometric2F2; rfl

/-- Origin evaluation `Complex.hypergeometric2F2 a₁ a₂ b₁ b₂ 0 = 1`. -/
@[simp, grind =]
theorem hypergeometric2F2_zero (a₁ a₂ b₁ b₂ : ℂ) : hypergeometric2F2 a₁ a₂ b₁ b₂ 0 = 1 := by
  rw [hypergeometric2F2_def, tsum_eq_single 0]; · simp
  intro k hk; simp [zero_pow hk]

private lemma hasSum_Gamma_mul_regularizedHGFun_pair (a₁ a₂ : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval a₁ * (ascPochhammer ℂ k).eval a₂ /
      ((ascPochhammer ℂ k).eval b₁ * (ascPochhammer ℂ k).eval b₂ * (k ! : ℂ)) * z ^ k)
      (Gamma b₁ * Gamma b₂ * regularizedHGFun {a₁, a₂} {b₁, b₂} z) := by
  refine ((hasSum_regularizedHGFun (a := {a₁, a₂}) (b := {b₁, b₂})
    (by simp [Multiset.insert_eq_cons]) z).mul_left (Gamma b₁ * Gamma b₂)).congr_fun fun k ↦ ?_
  have hb₁' : ∀ m : ℕ, b₁ ≠ -m := fun m hm ↦ hb₁ m (by linear_combination hm)
  have hb₂' : ∀ m : ℕ, b₂ ≠ -m := fun m hm ↦ hb₂ m (by linear_combination hm)
  have hΓ₁ : Gamma b₁ ≠ 0 := Gamma_ne_zero hb₁'
  have hΓ₂ : Gamma b₂ ≠ 0 := Gamma_ne_zero hb₂'
  have hb₁k := (div_eq_iff hΓ₁).mp (Gamma_add_nat_div_Gamma_eq (n := k) b₁ hb₁')
  have hb₂k := (div_eq_iff hΓ₂).mp (Gamma_add_nat_div_Gamma_eq (n := k) b₂ hb₂')
  rw [← mul_assoc]; congr 1
  simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, hb₁k, hb₂k]
  field_simp [hΓ₁, hΓ₂]

/-- Convergent power series for `Complex.hypergeometric2F2` when `b₁ + n ≠ 0` and `b₂ + n ≠ 0`. -/
theorem hasSum_hypergeometric2F2 (a₁ a₂ : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval a₁ * (ascPochhammer ℂ k).eval a₂ /
      ((ascPochhammer ℂ k).eval b₁ * (ascPochhammer ℂ k).eval b₂ * (k ! : ℂ)) * z ^ k)
      (hypergeometric2F2 a₁ a₂ b₁ b₂ z) := by
  rw [hypergeometric2F2_def]
  exact (hasSum_Gamma_mul_regularizedHGFun_pair a₁ a₂ hb₁ hb₂ z).summable.hasSum

/-- Gamma bridge `Complex.hypergeometric2F2 a₁ a₂ b₁ b₂ z = Γ(b₁) Γ(b₂) regularizedHGFun ...`. -/
theorem hypergeometric2F2_eq_Gamma_mul_regularizedHGFun (a₁ a₂ : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z =
      Gamma b₁ * Gamma b₂ * regularizedHGFun {a₁, a₂} {b₁, b₂} z :=
  (hasSum_hypergeometric2F2 a₁ a₂ hb₁ hb₂ z).unique
    (hasSum_Gamma_mul_regularizedHGFun_pair a₁ a₂ hb₁ hb₂ z)

end Complex

namespace Real

/-- Real generalized hypergeometric function `Re(Complex.hypergeometric2F2 a₁ a₂ b₁ b₂ z)`. -/
def hypergeometric2F2 (a₁ a₂ b₁ b₂ z : ℝ) : ℝ :=
  (Complex.hypergeometric2F2 (a₁ : ℂ) (a₂ : ℂ) (b₁ : ℂ) (b₂ : ℂ) (z : ℂ)).re

/-- Defining formula for `Real.hypergeometric2F2`. -/
theorem hypergeometric2F2_def (a₁ a₂ b₁ b₂ z : ℝ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z =
      (Complex.hypergeometric2F2 (a₁ : ℂ) (a₂ : ℂ) (b₁ : ℂ) (b₂ : ℂ) (z : ℂ)).re := by
  unfold hypergeometric2F2; rfl

private lemma ofReal_term_hypergeometric2F2 (a₁ a₂ b₁ b₂ z : ℝ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (a₁ : ℂ) * (ascPochhammer ℂ k).eval (a₂ : ℂ) /
      ((ascPochhammer ℂ k).eval (b₁ : ℂ) * (ascPochhammer ℂ k).eval (b₂ : ℂ) * (k ! : ℂ)) *
      (z : ℂ) ^ k = ((((ascPochhammer ℝ k).eval a₁ * (ascPochhammer ℝ k).eval a₂ /
        ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂ * (k ! : ℝ)) *
        z ^ k : ℝ)) : ℂ) :=
  by simp [ofReal_ascPochhammer_eval]

private lemma hypergeometric2F2_eq_raw_tsum (a₁ a₂ b₁ b₂ z : ℝ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z =
      ∑' k : ℕ, (ascPochhammer ℝ k).eval a₁ * (ascPochhammer ℝ k).eval a₂ /
        ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂ * (k ! : ℝ)) * z ^ k := by
  rw [hypergeometric2F2_def, Complex.hypergeometric2F2_def,
    funext (ofReal_term_hypergeometric2F2 a₁ a₂ b₁ b₂ z), ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Real-parameter, real-argument coercion identity for `Complex.hypergeometric2F2`. -/
theorem complex_hypergeometric2F2_ofReal (a₁ a₂ b₁ b₂ z : ℝ) :
    Complex.hypergeometric2F2 (a₁ : ℂ) (a₂ : ℂ) (b₁ : ℂ) (b₂ : ℂ) (z : ℂ) =
      (hypergeometric2F2 a₁ a₂ b₁ b₂ z : ℂ) := by
  rw [Complex.hypergeometric2F2_def, funext (ofReal_term_hypergeometric2F2 a₁ a₂ b₁ b₂ z),
    ← Complex.ofReal_tsum, hypergeometric2F2_eq_raw_tsum]

/-- Origin evaluation `Real.hypergeometric2F2 a₁ a₂ b₁ b₂ 0 = 1`. -/
@[simp, grind =]
theorem hypergeometric2F2_zero (a₁ a₂ b₁ b₂ : ℝ) : hypergeometric2F2 a₁ a₂ b₁ b₂ 0 = 1 := by
  simp [hypergeometric2F2_def]

/-- Convergent real power series for `Real.hypergeometric2F2` when `b₁ + n ≠ 0` and `b₂ + n ≠ 0`. -/
theorem hasSum_hypergeometric2F2 (a₁ a₂ : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℝ) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a₁ * (ascPochhammer ℝ k).eval a₂ /
      ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂ * (k ! : ℝ)) * z ^ k)
      (hypergeometric2F2 a₁ a₂ b₁ b₂ z) := by
  rw [hypergeometric2F2_def]
  refine (Complex.hasSum_re (Complex.hasSum_hypergeometric2F2 (a₁ : ℂ) (a₂ : ℂ)
    (ofReal_add_natCast_ne_zero hb₁) (ofReal_add_natCast_ne_zero hb₂) (z : ℂ))).congr_fun fun k ↦ ?_
  rw [ofReal_term_hypergeometric2F2, Complex.ofReal_re]

/-- Convergent real power series for `Real.hypergeometric2F2` when `0 < b₁` and `0 < b₂`. -/
theorem hasSum_hypergeometric2F2_of_pos (a₁ a₂ : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (z : ℝ) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a₁ * (ascPochhammer ℝ k).eval a₂ /
      ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂ * (k ! : ℝ)) * z ^ k)
      (hypergeometric2F2 a₁ a₂ b₁ b₂ z) :=
  hasSum_hypergeometric2F2 a₁ a₂ (add_natCast_ne_zero_of_pos hb₁)
    (add_natCast_ne_zero_of_pos hb₂) z

/-- Explicit `tsum` formula for `Real.hypergeometric2F2` when `0 < b₁` and `0 < b₂`. -/
theorem hypergeometric2F2_eq_tsum_of_pos (a₁ a₂ : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (z : ℝ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z =
      ∑' k : ℕ, (ascPochhammer ℝ k).eval a₁ * (ascPochhammer ℝ k).eval a₂ /
        ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂ * (k ! : ℝ)) * z ^ k :=
  (hasSum_hypergeometric2F2_of_pos a₁ a₂ hb₁ hb₂ z).tsum_eq.symm

/-- Symmetry of `Real.hypergeometric2F2` in its upper parameters `(a₁, a₂)`. -/
theorem hypergeometric2F2_comm_top (a₁ a₂ b₁ b₂ z : ℝ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z = hypergeometric2F2 a₂ a₁ b₁ b₂ z := by
  simp only [hypergeometric2F2_eq_raw_tsum]
  exact tsum_congr fun k ↦ by rw [mul_comm ((ascPochhammer ℝ k).eval a₁)]

/-- Symmetry of `Real.hypergeometric2F2` in its lower parameters `(b₁, b₂)`. -/
theorem hypergeometric2F2_comm_bot (a₁ a₂ b₁ b₂ z : ℝ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z = hypergeometric2F2 a₁ a₂ b₂ b₁ z := by
  simp only [hypergeometric2F2_eq_raw_tsum]
  exact tsum_congr fun k ↦ by rw [mul_comm ((ascPochhammer ℝ k).eval b₁)]

/-- Parameter cancellation `₂F₂(a, b; b, d; z) = ₁F₁(a; d; z)` when `b + n ≠ 0` for all `n : ℕ`. -/
theorem hypergeometric2F2_cancel_right (a b : ℝ) {d : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℝ) :
    hypergeometric2F2 a b b d z = kummerM a d z := by
  rw [hypergeometric2F2_eq_raw_tsum, kummerM_def, Complex.kummerM_def, show
    (fun k : ℕ ↦ (ascPochhammer ℂ k).eval (a : ℂ) /
      ((ascPochhammer ℂ k).eval (d : ℂ) * (k ! : ℂ)) * (z : ℂ) ^ k) =
    fun k : ℕ ↦ ((((ascPochhammer ℝ k).eval a /
      ((ascPochhammer ℝ k).eval d * (k ! : ℝ)) * z ^ k : ℝ)) : ℂ) by
    ext k; simp [ofReal_ascPochhammer_eval], ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine tsum_congr fun k ↦ ?_
  rw [mul_comm ((ascPochhammer ℝ k).eval a) ((ascPochhammer ℝ k).eval b), mul_assoc,
    mul_div_mul_left _ _ (ascPochhammer_eval_ne_zero fun j _ ↦ hb j)]

/-- Parameter cancellation `₂F₂(b, a; b, d; z) = ₁F₁(a; d; z)` when `b + n ≠ 0` for all `n : ℕ`. -/
theorem hypergeometric2F2_cancel_left (a b : ℝ) {d : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℝ) :
    hypergeometric2F2 b a b d z = kummerM a d z := by
  rw [hypergeometric2F2_comm_top, hypergeometric2F2_cancel_right a b hb z]

private lemma hypergeometric2F2_term_nonneg {a₁ a₂ b₁ b₂ z : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hz : 0 ≤ z) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval a₁ * (ascPochhammer ℝ k).eval a₂ /
      ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂ * (k ! : ℝ)) * z ^ k := by
  have := ascPochhammer_eval_nonneg ha₁ k; have := ascPochhammer_eval_nonneg ha₂ k
  have := ascPochhammer_pos k b₁ hb₁; have := ascPochhammer_pos k b₂ hb₂; positivity

/-- Lower bound `1 ≤ Real.hypergeometric2F2 a₁ a₂ b₁ b₂ z` for `0 ≤ a₁, a₂, z` and `0 < b₁, b₂`. -/
theorem one_le_hypergeometric2F2_of_nonneg {a₁ a₂ b₁ b₂ z : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hz : 0 ≤ z) :
    1 ≤ hypergeometric2F2 a₁ a₂ b₁ b₂ z := by
  simpa using le_of_hasSum_nonneg (hasSum_hypergeometric2F2_of_pos a₁ a₂ hb₁ hb₂ z) 0
    (hypergeometric2F2_term_nonneg ha₁ ha₂ hb₁ hb₂ hz)

/-- Strict positivity `0 < Real.hypergeometric2F2 a₁ a₂ b₁ b₂ z` on `[0, ∞)`. -/
theorem hypergeometric2F2_pos_of_nonneg {a₁ a₂ b₁ b₂ z : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hz : 0 ≤ z) :
    0 < hypergeometric2F2 a₁ a₂ b₁ b₂ z :=
  lt_of_lt_of_le zero_lt_one (one_le_hypergeometric2F2_of_nonneg ha₁ ha₂ hb₁ hb₂ hz)

/-- Monotonicity of `Real.hypergeometric2F2` in `a₂` on `[0, ∞)`. -/
theorem hypergeometric2F2_le_of_le_second {a₁ a₂ a₂' b₁ b₂ z : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hle : a₂ ≤ a₂') (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hz : 0 ≤ z) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z ≤ hypergeometric2F2 a₁ a₂' b₁ b₂ z := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_hypergeometric2F2_of_pos a₁ a₂ hb₁ hb₂ z)
    (hasSum_hypergeometric2F2_of_pos a₁ a₂' hb₁ hb₂ z)
  have := ascPochhammer_eval_nonneg ha₁ k; have := ascPochhammer_eval_mono ha₂ hle k
  have := (ascPochhammer_pos k b₁ hb₁).le; have := (ascPochhammer_pos k b₂ hb₂).le; gcongr

/-- Strict monotonicity of `Real.hypergeometric2F2` in `a₂` on `(0, ∞)`. -/
theorem hypergeometric2F2_lt_of_lt_second {a₁ a₂ a₂' b₁ b₂ z : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hlt : a₂ < a₂') (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hz : 0 < z) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z < hypergeometric2F2 a₁ a₂' b₁ b₂ z := by
  have hs := (hasSum_hypergeometric2F2_of_pos a₁ a₂' hb₁ hb₂ z).sub
    (hasSum_hypergeometric2F2_of_pos a₁ a₂ hb₁ hb₂ z)
  have h1 := le_of_hasSum_nonneg hs 1 fun k ↦ sub_nonneg.mpr <| by
    have := ascPochhammer_eval_nonneg ha₁.le k; have := ascPochhammer_eval_mono ha₂.le hlt.le k
    have := (ascPochhammer_pos k b₁ hb₁).le; have := (ascPochhammer_pos k b₂ hb₂).le
    have := hz.le; gcongr
  have hpos : 0 < a₁ * (a₂' - a₂) / (b₁ * b₂) * z := by
    have : 0 < a₂' - a₂ := sub_pos.mpr hlt; positivity
  simp only [ascPochhammer_one, eval_X, Nat.factorial_one, Nat.cast_one, mul_one, pow_one] at h1
  linarith [show a₁ * a₂' / (b₁ * b₂) * z - a₁ * a₂ / (b₁ * b₂) * z =
    a₁ * (a₂' - a₂) / (b₁ * b₂) * z by ring]

private lemma Gamma_add_nat_eq_ascPochhammer_mul {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Gamma (x + k) = (ascPochhammer ℝ k).eval x * Gamma x :=
  (div_eq_iff (Gamma_pos_of_pos hx).ne').mp
    (Gamma_add_nat_div_Gamma_eq x fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- **Euler's Beta integral representation of `Real.hypergeometric2F2`** (`0 < a₂ < b₂`, `0 < b₁`):
`₂F₂(a₁, a₂; b₁, b₂; z) = (Γ(b₂) / (Γ(a₂) * Γ(b₂ - a₂))) *`
`∫ t in 0..1, t ^ (a₂ - 1) * (1 - t) ^ (b₂ - a₂ - 1) * kummerM a₁ b₁ (t * z)`. -/
theorem hypergeometric2F2_eq_beta_integral_kummerM (a₁ : ℝ) {a₂ b₁ b₂ : ℝ}
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₁ : 0 < b₁) (z : ℝ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z = (Gamma b₂ / (Gamma a₂ * Gamma (b₂ - a₂))) *
      ∫ t in (0 : ℝ)..1, t ^ (a₂ - 1) * (1 - t) ^ (b₂ - a₂ - 1) * kummerM a₁ b₁ (t * z) := by
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  have hq : 0 < b₂ - a₂ := sub_pos.mpr hab₂
  have hb₁_ne := add_natCast_ne_zero_of_pos hb₁
  let c : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval a₁ / ((ascPochhammer ℝ k).eval b₁ * (k ! : ℝ)) * z ^ k
  have hc_sum : Summable (fun k : ℕ ↦ ‖c k‖) := by
    refine ((Complex.summable_norm_regularizedHGFun (a := {(a₁ : ℂ)}) (b := {(b₁ : ℂ)})
      (by simp) (z : ℂ)).mul_left ‖Complex.Gamma (b₁ : ℂ)‖).congr fun k ↦ ?_
    have hb₁C : ∀ m : ℕ, (b₁ : ℂ) ≠ -m := fun m hm ↦
      ofReal_add_natCast_ne_zero hb₁_ne m (by linear_combination hm)
    have hΓ₁ : Complex.Gamma (b₁ : ℂ) ≠ 0 := Complex.Gamma_ne_zero hb₁C
    have hb₁k := (div_eq_iff hΓ₁).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := k) (b₁ : ℂ) hb₁C)
    have hcoeff : Complex.Gamma (b₁ : ℂ) *
        Complex.regularizedHGFunCoeff {(a₁ : ℂ)} {(b₁ : ℂ)} k * (z : ℂ) ^ k = ((c k : ℝ) : ℂ) := by
      simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
        hb₁k, c]; push_cast [ofReal_ascPochhammer_eval]; field_simp [hΓ₁]
    rw [← norm_mul, ← mul_assoc, hcoeff, Complex.norm_real]
  have hbeta := hasSum_beta_power_series ha₂ hq hc_sum
    (f := fun t ↦ t ^ (a₂ - 1) * (1 - t) ^ (b₂ - a₂ - 1) * kummerM a₁ b₁ (t * z))
    fun t _ ↦ ((hasSum_real_kummerM a₁ hb₁_ne (t * z)).mul_left
      (t ^ (a₂ - 1) * (1 - t) ^ (b₂ - a₂ - 1))).congr_fun fun k ↦ by
        dsimp only [c]; rw [smul_eq_mul, mul_pow]; ring
  refine (hasSum_hypergeometric2F2_of_pos a₁ a₂ hb₁ hb₂ z).unique
    ((hbeta.mul_left (Gamma b₂ / (Gamma a₂ * Gamma (b₂ - a₂)))).congr_fun fun k ↦ ?_)
  dsimp only [c]
  rw [smul_eq_mul, ProbabilityTheory.beta, show a₂ + (k : ℝ) + (b₂ - a₂) = b₂ + k by ring,
    Gamma_add_nat_eq_ascPochhammer_mul ha₂ k, Gamma_add_nat_eq_ascPochhammer_mul hb₂ k]
  field_simp [(Gamma_pos_of_pos ha₂).ne', (Gamma_pos_of_pos hb₂).ne', (Gamma_pos_of_pos hq).ne',
    (ascPochhammer_pos k b₁ hb₁).ne', (ascPochhammer_pos k b₂ hb₂).ne',
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k ! : ℝ) ≠ 0)]

/-- **Contiguous step identity for `Real.hypergeometric2F2`** (`0 < b₁`, `0 < b₂`). -/
theorem hypergeometric2F2_eq_add_mul_hypergeometric2F2 (a₁ a₂ : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (z : ℝ) :
    hypergeometric2F2 a₁ a₂ b₁ b₂ z = hypergeometric2F2 a₁ a₂ b₁ (b₂ + 1) z +
      (a₁ * a₂) / (b₁ * b₂ * (b₂ + 1)) * z *
        hypergeometric2F2 (a₁ + 1) (a₂ + 1) (b₁ + 1) (b₂ + 2) z := by
  have hs0 := hasSum_hypergeometric2F2_of_pos a₁ a₂ hb₁ hb₂ z
  have hs1 := hasSum_hypergeometric2F2_of_pos a₁ a₂ hb₁ (by linarith : 0 < b₂ + 1) z
  have hs2 := hasSum_shift_one ((hasSum_hypergeometric2F2_of_pos (a₁ + 1) (a₂ + 1)
    (by linarith : 0 < b₁ + 1) (by linarith : 0 < b₂ + 2) z).mul_left
    ((a₁ * a₂) / (b₁ * b₂ * (b₂ + 1)) * z))
  refine hs0.unique ((hs1.add hs2).congr_fun fun n ↦ ?_)
  rcases n with _ | k
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsplit := div_ascPochhammer_succ_decomp
      ((ascPochhammer ℝ (k + 1)).eval a₁ * (ascPochhammer ℝ (k + 1)).eval a₂ /
        (ascPochhammer ℝ (k + 1)).eval b₁) hb₂ k
    rw [div_div, ← mul_assoc] at hsplit; rw [hsplit, add_mul]; congr 1
    · simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [eval_ascPochhammer_succ_left k a₁, eval_ascPochhammer_succ_left k a₂,
        eval_ascPochhammer_succ_left k b₁, pow_succ']
      simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### Part 3: Luke's Large-Argument Asymptotics for `Real.hypergeometric2F2` -/

private lemma abs_one_sub_rpow_sub_one_le (α : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    |(1 - s) ^ α - 1| ≤ (|α| * max 1 ((2 : ℝ) ^ (1 - α))) * s := by
  let L : ℝ := |α| * max 1 ((2 : ℝ) ^ (1 - α))
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun u ↦ (1 - u) ^ α) (-α * (1 - t) ^ (α - 1)) t := fun t ht ↦ by
    simpa [mul_comm] using
      (((hasDerivAt_id' t).const_sub 1).rpow_const (p := α) (Or.inl (by linarith [ht.2, hs1])))
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) s, ‖-α * (1 - t) ^ (α - 1)‖ ≤ L := fun t ht ↦ by
    rw [norm_eq_abs, abs_mul, abs_neg, abs_of_pos (rpow_pos_of_pos (by linarith [ht.2, hs1]) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [neg_sub] using
      rpow_le_max_on_Icc_half_one (by linarith [ht.2, hs1]) (by linarith [ht.1]) (α - 1)
  simpa [L, norm_eq_abs, abs_of_nonneg hs0] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ (1 - u) ^ α)
      (f' := fun t ↦ -α * (1 - t) ^ (α - 1)) (s := Icc 0 s) (C := L)
      (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg_bound (convex_Icc _ _)
      ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩

private lemma integrableOn_rpow_exp_neg_mul {q z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    IntegrableOn (fun s : ℝ ↦ s ^ (q - 1) * exp (-z * s)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq hz).congr_fun
    (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi

private lemma integral_Ioi_rpow_exp_neg_mul {q z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    ∫ s in Ioi (0 : ℝ), s ^ (q - 1) * exp (-z * s) = Gamma q * z ^ (-q) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul],
    integral_rpow_mul_exp_neg_mul_Ioi hq hz, one_div, inv_rpow hz.le, ← rpow_neg hz.le, mul_comm]

private lemma integral_Ioi_half_rpow_exp_neg_mul_le {q z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    ∫ s in Ioi (1 / 2 : ℝ), s ^ (q - 1) * exp (-z * s) ≤ 2 * Gamma (q + 1) * z ^ (-(q + 1)) := by
  have hsub : Ioi (1 / 2 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hdom : IntegrableOn (fun s : ℝ ↦ s ^ q * exp (-z * s)) (Ioi 0) := by
    simpa [add_sub_cancel_right] using integrableOn_rpow_exp_neg_mul (q := q + 1) (by linarith) hz
  have hpt : ∀ s ∈ Ioi (1 / 2 : ℝ),
      s ^ (q - 1) * exp (-z * s) ≤ 2 * (s ^ q * exp (-z * s)) := fun s hs ↦ by
    have hs12 : (1 / 2 : ℝ) < s := hs
    have hs0 : 0 < s := lt_trans (by norm_num) hs12
    have hpow : s ^ (q - 1) * s = s ^ q := by
      nth_rw 2 [← rpow_one s]; rw [← rpow_add hs0, sub_add_cancel]
    have h2s : 1 ≤ 2 * s := by linarith
    exact (le_mul_of_one_le_left (by positivity) h2s).trans_eq (by rw [← hpow]; ring)
  have hval := integral_Ioi_rpow_exp_neg_mul (q := q + 1) (by linarith) hz
  rw [add_sub_cancel_right] at hval
  refine (setIntegral_mono_on ((integrableOn_rpow_exp_neg_mul hq hz).mono_set hsub)
    ((hdom.mono_set hsub).const_mul 2) measurableSet_Ioi hpt).trans ?_
  rw [integral_const_mul, mul_assoc, ← hval]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom ?_ hsub.eventuallySubset) zero_le_two
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s); positivity

private lemma kummerM_nonneg_of_pos {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    0 ≤ kummerM a b u := by
  refine zero_le_one.trans ?_
  simpa using le_of_hasSum_nonneg (hasSum_real_kummerM a (add_natCast_ne_zero_of_pos hb) u) 0
    fun n ↦ by have := ascPochhammer_pos n a ha; have := ascPochhammer_pos n b hb; positivity

private lemma kummerM_mono_of_pos {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u)
    (huv : u ≤ v) : kummerM a b u ≤ kummerM a b v :=
  hasSum_le (fun n ↦ by
    have := (ascPochhammer_pos n a ha).le; have := (ascPochhammer_pos n b hb).le
    have := pow_le_pow_left₀ hu huv n; gcongr)
    (hasSum_real_kummerM a (add_natCast_ne_zero_of_pos hb) u)
    (hasSum_real_kummerM a (add_natCast_ne_zero_of_pos hb) v)

private lemma integrableOn_beta_kummerM_sub (a₁ : ℝ) {a₂ b₁ q : ℝ}
    (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hq : 0 < q) (z : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (a₂ - 1) * s ^ (q - 1) * kummerM a₁ b₁ ((1 - s) * z))
      (Ioc 0 1) := by
  have hw : IntegrableOn (fun s : ℝ ↦ s ^ (q - 1) * (1 - s) ^ (a₂ - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hq ha₂)
  have hkc : ContinuousOn (fun s : ℝ ↦ kummerM a₁ b₁ ((1 - s) * z)) (Icc 0 1) :=
    ((continuous_kummerM a₁ (add_natCast_ne_zero_of_pos hb₁)).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  exact (hw.mul_continuousOn_of_subset hkc measurableSet_Ioc isCompact_Icc
    Ioc_subset_Icc_self).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioc

private lemma isBigO_integral_Ioc_half_one {a₁ a₂ b₁ q : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hq : 0 < q) :
    (fun z : ℝ ↦ ((Gamma b₁ / Gamma a₁) * Gamma q * z ^ (a₁ - b₁ - q) * exp z)⁻¹ *
      ∫ s in Ioc (1 / 2 : ℝ) 1,
        (1 - s) ^ (a₂ - 1) * s ^ (q - 1) * kummerM a₁ b₁ ((1 - s) * z))
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  let p : ℝ := a₁ - b₁
  let Γ₁ : ℝ := Gamma b₁ / Gamma a₁
  have hΓ₁ : 0 < Γ₁ := div_pos (Gamma_pos_of_pos hb₁) (Gamma_pos_of_pos ha₁)
  have hGq : 0 < Gamma q := Gamma_pos_of_pos hq
  let w : ℝ → ℝ := fun s ↦ (1 - s) ^ (a₂ - 1) * s ^ (q - 1)
  have hw_int : IntegrableOn w (Ioc (1 / 2) 1) :=
    ((integrableOn_beta_kummerM_sub a₁ ha₂ hb₁ hq 0).mono_set
      (Ioc_subset_Ioc_left (by norm_num))).congr_fun
      (fun s _ ↦ by simp [w, kummerM_zero_right]) measurableSet_Ioc
  let W : ℝ := ∫ s in Ioc (1 / 2 : ℝ) 1, w s
  let Q₂ : ℝ → ℝ := fun z ↦ kummerM a₁ b₁ (z / 2) / (Γ₁ * (z / 2) ^ p * exp (z / 2))
  have hQ₂ : Tendsto Q₂ atTop (𝓝 1) :=
    (tendsto_kummerM_div_asymptotic ha₁ hb₁).comp (Tendsto.atTop_div_const zero_lt_two tendsto_id)
  let U : ℝ → ℝ := fun z ↦
    (W / (Gamma q * (2 : ℝ) ^ p)) * Q₂ z * (z ^ (q + 1) * exp (-(1 / 2) * z))
  have hU0 : Tendsto U atTop (𝓝 0) := by
    simpa [U] using (tendsto_const_nhds.mul hQ₂).mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q + 1) (1 / 2) (by norm_num))
  let R : ℝ → ℝ := fun z ↦ z * ((Γ₁ * Gamma q * z ^ (p - q) * exp z)⁻¹ *
    ∫ s in Ioc (1 / 2 : ℝ) 1, w s * kummerM a₁ b₁ ((1 - s) * z))
  have hR0 : Tendsto R atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU0 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hnn : 0 ≤ ∫ s in Ioc (1 / 2 : ℝ) 1, w s * kummerM a₁ b₁ ((1 - s) * z) :=
        setIntegral_nonneg measurableSet_Ioc fun s hs ↦ mul_nonneg
          (mul_nonneg (rpow_nonneg (sub_nonneg.mpr hs.2) _)
            (rpow_nonneg (lt_trans (by norm_num) hs.1).le _))
          (kummerM_nonneg_of_pos ha₁ hb₁ (mul_nonneg (sub_nonneg.mpr hs.2) hz.le))
      dsimp [R]; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hf_int := (integrableOn_beta_kummerM_sub a₁ ha₂ hb₁ hq z).mono_set
        (Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have hint_le : ∫ s in Ioc (1 / 2 : ℝ) 1, w s * kummerM a₁ b₁ ((1 - s) * z) ≤
          W * kummerM a₁ b₁ (z / 2) := by
        rw [show W * kummerM a₁ b₁ (z / 2) =
          ∫ s in Ioc (1 / 2 : ℝ) 1, w s * kummerM a₁ b₁ (z / 2) from (integral_mul_const _ _).symm]
        refine setIntegral_mono_on hf_int (hw_int.mul_const _) measurableSet_Ioc fun s hs ↦
          mul_le_mul_of_nonneg_left (kummerM_mono_of_pos ha₁ hb₁
            (mul_nonneg (sub_nonneg.mpr hs.2) hz.le) (by nlinarith [hs.1]))
            (mul_nonneg (rpow_nonneg (sub_nonneg.mpr hs.2) _)
              (rpow_nonneg (lt_trans (by norm_num) hs.1).le _))
      have hk_eq : kummerM a₁ b₁ (z / 2) = Q₂ z * (Γ₁ * (z / 2) ^ p * exp (z / 2)) := by
        have hden : Γ₁ * (z / 2) ^ p * exp (z / 2) ≠ 0 := by
          have := rpow_pos_of_pos (half_pos hz) p; positivity
        dsimp [Q₂]; field_simp [hden]
      have halg : z * ((Γ₁ * Gamma q * z ^ (p - q) * exp z)⁻¹ * (W * kummerM a₁ b₁ (z / 2))) =
          U z := by
        have hzp : z * (z ^ (p - q))⁻¹ * (z / 2) ^ p = z ^ (q + 1) / (2 : ℝ) ^ p := by
          rw [div_rpow hz.le zero_le_two, ← rpow_neg hz.le, mul_div_assoc']
          congr 1; nth_rw 1 [← rpow_one z]
          rw [← rpow_add hz, ← rpow_add hz]; congr 1; ring
        have hexp : (exp z)⁻¹ * exp (z / 2) = exp (-(1 / 2) * z) := by
          rw [← exp_neg, ← exp_add]; congr 1; ring
        rw [hk_eq]; dsimp [U]
        have hrearr : z * ((Γ₁ * Gamma q * z ^ (p - q) * exp z)⁻¹ *
            (W * (Q₂ z * (Γ₁ * (z / 2) ^ p * exp (z / 2))))) =
            (W / Gamma q) * (Γ₁ * Γ₁⁻¹) * Q₂ z * (z * (z ^ (p - q))⁻¹ * (z / 2) ^ p) *
              ((exp z)⁻¹ * exp (z / 2)) := by simp only [mul_inv]; ring
        rw [hrearr, mul_inv_cancel₀ hΓ₁.ne', hzp, hexp]; ring
      dsimp [R]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint_le (by positivity)) hz.le).trans_eq halg
  have hRO : (fun z : ℝ ↦ z⁻¹ * R z) =O[atTop] fun z : ℝ ↦ z⁻¹ := by
    simpa only [mul_one] using (isBigO_refl (fun z : ℝ ↦ z⁻¹) atTop).mul (hR0.isBigO_one ℝ)
  refine hRO.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  dsimp [R, w, p, Γ₁]; rw [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]

private lemma isBigO_integral_Ioc_zero_half_sub_one {a₁ a₂ b₁ q : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hq : 0 < q) :
    (fun z : ℝ ↦ ((Gamma b₁ / Gamma a₁) * Gamma q * z ^ (a₁ - b₁ - q) * exp z)⁻¹ *
      (∫ s in Ioc (0 : ℝ) (1 / 2),
        (1 - s) ^ (a₂ - 1) * s ^ (q - 1) * kummerM a₁ b₁ ((1 - s) * z)) - 1)
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  let p : ℝ := a₁ - b₁
  let Γ₁ : ℝ := Gamma b₁ / Gamma a₁
  have hΓ₁_pos : 0 < Γ₁ := div_pos (Gamma_pos_of_pos hb₁) (Gamma_pos_of_pos ha₁)
  have hGq_pos : 0 < Gamma q := Gamma_pos_of_pos hq
  obtain ⟨C_K, hCK_ev⟩ := isBigO_iff.mp (kummerM_asymptotic_isBigO ha₁ hb₁)
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hCK_ev
  let C_M : ℝ := max 0 C_K
  let α : ℝ := p + a₂ - 1
  let L₁ : ℝ := max 1 ((2 : ℝ) ^ (-α))
  let L₂ : ℝ := |α| * max 1 ((2 : ℝ) ^ (1 - α))
  let C₂ : ℝ := (Gamma q)⁻¹ * (2 * C_M * L₁ * Gamma q + L₂ * Gamma (q + 1) + 2 * Gamma (q + 1))
  refine IsBigO.of_bound C₂ ?_
  filter_upwards [eventually_ge_atTop (2 * max 1 U₀)] with z hzR
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hzR
  have hCM0 : 0 ≤ C_M := le_max_left 0 C_K
  have hL₁0 : 0 ≤ L₁ := zero_le_one.trans (le_max_left _ _)
  let g : ℝ → ℝ := fun s ↦ (Γ₁ * z ^ p * exp z)⁻¹ *
    ((1 - s) ^ (a₂ - 1) * s ^ (q - 1) * kummerM a₁ b₁ ((1 - s) * z))
  have hg_int : IntegrableOn g (Ioc 0 (1 / 2)) :=
    ((integrableOn_beta_kummerM_sub a₁ ha₂ hb₁ hq z).mono_set
      (Ioc_subset_Ioc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))).const_mul _
  have hI0_int := integrableOn_rpow_exp_neg_mul hq hz
  have hI1_int : IntegrableOn (fun s : ℝ ↦ s ^ q * exp (-z * s)) (Ioi 0) := by
    simpa [add_sub_cancel_right] using
      integrableOn_rpow_exp_neg_mul (q := q + 1) (by linarith) hz
  let B : ℝ → ℝ := fun s ↦
    (2 * C_M * L₁ * z⁻¹) * (s ^ (q - 1) * exp (-z * s)) + L₂ * (s ^ q * exp (-z * s))
  have hB_int : IntegrableOn B (Ioi 0) := (hI0_int.const_mul _).add (hI1_int.const_mul _)
  have hpt : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ‖g s - s ^ (q - 1) * exp (-z * s)‖ ≤ B s := fun s hs ↦ by
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    let u : ℝ := (1 - s) * z
    have hu_pos : 0 < u := mul_pos h1s_pos hz
    let Q_u : ℝ := kummerM a₁ b₁ u / (Γ₁ * u ^ p * exp u)
    have hQu : |Q_u - 1| ≤ 2 * C_M * z⁻¹ := by
      have h1 := (hU₀ u ((le_max_right 1 U₀).trans (by nlinarith [hs.2]))).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 C_K) (norm_nonneg _))
      rw [norm_eq_abs, norm_of_nonneg (inv_nonneg.mpr hu_pos.le)] at h1
      have hu_inv : u⁻¹ ≤ 2 * z⁻¹ :=
        ((inv_le_inv₀ hu_pos (half_pos hz)).mpr (by dsimp [u]; nlinarith [hs.2])).trans_eq (by ring)
      exact h1.trans ((mul_le_mul_of_nonneg_left hu_inv hCM0).trans_eq (by ring))
    have hg_eq : g s - s ^ (q - 1) * exp (-z * s) =
        ((Q_u - 1) * (1 - s) ^ α + ((1 - s) ^ α - 1)) * (s ^ (q - 1) * exp (-z * s)) := by
      have hku : kummerM a₁ b₁ u = Q_u * (Γ₁ * ((1 - s) ^ p * z ^ p) * (exp z * exp (-z * s))) := by
        have hden : Γ₁ * u ^ p * exp u ≠ 0 := by positivity
        have h1 : kummerM a₁ b₁ u = Q_u * (Γ₁ * u ^ p * exp u) := by dsimp [Q_u]; field_simp [hden]
        rw [h1]; dsimp [u]; rw [mul_rpow h1s_pos.le hz.le, show (1 - s) * z = z + -z * s by ring,
          exp_add]
      have h1s_a : (1 - s) ^ (a₂ - 1) * (1 - s) ^ p = (1 - s) ^ α := by
        rw [← rpow_add h1s_pos]; congr 1; dsimp [α]; ring
      dsimp [g]; rw [hku]
      have hcancel : (Γ₁ * z ^ p * exp z)⁻¹ * ((1 - s) ^ (a₂ - 1) * s ^ (q - 1) *
          (Q_u * (Γ₁ * ((1 - s) ^ p * z ^ p) * (exp z * exp (-z * s))))) =
          Q_u * ((1 - s) ^ (a₂ - 1) * (1 - s) ^ p) * (s ^ (q - 1) * exp (-z * s)) := by
        field_simp [hΓ₁_pos.ne', (rpow_pos_of_pos hz p).ne', (exp_pos z).ne']
      rw [hcancel, h1s_a]; ring
    have h1s_L1 : (1 - s) ^ α ≤ L₁ :=
      rpow_le_max_on_Icc_half_one (by linarith [hs.2]) (by linarith [hs.1]) α
    have hsq : s * s ^ (q - 1) = s ^ q := by
      nth_rw 1 [← rpow_one s]; rw [← rpow_add hs.1, add_sub_cancel]
    rw [norm_eq_abs, hg_eq, abs_mul,
      abs_of_pos (a := s ^ (q - 1) * exp (-z * s)) (by have := hs.1; positivity)]
    have hsum_le : |(Q_u - 1) * (1 - s) ^ α + ((1 - s) ^ α - 1)| ≤ 2 * C_M * L₁ * z⁻¹ + L₂ * s :=
      (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_pos (rpow_pos_of_pos h1s_pos _)]
            exact (mul_le_mul hQu h1s_L1 (rpow_nonneg h1s_pos.le _) (by positivity)).trans_eq
              (by ring))
        (abs_one_sub_rpow_sub_one_le α hs.1.le hs.2))
    exact (mul_le_mul_of_nonneg_right hsum_le (by have := hs.1; positivity)).trans_eq
      (by dsimp [B]; rw [← hsq]; ring)
  have hzq1 : z ^ (-(q + 1)) = z ^ (-q) * z⁻¹ := by
    rw [← rpow_neg_one z, ← rpow_add hz]; congr 1; ring
  have hrem : |∫ s in Ioc (0 : ℝ) (1 / 2), (g s - s ^ (q - 1) * exp (-z * s))| ≤
      (2 * C_M * L₁ * Gamma q + L₂ * Gamma (q + 1)) * z ^ (-q) * z⁻¹ := by
    have hI1 := integral_Ioi_rpow_exp_neg_mul (q := q + 1) (by linarith) hz
    rw [add_sub_cancel_right] at hI1
    calc |∫ s in Ioc (0 : ℝ) (1 / 2), _|
        ≤ ∫ s in Ioc (0 : ℝ) (1 / 2), B s :=
          (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on (hg_int.sub (hI0_int.mono_set Ioc_subset_Ioi_self)).norm
              (hB_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hpt)
      _ ≤ ∫ s in Ioi (0 : ℝ), B s := by
          refine setIntegral_mono_set hB_int ?_ Ioc_subset_Ioi_self.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          have : 0 ≤ L₂ := mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))
          dsimp [B]; positivity
      _ = (2 * C_M * L₁ * Gamma q + L₂ * Gamma (q + 1)) * z ^ (-q) * z⁻¹ := by
          dsimp [B]; rw [integral_add (hI0_int.const_mul _) (hI1_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_Ioi_rpow_exp_neg_mul hq hz, hI1, hzq1]
          ring
  have hsplit : ∫ s in Ioc (0 : ℝ) (1 / 2), s ^ (q - 1) * exp (-z * s) =
      Gamma q * z ^ (-q) - ∫ s in Ioi (1 / 2 : ℝ), s ^ (q - 1) * exp (-z * s) := by
    have hu := setIntegral_union (Ioc_disjoint_Ioi (a := (0 : ℝ)) (b := 1 / 2) (c := 1 / 2) le_rfl)
      measurableSet_Ioi (hI0_int.mono_set Ioc_subset_Ioi_self)
      (hI0_int.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integral_Ioi_rpow_exp_neg_mul hq hz] at hu
    linarith
  have hJ_nn : 0 ≤ ∫ s in Ioi (1 / 2 : ℝ), s ^ (q - 1) * exp (-z * s) :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
      have : 0 < s := lt_trans (by norm_num) hs; positivity
  have hJ_le : ∫ s in Ioi (1 / 2 : ℝ), s ^ (q - 1) * exp (-z * s) ≤
      2 * Gamma (q + 1) * z ^ (-q) * z⁻¹ :=
    (integral_Ioi_half_rpow_exp_neg_mul_le hq hz).trans_eq (by rw [hzq1]; ring)
  set I_half := ∫ s in Ioc (0 : ℝ) (1 / 2),
    (1 - s) ^ (a₂ - 1) * s ^ (q - 1) * kummerM a₁ b₁ ((1 - s) * z)
  have hquot : (Γ₁ * Gamma q * z ^ (p - q) * exp z)⁻¹ * I_half - 1 = (Gamma q * z ^ (-q))⁻¹ *
      ((∫ s in Ioc (0 : ℝ) (1 / 2), (g s - s ^ (q - 1) * exp (-z * s))) -
        ∫ s in Ioi (1 / 2 : ℝ), s ^ (q - 1) * exp (-z * s)) := by
    have hg_pull : ∫ s in Ioc (0 : ℝ) (1 / 2), g s = (Γ₁ * z ^ p * exp z)⁻¹ * I_half :=
      integral_const_mul _ _
    have hzp : z ^ (p - q) = z ^ p * z ^ (-q) := by rw [← rpow_add hz, ← sub_eq_add_neg]
    set J_rem := ∫ s in Ioi (1 / 2 : ℝ), s ^ (q - 1) * exp (-z * s)
    rw [integral_sub hg_int (hI0_int.mono_set Ioc_subset_Ioi_self), hg_pull, hsplit, hzp]
    field_simp [hΓ₁_pos.ne', hGq_pos.ne', (rpow_pos_of_pos hz p).ne',
      (rpow_pos_of_pos hz (-q)).ne', (exp_pos z).ne']
    ring
  rw [norm_eq_abs, norm_of_nonneg (inv_nonneg.mpr hz.le)]
  change |(Γ₁ * Gamma q * z ^ (p - q) * exp z)⁻¹ * I_half - 1| ≤ C₂ * z⁻¹
  rw [hquot, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have htri := abs_sub (∫ s in Ioc (0 : ℝ) (1 / 2), (g s - s ^ (q - 1) * exp (-z * s)))
    (∫ s in Ioi (1 / 2 : ℝ), s ^ (q - 1) * exp (-z * s))
  rw [abs_of_nonneg hJ_nn] at htri
  have hzq : (z ^ (-q))⁻¹ * z ^ (-q) = 1 := inv_mul_cancel₀ (rpow_pos_of_pos hz _).ne'
  refine (mul_le_mul_of_nonneg_left (a := (Gamma q * z ^ (-q))⁻¹)
    (c := (2 * C_M * L₁ * Gamma q + L₂ * Gamma (q + 1) + 2 * Gamma (q + 1)) * z ^ (-q) * z⁻¹)
    (by linarith) (by positivity)).trans_eq ?_
  dsimp [C₂]; rw [mul_inv]
  linear_combination (Gamma q)⁻¹ *
    (2 * C_M * L₁ * Gamma q + L₂ * Gamma (q + 1) + 2 * Gamma (q + 1)) * z⁻¹ * hzq

private lemma hypergeometric2F2_asymptotic_isBigO_of_lt {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₁ : 0 < b₁) :
    (fun z : ℝ ↦ hypergeometric2F2 a₁ a₂ b₁ b₂ z /
      ((Gamma b₁ * Gamma b₂ / (Gamma a₁ * Gamma a₂)) * z ^ (a₁ + a₂ - b₁ - b₂) * exp z) - 1)
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  let q : ℝ := b₂ - a₂
  have hq : 0 < q := sub_pos.mpr hab₂
  refine ((isBigO_integral_Ioc_zero_half_sub_one ha₁ ha₂ hb₁ hq).add
    (isBigO_integral_Ioc_half_one ha₁ ha₂ hb₁ hq)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  let F : ℝ → ℝ := fun s ↦ (1 - s) ^ (a₂ - 1) * s ^ (q - 1) * kummerM a₁ b₁ ((1 - s) * z)
  have hF_int := integrableOn_beta_kummerM_sub a₁ ha₂ hb₁ hq z
  let J := ∫ t in (0 : ℝ)..1, t ^ (a₂ - 1) * (1 - t) ^ (q - 1) * kummerM a₁ b₁ (t * z)
  set I₁ := ∫ s in Ioc (0 : ℝ) (1 / 2), F s
  set I₂ := ∫ s in Ioc (1 / 2 : ℝ) 1, F s
  have hbeta_sub : J = I₁ + I₂ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ (a₂ - 1) * (1 - t) ^ (q - 1) * kummerM a₁ b₁ (t * z)) 1 (a := 0) (b := 1)
    rw [sub_zero, sub_self] at hcomp
    have hcongr : ∫ s in (0 : ℝ)..1,
        (1 - s) ^ (a₂ - 1) * (1 - (1 - s)) ^ (q - 1) * kummerM a₁ b₁ ((1 - s) * z) =
        ∫ s in (0 : ℝ)..1, F s :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp [F]; rw [sub_sub_cancel]
    dsimp [J]; rw [← hcomp, hcongr, intervalIntegral.integral_of_le zero_le_one,
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hF_int.mono_set (Ioc_subset_Ioc_right (by norm_num)))
        (hF_int.mono_set (Ioc_subset_Ioc_left (by norm_num)))]
  change (((Gamma b₁ / Gamma a₁) * Gamma q * z ^ (a₁ - b₁ - q) * exp z)⁻¹ * I₁ - 1) +
      ((Gamma b₁ / Gamma a₁) * Gamma q * z ^ (a₁ - b₁ - q) * exp z)⁻¹ * I₂ =
    hypergeometric2F2 a₁ a₂ b₁ b₂ z /
      ((Gamma b₁ * Gamma b₂ / (Gamma a₁ * Gamma a₂)) * z ^ (a₁ + a₂ - b₁ - b₂) * exp z) - 1
  rw [hypergeometric2F2_eq_beta_integral_kummerM a₁ ha₂ hab₂ hb₁ z,
    show b₂ - a₂ = q from rfl, show a₁ + a₂ - b₁ - b₂ = a₁ - b₁ - q by dsimp [q]; ring]
  change _ = (Gamma b₂ / (Gamma a₂ * Gamma q)) * J /
    ((Gamma b₁ * Gamma b₂ / (Gamma a₁ * Gamma a₂)) * z ^ (a₁ - b₁ - q) * exp z) - 1
  rw [hbeta_sub]
  field_simp [(Gamma_pos_of_pos ha₁).ne', (Gamma_pos_of_pos ha₂).ne',
    (Gamma_pos_of_pos hb₁).ne', (Gamma_pos_of_pos (ha₂.trans hab₂)).ne',
    (Gamma_pos_of_pos hq).ne', (rpow_pos_of_pos hz (a₁ - b₁ - q)).ne', (exp_pos z).ne']
  ring

private lemma hypergeometric2F2_asymptotic_isBigO_aux :
    ∀ (n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}, 0 < a₁ → 0 < a₂ → 0 < b₁ → 0 < b₂ → a₂ - b₂ < (n : ℝ) →
      (fun z : ℝ ↦ hypergeometric2F2 a₁ a₂ b₁ b₂ z /
        ((Gamma b₁ * Gamma b₂ / (Gamma a₁ * Gamma a₂)) * z ^ (a₁ + a₂ - b₁ - b₂) * exp z) - 1)
        =O[atTop] fun z : ℝ ↦ z⁻¹
  | 0, _, _, _, _, ha₁, ha₂, hb₁, _, hlt =>
    hypergeometric2F2_asymptotic_isBigO_of_lt ha₁ ha₂ (by simp at hlt; linarith) hb₁
  | n + 1, a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, hlt => by
    have h1 := hypergeometric2F2_asymptotic_isBigO_aux n ha₁ ha₂ hb₁ (b₂ := b₂ + 1)
      (by linarith) (by push_cast at hlt; linarith)
    have h2 := hypergeometric2F2_asymptotic_isBigO_aux n (a₁ := a₁ + 1) (a₂ := a₂ + 1)
      (b₁ := b₁ + 1) (b₂ := b₂ + 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by push_cast at hlt; linarith)
    refine isBigO_inv_of_step b₂ h1 h2 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hb₂1 : b₂ + 1 ≠ 0 := by linarith
    have hpow : z ^ (a₁ + a₂ - b₁ - b₂) = z * z ^ (a₁ + a₂ - b₁ - b₂ - 1) := by
      nth_rw 2 [← rpow_one z]; rw [← rpow_add hz]; congr 1; ring
    rw [hypergeometric2F2_eq_add_mul_hypergeometric2F2 a₁ a₂ hb₁ hb₂ z,
      Gamma_add_one ha₁.ne', Gamma_add_one ha₂.ne', Gamma_add_one hb₁.ne', Gamma_add_one hb₂.ne',
      show b₂ + 2 = (b₂ + 1) + 1 by ring, Gamma_add_one hb₂1, Gamma_add_one hb₂.ne',
      show a₁ + a₂ - b₁ - (b₂ + 1) = a₁ + a₂ - b₁ - b₂ - 1 by ring,
      show (a₁ + 1) + (a₂ + 1) - (b₁ + 1) - ((b₂ + 1) + 1) = a₁ + a₂ - b₁ - b₂ - 1 by ring, hpow]
    field_simp [(Gamma_pos_of_pos ha₁).ne', (Gamma_pos_of_pos ha₂).ne',
      (Gamma_pos_of_pos hb₁).ne', (Gamma_pos_of_pos hb₂).ne', ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne',
      hb₂1, (exp_pos z).ne', hz.ne', (rpow_pos_of_pos hz (a₁ + a₂ - b₁ - b₂ - 1)).ne']
    ring

/-- **Luke's large-argument asymptotic expansion for `Real.hypergeometric2F2`**: for all
`0 < a₁, a₂, b₁, b₂`,
`₂F₂(a₁, a₂; b₁, b₂; z) / ((Γ(b₁) Γ(b₂) / (Γ(a₁) Γ(a₂))) * z ^ (a₁ + a₂ - b₁ - b₂) * exp z) - 1`
`= O(z⁻¹)` as `z → +∞`. -/
theorem hypergeometric2F2_asymptotic_isBigO {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (fun z : ℝ ↦ hypergeometric2F2 a₁ a₂ b₁ b₂ z /
      ((Gamma b₁ * Gamma b₂ / (Gamma a₁ * Gamma a₂)) * z ^ (a₁ + a₂ - b₁ - b₂) * exp z) - 1)
      =O[atTop] fun z : ℝ ↦ z⁻¹ :=
  hypergeometric2F2_asymptotic_isBigO_aux (Nat.ceil (a₂ - b₂) + 1) ha₁ ha₂ hb₁ hb₂
    (by push_cast; linarith [Nat.le_ceil (a₂ - b₂)])

/-- Leading-order large-argument ratio limit for `Real.hypergeometric2F2` (`0 < a₁, a₂, b₁, b₂`). -/
theorem tendsto_hypergeometric2F2_div_asymptotic {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    Tendsto (fun z : ℝ ↦ hypergeometric2F2 a₁ a₂ b₁ b₂ z /
      ((Gamma b₁ * Gamma b₂ / (Gamma a₁ * Gamma a₂)) * z ^ (a₁ + a₂ - b₁ - b₂) * exp z))
      atTop (𝓝 1) :=
  tendsto_one_of_sub_one_isBigO_inv (hypergeometric2F2_asymptotic_isBigO ha₁ ha₂ hb₁ hb₂)

/-- Positive-axis asymptotic equivalence for `Real.hypergeometric2F2` (`0 < a₁, a₂, b₁, b₂`). -/
theorem hypergeometric2F2_isEquivalent_atTop {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (fun z : ℝ ↦ hypergeometric2F2 a₁ a₂ b₁ b₂ z) ~[atTop]
      fun z : ℝ ↦
        (Gamma b₁ * Gamma b₂ / (Gamma a₁ * Gamma a₂)) * z ^ (a₁ + a₂ - b₁ - b₂) * exp z := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr
    (tendsto_hypergeometric2F2_div_asymptotic ha₁ ha₂ hb₁ hb₂)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have := Gamma_pos_of_pos ha₁; have := Gamma_pos_of_pos ha₂
  have := Gamma_pos_of_pos hb₁; have := Gamma_pos_of_pos hb₂; positivity

end Real

end
