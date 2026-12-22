module

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial

/-!
# Parabolic Cylinder Functions: Basic Theory, Recurrences, and Connection Formulas

This module develops the global complex-analytic foundations of Weber's parabolic cylinder function
`Complex.parabolicCylinderU` ($U_{\mathrm{p}}(a, z)$), defined unconditionally for all `a, z : ℂ`
via Kummer's confluent hypergeometric functions `Complex.kummerM`:
$$U_{\mathrm{p}}(a, z) = \sqrt{\pi}\,\mathrm{e}^{-z^2/4}\left(
  \frac{2^{-(a/2 + 1/4)}}{\Gamma(\frac{3}{4} + \frac{a}{2})}\,
    {}_1F_1\!\left(\frac{a}{2} + \frac{1}{4}; \frac{1}{2}; \frac{z^2}{2}\right)
  - \frac{2^{-(a/2 - 1/4)}\,z}{\Gamma(\frac{1}{4} + \frac{a}{2})}\,
    {}_1F_1\!\left(\frac{a}{2} + \frac{3}{4}; \frac{3}{2}; \frac{z^2}{2}\right)
\right).$$

1. **Definition, origin values, and closed forms**: `Complex.parabolicCylinderU`, origin
   evaluations at `z = 0`, closed forms at `a = -1/2` (Gaussian), `a = -3/2`
   (Hermite degree `1`), and `a = 1/2` on `ℝ` (`TauCeti.Real.erfc`), plus zero/non-zero
   witnesses.
2. **Entireness, differential recurrences, and Weber's ODE**: entire analyticity on `ℂ`,
   first-order raising/lowering differential recurrences, the contiguous three-term recurrence, and
   Weber's ODE $w'' - (z^2/4 + a)w = 0$ for $U_{\mathrm{p}}(a, z)$, $U_{\mathrm{p}}(a, -z)$, and
   $U_{\mathrm{p}}(-a, \mp \mathrm{i} z)$.
3. **Wronskians, simple zeros, and Riccati bridge**: exact Wronskians against
   $U_{\mathrm{p}}(a, -z)$ and $U_{\mathrm{p}}(-a, \mp \mathrm{i} z)$, non-simultaneous vanishing of
   $U_{\mathrm{p}}$ and $U_{\mathrm{p}}'$, order-`1` vanishing at zeros, nonvanishing of
   $U_{\mathrm{p}}(a + 1, z)$ at zeros of $U_{\mathrm{p}}(a, z)$, and logarithmic-derivative
   reduction to `ODE.IsRiccatiSolOn`.
4. **Connection formulas**: unconditional DLMF 12.2.19 connection identities expressing
   $U_{\mathrm{p}}(a, z)$ in terms of $U_{\mathrm{p}}(a, -z)$ and
   $U_{\mathrm{p}}(-a, \mp \mathrm{i} z)$.

## Main declarations

* `Complex.parabolicCylinderU`, `Complex.parabolicCylinderU_def`,
  `Complex.parabolicCylinderU_zero`, `Complex.hasDerivAt_parabolicCylinderU_zero`,
  `Complex.deriv_parabolicCylinderU_zero`.
* `Complex.parabolicCylinderU_neg_half`, `Complex.parabolicCylinderU_neg_three_halves`,
  `Complex.parabolicCylinderU_half_ofReal`, `Complex.parabolicCylinderU_neg_three_halves_zero`,
  `Complex.parabolicCylinderU_neg_half_ne_zero`, `Complex.parabolicCylinderU_half_zero`.
* `Complex.analyticOnNhd_parabolicCylinderU`, `Complex.analyticAt_parabolicCylinderU`,
  `Complex.differentiable_parabolicCylinderU`, `Complex.continuous_parabolicCylinderU`.
* `Complex.hasDerivAt_parabolicCylinderU_add`, `Complex.deriv_parabolicCylinderU_add`,
  `Complex.parabolicCylinderU_sub_one_eq`, `Complex.hasDerivAt_parabolicCylinderU_sub`,
  `Complex.deriv_parabolicCylinderU_sub`, `Complex.parabolicCylinderU_ode`,
  `Complex.parabolicCylinderU_neg_mul_I_ode`, `Complex.parabolicCylinderU_pos_mul_I_ode`,
  `Complex.parabolicCylinderU_neg_arg_ode`.
* `Complex.wronskian_parabolicCylinderU_neg`, `Complex.wronskian_parabolicCylinderU_neg_mul_I`,
  `Complex.wronskian_parabolicCylinderU_pos_mul_I`,
  `Complex.parabolicCylinderU_ne_zero_or_deriv_ne_zero`,
  `Complex.parabolicCylinderU_add_one_ne_zero_of_eq_zero`,
  `Complex.analyticOrderAt_parabolicCylinderU_eq_one_of_eq_zero`,
  `Complex.isRiccatiSolOn_parabolicCylinderU_ratio`.
* `Complex.parabolicCylinderU_eq_neg_add_neg_mul_I`,
  `Complex.parabolicCylinderU_eq_neg_add_pos_mul_I`.

## References

* Christopher J. Lustri, Ines Aniceto, Daniel J. VandenHeuvel, Scott W. McCue, *Locating complex
  singularities of Burgers' equation using exponential asymptotics and transseries*,
  arXiv:2307.10508 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Real Topology

namespace Complex

section Helpers

private lemma half_add_nat_ne_zero (c : ℝ) (hc : 0 < c) : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := by
  intro n h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma one_half_add_nat_ne_zero : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := by
  simpa using half_add_nat_ne_zero (1 / 2) (by norm_num)

private lemma three_halves_add_nat_ne_zero : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := by
  simpa using half_add_nat_ne_zero (3 / 2) (by norm_num)

private lemma five_halves_add_nat_ne_zero : ∀ n : ℕ, (5 / 2 : ℂ) + n ≠ 0 := by
  simpa using half_add_nat_ne_zero (5 / 2) (by norm_num)

private lemma sqrt_pi_eq_pi_cpow : (Real.sqrt π : ℂ) = (π : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← ofReal_cpow Real.pi_nonneg]

private lemma sqrt_two_eq_two_cpow : (Real.sqrt 2 : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sqrt_two_pi_eq :
    Complex.sqrt (2 * (π : ℂ)) = ((Real.sqrt 2 * Real.sqrt π : ℝ) : ℂ) := by
  rw [Complex.sqrt, show (2 : ℂ) * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
    show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), ofReal_mul]

private lemma inv_Gamma_two_mul_eq (s : ℂ) :
    (Gamma (2 * s))⁻¹ =
      (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt π : ℂ) * (Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹ := by
  have hdup := Gamma_mul_Gamma_add_half s
  by_cases hc : Gamma (2 * s) = 0
  · have hab : Gamma s * Gamma (s + 1 / 2) = 0 := by rw [hdup, hc, zero_mul, zero_mul]
    by_cases h1 : Gamma s = 0
    · simp [hc, h1]
    · have h2 : Gamma (s + 1 / 2) = 0 := (mul_eq_zero.mp hab).resolve_left h1
      simp [hc, show s + (2⁻¹ : ℂ) = s + 1 / 2 by norm_num, h2]
  · have h2 : (2 : ℂ) ^ (1 - 2 * s) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hpi : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hab : Gamma s * Gamma (s + 1 / 2) ≠ 0 := by
      rw [hdup]
      exact mul_ne_zero (mul_ne_zero hc h2) hpi
    have ha : Gamma s ≠ 0 := left_ne_zero_of_mul hab
    have hb : Gamma (s + 1 / 2) ≠ 0 := right_ne_zero_of_mul hab
    have hprod : Gamma (2 * s) * ((2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt π : ℂ) *
        (Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹) = 1 := by
      calc Gamma (2 * s) * ((2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt π : ℂ) *
            (Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹)
          = (Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt π : ℂ)) *
              ((Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹) := by ring
        _ = (Gamma s * Gamma (s + 1 / 2)) * ((Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹) := by rw [hdup]
        _ = (Gamma s * (Gamma s)⁻¹) * (Gamma (s + 1 / 2) * (Gamma (s + 1 / 2))⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_one]
    exact (eq_inv_of_mul_eq_one_right hprod).symm

private lemma pi_div_Gamma_mul_Gamma_one_sub (s : ℂ) :
    (π : ℂ) / (Gamma s * Gamma (1 - s)) = sin (π * s) := by
  rw [Gamma_mul_Gamma_one_sub s]
  by_cases hsin : sin (π * s) = 0
  · simp [hsin]
  · field_simp [hsin]

private lemma eval_ascPochhammer_succ_left_complex (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_three_halves_eq (n : ℕ) :
    (ascPochhammer ℂ n).eval (3 / 2 : ℂ) =
      (2 * (n : ℂ) + 1) * (ascPochhammer ℂ n).eval (1 / 2 : ℂ) := by
  have hL := eval_ascPochhammer_succ_left_complex n (1 / 2 : ℂ)
  have hR := ascPochhammer_succ_eval n (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at hL
  linear_combination 2 * (hR - hL)

private lemma ascPochhammer_eval_ne_zero_complex {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  exact hc k (by linear_combination hk)

private lemma kummerM_three_halves_add_deriv_term (α u : ℂ) :
    kummerM α (3 / 2) u + 2 * u * (α / (3 / 2) * kummerM (α + 1) (5 / 2) u) =
      kummerM α (1 / 2) u := by
  have hsum1 := hasSum_kummerM α three_halves_add_nat_ne_zero u
  have hsum2 := (hasSum_kummerM (α + 1) five_halves_add_nat_ne_zero u).mul_left
    (2 * u * (α / (3 / 2)))
  have hshift : HasSum (fun n : ℕ ↦
      if n = 0 then 0 else
        (2 * (α / (3 / 2)) * ((ascPochhammer ℂ (n - 1)).eval (α + 1) /
          ((ascPochhammer ℂ (n - 1)).eval (5 / 2) * ((n - 1)! : ℂ)))) * u ^ n)
      (2 * u * (α / (3 / 2)) * kummerM (α + 1) (5 / 2) u) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact hsum2.congr_fun fun m ↦ by rw [pow_succ]; ring
  rw [show 2 * u * (α / (3 / 2) * kummerM (α + 1) (5 / 2) u) =
      2 * u * (α / (3 / 2)) * kummerM (α + 1) (5 / 2) u by ring]
  refine ((hsum1.add hshift).congr_fun fun n ↦ ?_).unique
    (hasSum_kummerM α one_half_add_nat_ne_zero u)
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpoch1 : (ascPochhammer ℂ (m + 1)).eval (1 / 2 : ℂ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_complex one_half_add_nat_ne_zero (m + 1)
    have hpoch5 : (ascPochhammer ℂ m).eval (5 / 2 : ℂ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_complex five_halves_add_nat_ne_zero m
    have ha_succ : α * (ascPochhammer ℂ m).eval (α + 1) = (ascPochhammer ℂ (m + 1)).eval α :=
      (eval_ascPochhammer_succ_left_complex m α).symm
    have h35 : (3 / 2 : ℂ) * (ascPochhammer ℂ m).eval (5 / 2 : ℂ) =
        (ascPochhammer ℂ (m + 1)).eval (3 / 2 : ℂ) := by
      simpa [show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num] using
        (eval_ascPochhammer_succ_left_complex m (3 / 2 : ℂ)).symm
    have h13 : (ascPochhammer ℂ (m + 1)).eval (3 / 2 : ℂ) =
        (2 * (m : ℂ) + 3) * (ascPochhammer ℂ (m + 1)).eval (1 / 2 : ℂ) := by
      have h := ascPochhammer_three_halves_eq (m + 1)
      push_cast at h; linear_combination h
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h2m3 : 2 * (m : ℂ) + 3 ≠ 0 := by
      have := three_halves_add_nat_ne_zero m
      intro h; apply this; linear_combination h / 2
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hterm2 : 2 * (α / (3 / 2)) * ((ascPochhammer ℂ m).eval (α + 1) /
          ((ascPochhammer ℂ m).eval (5 / 2) * (m ! : ℂ))) * u ^ (m + 1) =
        2 * ((m + 1 : ℕ) : ℂ) * (ascPochhammer ℂ (m + 1)).eval α /
          ((ascPochhammer ℂ (m + 1)).eval (3 / 2) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ))) *
          u ^ (m + 1) := by
      rw [← ha_succ, ← h35]
      field_simp [hpoch5, hm_ne, hm1_ne]
    rw [hterm2, h13]
    field_simp [hpoch1, h2m3, hm_ne, hm1_ne]
    push_cast
    ring

private lemma hasDerivAt_id_mul_kummerM_three_halves (α z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w * kummerM α (3 / 2) (w ^ 2 / 2))
      (kummerM α (1 / 2) (z ^ 2 / 2)) z := by
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
    convert ((hasDerivAt_pow 2 z).div_const 2) using 1
    ring
  have hk := (hasDerivAt_kummerM α three_halves_add_nat_ne_zero (z ^ 2 / 2)).comp z hsq
  refine ((hasDerivAt_id z).fun_mul hk).congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num]
  have hid := kummerM_three_halves_add_deriv_term α (z ^ 2 / 2)
  linear_combination hid

private lemma kummerM_add_one_sub_two_mul_kummerM (α u : ℂ) :
    kummerM (α + 1) (1 / 2) u - 2 * u * kummerM (α + 1) (3 / 2) u = kummerM α (1 / 2) u := by
  have hsum1 := hasSum_kummerM (α + 1) one_half_add_nat_ne_zero u
  have hsum2 := (hasSum_kummerM (α + 1) three_halves_add_nat_ne_zero u).mul_left (2 * u)
  have hshift : HasSum (fun n : ℕ ↦
      if n = 0 then 0 else
        (2 * ((ascPochhammer ℂ (n - 1)).eval (α + 1) /
          ((ascPochhammer ℂ (n - 1)).eval (3 / 2) * ((n - 1)! : ℂ)))) * u ^ n)
      (2 * u * kummerM (α + 1) (3 / 2) u) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact hsum2.congr_fun fun m ↦ by rw [pow_succ]; ring
  refine ((hsum1.sub hshift).congr_fun fun n ↦ ?_).unique
    (hasSum_kummerM α one_half_add_nat_ne_zero u)
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h13 : (ascPochhammer ℂ (m + 1)).eval (1 / 2 : ℂ) =
        (1 / 2 : ℂ) * (ascPochhammer ℂ m).eval (3 / 2 : ℂ) := by
      have h := eval_ascPochhammer_succ_left_complex m (1 / 2 : ℂ)
      rwa [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h
    have hα_l : (ascPochhammer ℂ (m + 1)).eval (α + 1) =
        (ascPochhammer ℂ m).eval (α + 1) * (α + 1 + m) :=
      ascPochhammer_succ_eval m (α + 1)
    have hα_r : (ascPochhammer ℂ (m + 1)).eval α =
        α * (ascPochhammer ℂ m).eval (α + 1) :=
      eval_ascPochhammer_succ_left_complex m α
    have hpoch3 : (ascPochhammer ℂ m).eval (3 / 2 : ℂ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_complex three_halves_add_nat_ne_zero m
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.factorial_succ, Nat.cast_mul, h13, hα_l, hα_r]
    push_cast
    field_simp [hpoch3, hm_ne, hm1_ne]
    ring

private lemma two_mul_kummerM_add_one_sub_kummerM_half (α u : ℂ) :
    2 * α * kummerM (α + 1) (3 / 2) u - kummerM α (1 / 2) u =
      2 * (α - 1 / 2) * kummerM α (3 / 2) u := by
  have hsum1 := (hasSum_kummerM (α + 1) three_halves_add_nat_ne_zero u).mul_left (2 * α)
  have hsum2 := hasSum_kummerM α one_half_add_nat_ne_zero u
  have hsum3 := (hasSum_kummerM α three_halves_add_nat_ne_zero u).mul_left (2 * (α - 1 / 2))
  refine ((hsum1.sub hsum2).congr_fun fun n ↦ ?_).unique hsum3
  have h13 := ascPochhammer_three_halves_eq n
  have hα_l : α * (ascPochhammer ℂ n).eval (α + 1) =
      (ascPochhammer ℂ n).eval α * (α + n) := by
    rw [← eval_ascPochhammer_succ_left_complex n α, ascPochhammer_succ_eval n α]
  have hpoch1 : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) ≠ 0 :=
    ascPochhammer_eval_ne_zero_complex one_half_add_nat_ne_zero n
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [h13]
  have hmul : 2 * α * ((ascPochhammer ℂ n).eval (α + 1) /
        ((2 * (n : ℂ) + 1) * (ascPochhammer ℂ n).eval (1 / 2) * (n ! : ℂ)) * u ^ n) =
      2 * ((ascPochhammer ℂ n).eval α * (α + n)) /
        ((2 * (n : ℂ) + 1) * (ascPochhammer ℂ n).eval (1 / 2) * (n ! : ℂ)) * u ^ n := by
    rw [← hα_l]; ring
  rw [hmul]
  have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by
    have := one_half_add_nat_ne_zero n
    intro h; apply this; linear_combination h / 2
  field_simp [hpoch1, h2n1, hn_ne]
  ring

end Helpers

/-! ### Section 1: Definition, Origin Values, and Elementary Closed Forms -/

section DefinitionAndClosedForms

/-- Weber's parabolic cylinder function `U_p(a, z)`, defined unconditionally on `ℂ × ℂ` via
Kummer's confluent hypergeometric functions `Complex.kummerM`:
`U_p(a, z) = √π * exp (-z^2 / 4) * (2^(-(a/2 + 1/4)) / Γ(3/4 + a/2) * ₁F₁(a/2 + 1/4; 1/2; z^2/2)`
`- 2^(-(a/2 - 1/4)) * z / Γ(1/4 + a/2) * ₁F₁(a/2 + 3/4; 3/2; z^2/2))`. -/
@[expose] def parabolicCylinderU (a z : ℂ) : ℂ :=
  (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) *
    ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2) *
        kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2) -
      (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * z / Gamma (1 / 4 + a / 2) *
        kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2))

/-- Definitional formula for `Complex.parabolicCylinderU`. -/
theorem parabolicCylinderU_def (a z : ℂ) :
    parabolicCylinderU a z =
      (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) *
        ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2) *
            kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2) -
          (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * z / Gamma (1 / 4 + a / 2) *
            kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)) := rfl

/-- Value of `Complex.parabolicCylinderU` at the origin `z = 0`. -/
@[simp, grind =]
theorem parabolicCylinderU_zero (a : ℂ) :
    parabolicCylinderU a 0 =
      (Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2) := by
  rw [parabolicCylinderU_def]
  simp [zero_div, mul_div_assoc]

/-- First complex derivative of `Complex.parabolicCylinderU a` at `z = 0` in `HasDerivAt` form. -/
theorem hasDerivAt_parabolicCylinderU_zero (a : ℂ) :
    HasDerivAt (parabolicCylinderU a)
      (-(Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma (1 / 4 + a / 2)) 0 := by
  let f₁ : ℂ → ℂ := fun w ↦
    (2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2) *
      kummerM (a / 2 + 1 / 4) (1 / 2) (w ^ 2 / 2)
  let f₂ : ℂ → ℂ := fun w ↦
    (2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma (1 / 4 + a / 2) *
      (w * kummerM (a / 2 + 3 / 4) (3 / 2) (w ^ 2 / 2))
  have hexp : HasDerivAt (fun w : ℂ ↦ exp (-w ^ 2 / 4)) 0 0 := by
    have hq : HasDerivAt (fun w : ℂ ↦ -w ^ 2 / 4) 0 0 := by
      convert (((hasDerivAt_pow 2 (0 : ℂ)).neg).div_const 4) using 1
      simp
    simpa using hq.cexp
  have h1 : HasDerivAt f₁ 0 0 := by
    have hq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) 0 0 := by
      convert ((hasDerivAt_pow 2 (0 : ℂ)).div_const 2) using 1
      simp
    have hk := (hasDerivAt_kummerM (a / 2 + 1 / 4) one_half_add_nat_ne_zero ((0 : ℂ) ^ 2 / 2)).comp
      (0 : ℂ) hq
    simpa [f₁] using hk.const_mul ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2))
  have h2 : HasDerivAt f₂ ((2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma (1 / 4 + a / 2)) 0 := by
    have hk := hasDerivAt_id_mul_kummerM_three_halves (a / 2 + 3 / 4) 0
    simpa [f₂] using hk.const_mul ((2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma (1 / 4 + a / 2))
  have hprod := (hexp.fun_mul (h1.fun_sub h2)).const_mul (Real.sqrt π : ℂ)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · rw [parabolicCylinderU_def]
    dsimp only [f₁, f₂]
    ring
  · dsimp only [f₁, f₂]
    simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, exp_zero, zero_mul]
    ring

/-- First complex derivative of `Complex.parabolicCylinderU a` at `z = 0`. -/
@[simp, grind =]
theorem deriv_parabolicCylinderU_zero (a : ℂ) :
    deriv (parabolicCylinderU a) 0 =
      -(Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma (1 / 4 + a / 2) :=
  (hasDerivAt_parabolicCylinderU_zero a).deriv

/-- Gaussian closed form at `a = -1 / 2`: `U_p(-1 / 2, z) = exp (-z ^ 2 / 4)`. -/
@[simp]
theorem parabolicCylinderU_neg_half (z : ℂ) :
    parabolicCylinderU (-1 / 2) z = exp (-z ^ 2 / 4) := by
  rw [parabolicCylinderU_def]
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show 3 / 4 + (-1 / 2 : ℂ) / 2 = 1 / 2 by norm_num,
    show 1 / 4 + (-1 / 2 : ℂ) / 2 = 0 by norm_num,
    show (-1 / 2 : ℂ) / 2 + 1 / 4 = 0 by norm_num,
    Gamma_zero, div_zero, zero_mul, sub_zero, neg_zero, cpow_zero, kummerM_zero_left,
    Gamma_one_half_eq, ← sqrt_pi_eq_pi_cpow]
  field_simp [hpi]

/-- Degree-one Hermite–Gaussian closed form at `a = -3 / 2`:
`U_p(-3 / 2, z) = z * exp (-z ^ 2 / 4)`. -/
@[simp]
theorem parabolicCylinderU_neg_three_halves (z : ℂ) :
    parabolicCylinderU (-3 / 2) z = z * exp (-z ^ 2 / 4) := by
  rw [parabolicCylinderU_def]
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGneg : Gamma (-1 / 2 : ℂ) = -2 * (Real.sqrt π : ℂ) := by
    have h := Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Gamma_one_half_eq, ← sqrt_pi_eq_pi_cpow] at h
    linear_combination 2 * h
  rw [show 3 / 4 + (-3 / 2 : ℂ) / 2 = 0 by norm_num,
    show 1 / 4 + (-3 / 2 : ℂ) / 2 = -1 / 2 by norm_num,
    show (-3 / 2 : ℂ) / 2 + 3 / 4 = 0 by norm_num,
    show -((-3 / 2 : ℂ) / 2 - 1 / 4) = 1 by norm_num,
    Gamma_zero, div_zero, zero_mul, zero_sub, cpow_one, kummerM_zero_left, hGneg]
  field_simp [hpi]

/-- Complementary error function closed form at `a = 1 / 2` along the real axis:
`U_p(1 / 2, x) = exp (x ^ 2 / 4) * √(π / 2) * erfc (x / √2)`. -/
theorem parabolicCylinderU_half_ofReal (x : ℝ) :
    parabolicCylinderU (1 / 2) (x : ℂ) =
      exp ((x : ℂ) ^ 2 / 4) * (Real.sqrt (π / 2) : ℂ) *
        (TauCeti.Real.erfc (x / Real.sqrt 2) : ℂ) := by
  rw [parabolicCylinderU_def]
  have h2pow : (2 : ℂ) ^ (-((1 / 2 : ℂ) / 2 + 1 / 4)) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [show -((1 / 2 : ℂ) / 2 + 1 / 4) = -(1 / 2 : ℂ) by norm_num, cpow_neg,
      ← sqrt_two_eq_two_cpow]
  have herf := erf_eq_mul_kummerM (x / Real.sqrt 2)
  have htrans := kummerM_kummer_transform (1 : ℂ) three_halves_add_nat_ne_zero ((x : ℂ) ^ 2 / 2)
  rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num] at htrans
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * 2 = 1 := by
    rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero 2 hsq2_ne)]
    exact hsq2
  have herf_kummer :
      (x : ℂ) / (Real.sqrt π : ℂ) * kummerM 1 (3 / 2) ((x : ℂ) ^ 2 / 2) =
        exp ((x : ℂ) ^ 2 / 2) * (Real.sqrt 2 : ℂ)⁻¹ *
          (TauCeti.Real.erf (x / Real.sqrt 2) : ℂ) := by
    rw [htrans]
    rw [show -((x / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = -((x : ℂ) ^ 2 / 2) by
      push_cast; field_simp [hsq2_ne]; rw [hsq2]] at herf
    rw [show ((x / Real.sqrt 2 : ℝ) : ℂ) = (x : ℂ) / (Real.sqrt 2 : ℂ) by push_cast; rfl] at herf
    linear_combination -(Real.sqrt 2 : ℂ)⁻¹ * exp ((x : ℂ) ^ 2 / 2) * herf -
      (x : ℂ) / (Real.sqrt π : ℂ) * exp ((x : ℂ) ^ 2 / 2) *
        kummerM (1 / 2) (3 / 2) (-((x : ℂ) ^ 2 / 2)) * hinv2
  rw [show -((1 / 2 : ℂ) / 2 + 1 / 4) = -(1 / 2 : ℂ) by norm_num] at h2pow ⊢
  rw [show 3 / 4 + (1 / 2 : ℂ) / 2 = 1 by norm_num,
    show 1 / 4 + (1 / 2 : ℂ) / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) / 2 + 1 / 4 = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) / 2 + 3 / 4 = 1 by norm_num,
    show -((1 / 2 : ℂ) / 2 - 1 / 4) = 0 by norm_num,
    Gamma_one, Gamma_one_half_eq, ← sqrt_pi_eq_pi_cpow, h2pow, cpow_zero, one_mul, div_one,
    kummerM_self one_half_add_nat_ne_zero]
  have hsub : (Real.sqrt 2 : ℂ)⁻¹ * exp ((x : ℂ) ^ 2 / 2) -
        (x : ℂ) / (Real.sqrt π : ℂ) * kummerM 1 (3 / 2) ((x : ℂ) ^ 2 / 2) =
      exp ((x : ℂ) ^ 2 / 2) * (Real.sqrt 2 : ℂ)⁻¹ *
        (TauCeti.Real.erfc (x / Real.sqrt 2) : ℂ) := by
    rw [TauCeti.Real.erfc_def, ofReal_sub, ofReal_one]
    linear_combination -herf_kummer
  have hsqrt_div : (Real.sqrt (π / 2) : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [Real.sqrt_div Real.pi_nonneg, ofReal_div, div_eq_mul_inv]
  have hexp_mul : exp (-(x : ℂ) ^ 2 / 4) * exp ((x : ℂ) ^ 2 / 2) = exp ((x : ℂ) ^ 2 / 4) := by
    rw [← exp_add]; congr 1; ring
  calc (Real.sqrt π : ℂ) * exp (-(x : ℂ) ^ 2 / 4) *
        ((Real.sqrt 2 : ℂ)⁻¹ * exp ((x : ℂ) ^ 2 / 2) -
          (x : ℂ) / (Real.sqrt π : ℂ) * kummerM 1 (3 / 2) ((x : ℂ) ^ 2 / 2))
      = (Real.sqrt π : ℂ) * exp (-(x : ℂ) ^ 2 / 4) *
          (exp ((x : ℂ) ^ 2 / 2) * (Real.sqrt 2 : ℂ)⁻¹ *
            (TauCeti.Real.erfc (x / Real.sqrt 2) : ℂ)) := by rw [hsub]
    _ = (exp (-(x : ℂ) ^ 2 / 4) * exp ((x : ℂ) ^ 2 / 2)) *
          ((Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
          (TauCeti.Real.erfc (x / Real.sqrt 2) : ℂ) := by ring
    _ = _ := by rw [hexp_mul, ← hsqrt_div]

/-- Zero witness for `Complex.parabolicCylinderU`: `U_p(-3 / 2, 0) = 0`. -/
theorem parabolicCylinderU_neg_three_halves_zero : parabolicCylinderU (-3 / 2) 0 = 0 := by
  rw [parabolicCylinderU_neg_three_halves, zero_mul]

/-- Everywhere non-zero witness for `Complex.parabolicCylinderU`: `U_p(-1 / 2, z) ≠ 0`. -/
theorem parabolicCylinderU_neg_half_ne_zero (z : ℂ) : parabolicCylinderU (-1 / 2) z ≠ 0 := by
  rw [parabolicCylinderU_neg_half]
  exact exp_ne_zero _

/-- Explicit origin value witness at `a = 1 / 2`: `U_p(1 / 2, 0) = √(π / 2)`. -/
theorem parabolicCylinderU_half_zero :
    parabolicCylinderU (1 / 2) 0 = (Real.sqrt (π / 2) : ℂ) := by
  simpa using parabolicCylinderU_half_ofReal 0

end DefinitionAndClosedForms

/-! ### Section 2: Entireness, Differential Recurrences, and Weber's ODE -/

section CalculusAndODE

/-- For every fixed `a : ℂ`, `z ↦ Complex.parabolicCylinderU a z` is entire on `ℂ`. -/
theorem analyticOnNhd_parabolicCylinderU (a : ℂ) :
    AnalyticOnNhd ℂ (parabolicCylinderU a) Set.univ := by
  have he : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4)) Set.univ :=
    fun z _ ↦ analyticAt_const.mul ((analyticAt_id.pow 2).neg.div analyticAt_const
      (by norm_num)).cexp
  have harg : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 2 / 2) Set.univ :=
    fun z _ ↦ (analyticAt_id.pow 2).div analyticAt_const two_ne_zero
  have hm1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2))
      Set.univ :=
    (analyticOnNhd_kummerM (a / 2 + 1 / 4) one_half_add_nat_ne_zero).comp harg
      fun _ _ ↦ Set.mem_univ _
  have hm2 : AnalyticOnNhd ℂ (fun z : ℂ ↦ kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2))
      Set.univ :=
    (analyticOnNhd_kummerM (a / 2 + 3 / 4) three_halves_add_nat_ne_zero).comp harg
      fun _ _ ↦ Set.mem_univ _
  have hterm1 : AnalyticOnNhd ℂ (fun z : ℂ ↦
      (2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2) *
        kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2)) Set.univ :=
    analyticOnNhd_const.mul hm1
  have hterm2 : AnalyticOnNhd ℂ (fun z : ℂ ↦
      (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * z / Gamma (1 / 4 + a / 2) *
        kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)) Set.univ := fun z _ ↦ by
    have hdiv : AnalyticAt ℂ
        (fun w : ℂ ↦ (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * w * (Gamma (1 / 4 + a / 2))⁻¹) z := by
      fun_prop
    have hdiv' : AnalyticAt ℂ
        (fun w : ℂ ↦ (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * w / Gamma (1 / 4 + a / 2)) z := by
      simpa only [div_eq_mul_inv] using hdiv
    exact hdiv'.mul (hm2 z trivial)
  have hfun : parabolicCylinderU a = fun z : ℂ ↦
      (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) *
        ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2) *
            kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2) -
          (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * z / Gamma (1 / 4 + a / 2) *
            kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)) :=
    funext (parabolicCylinderU_def a)
  rw [hfun]
  exact he.mul (hterm1.sub hterm2)

/-- For every `a, z : ℂ`, `Complex.parabolicCylinderU a` is analytic at `z`. -/
@[fun_prop]
theorem analyticAt_parabolicCylinderU (a z : ℂ) : AnalyticAt ℂ (parabolicCylinderU a) z :=
  analyticOnNhd_parabolicCylinderU a z (Set.mem_univ z)

/-- For every `a : ℂ`, `Complex.parabolicCylinderU a` is complex-differentiable on `ℂ`. -/
@[fun_prop]
theorem differentiable_parabolicCylinderU (a : ℂ) : Differentiable ℂ (parabolicCylinderU a) :=
  fun z ↦ (analyticAt_parabolicCylinderU a z).differentiableAt

/-- For every `a : ℂ`, `Complex.parabolicCylinderU a` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_parabolicCylinderU (a : ℂ) : Continuous (parabolicCylinderU a) :=
  (differentiable_parabolicCylinderU a).continuous

/-- **Raising differential recurrence** in `HasDerivAt` form:
`U_p'(a, z) = -(z / 2) * U_p(a, z) - (a + 1 / 2) * U_p(a + 1, z)`. -/
theorem hasDerivAt_parabolicCylinderU_add (a z : ℂ) :
    HasDerivAt (parabolicCylinderU a)
      (-(z / 2) * parabolicCylinderU a z - (a + 1 / 2) * parabolicCylinderU (a + 1) z) z := by
  let c₁ : ℂ := (2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (3 / 4 + a / 2)
  let c₂ : ℂ := (2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma (1 / 4 + a / 2)
  let F : ℂ → ℂ := fun w ↦
    c₁ * kummerM (a / 2 + 1 / 4) (1 / 2) (w ^ 2 / 2) -
      c₂ * (w * kummerM (a / 2 + 3 / 4) (3 / 2) (w ^ 2 / 2))
  have hexp : HasDerivAt (fun w : ℂ ↦ exp (-w ^ 2 / 4)) (-(z / 2) * exp (-z ^ 2 / 4)) z := by
    have hq : HasDerivAt (fun w : ℂ ↦ -w ^ 2 / 4) (-(z / 2)) z := by
      convert (((hasDerivAt_pow 2 z).neg).div_const 4) using 1
      ring
    simpa [mul_comm] using hq.cexp
  have h1 : HasDerivAt (fun w : ℂ ↦ c₁ * kummerM (a / 2 + 1 / 4) (1 / 2) (w ^ 2 / 2))
      (c₁ * ((a / 2 + 1 / 4) / (1 / 2) * kummerM (a / 2 + 1 / 4 + 1) (1 / 2 + 1) (z ^ 2 / 2) * z))
      z := by
    have hq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
      convert ((hasDerivAt_pow 2 z).div_const 2) using 1
      ring
    exact ((hasDerivAt_kummerM (a / 2 + 1 / 4) one_half_add_nat_ne_zero (z ^ 2 / 2)).comp z
      hq).const_mul c₁
  have h2 : HasDerivAt (fun w : ℂ ↦ c₂ * (w * kummerM (a / 2 + 3 / 4) (3 / 2) (w ^ 2 / 2)))
      (c₂ * kummerM (a / 2 + 3 / 4) (1 / 2) (z ^ 2 / 2)) z :=
    (hasDerivAt_id_mul_kummerM_three_halves (a / 2 + 3 / 4) z).const_mul c₂
  have hprod := (hexp.fun_mul (h1.fun_sub h2)).const_mul (Real.sqrt π : ℂ)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · rw [parabolicCylinderU_def]
    dsimp only [c₁, c₂]
    ring
  · rw [parabolicCylinderU_def a z, parabolicCylinderU_def (a + 1) z]
    have hpow_1 : (2 : ℂ) ^ (-((a + 1) / 2 + 1 / 4)) = (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * 2⁻¹ := by
      rw [← cpow_neg_one, ← cpow_add _ _ two_ne_zero]
      congr 1; ring
    have hpow_2 : (2 : ℂ) ^ (-((a + 1) / 2 - 1 / 4)) = (2 : ℂ) ^ (-(a / 2 + 1 / 4)) := by
      congr 1; ring
    have hgam_1 : (1 / 4 + a / 2) * (Gamma ((1 / 4 + a / 2) + 1))⁻¹ =
        (Gamma (1 / 4 + a / 2))⁻¹ :=
      (one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 / 4 + a / 2)).symm.trans (by simp)
    have hgam_2 : Gamma (1 / 4 + (a + 1) / 2) = Gamma (3 / 4 + a / 2) := by
      congr 1; ring
    have hgam_3 : Gamma (3 / 4 + (a + 1) / 2) = Gamma ((1 / 4 + a / 2) + 1) := by
      congr 1; ring
    have hm_1 : a / 2 + 1 / 4 + 1 = (a + 1) / 2 + 3 / 4 := by ring
    have hm_2 : (a + 1) / 2 + 1 / 4 = a / 2 + 3 / 4 := by ring
    have hb_2 : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
    dsimp only [c₁, c₂]
    rw [hm_1, hpow_1, hpow_2, hm_2, hb_2, hgam_2, hgam_3]
    have hkill : c₁ * ((a / 2 + 1 / 4) / (1 / 2) *
          kummerM ((a + 1) / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2) * z) =
        (a + 1 / 2) * ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) * z / Gamma (3 / 4 + a / 2) *
          kummerM ((a + 1) / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)) := by
      dsimp only [c₁]; ring
    have hkill2 : c₂ * kummerM (a / 2 + 3 / 4) (1 / 2) (z ^ 2 / 2) =
        (a + 1 / 2) * ((2 : ℂ) ^ (-(a / 2 - 1 / 4)) * 2⁻¹ / Gamma ((1 / 4 + a / 2) + 1) *
          kummerM (a / 2 + 3 / 4) (1 / 2) (z ^ 2 / 2)) := by
      dsimp only [c₂]
      calc (2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma (1 / 4 + a / 2) *
            kummerM (a / 2 + 3 / 4) (1 / 2) (z ^ 2 / 2)
          = (2 : ℂ) ^ (-(a / 2 - 1 / 4)) *
              ((1 / 4 + a / 2) * (Gamma ((1 / 4 + a / 2) + 1))⁻¹) *
              kummerM (a / 2 + 3 / 4) (1 / 2) (z ^ 2 / 2) := by rw [hgam_1, div_eq_mul_inv]
        _ = _ := by rw [div_eq_mul_inv]; ring
    linear_combination (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) * (hkill - hkill2)

/-- **Raising differential recurrence** in `deriv` form:
`deriv (parabolicCylinderU a) z = -(z / 2) * U_p(a, z) - (a + 1 / 2) * U_p(a + 1, z)`. -/
theorem deriv_parabolicCylinderU_add (a z : ℂ) :
    deriv (parabolicCylinderU a) z =
      -(z / 2) * parabolicCylinderU a z - (a + 1 / 2) * parabolicCylinderU (a + 1) z :=
  (hasDerivAt_parabolicCylinderU_add a z).deriv

/-- **Contiguous three-term recurrence** for `Complex.parabolicCylinderU`:
`U_p(a - 1, z) = z * U_p(a, z) + (a + 1 / 2) * U_p(a + 1, z)`. -/
theorem parabolicCylinderU_sub_one_eq (a z : ℂ) :
    parabolicCylinderU (a - 1) z =
      z * parabolicCylinderU a z + (a + 1 / 2) * parabolicCylinderU (a + 1) z := by
  rw [parabolicCylinderU_def (a - 1) z, parabolicCylinderU_def a z,
    parabolicCylinderU_def (a + 1) z]
  set α : ℂ := a / 2 - 1 / 4
  set β : ℂ := a / 2 + 1 / 4
  set u : ℂ := z ^ 2 / 2
  have hp2_1 : (2 : ℂ) ^ (-((a + 1) / 2 + 1 / 4)) = (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * 2⁻¹ := by
    rw [← cpow_neg_one, ← cpow_add _ _ two_ne_zero]; congr 1; ring
  have hp2_2 : (2 : ℂ) ^ (-((a - 1) / 2 - 1 / 4)) = (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * 2 := by
    have h : (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (2 : ℂ) ^ (1 : ℂ) =
        (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * 2 := by
      rw [cpow_one]
    rw [← h, ← cpow_add _ _ two_ne_zero]; congr 1; ring
  have hp2_sub1 : (2 : ℂ) ^ (-((a - 1) / 2 + 1 / 4)) = (2 : ℂ) ^ (-(a / 2 - 1 / 4)) := by
    congr 1; ring
  have hp2_add2 : (2 : ℂ) ^ (-((a + 1) / 2 - 1 / 4)) = (2 : ℂ) ^ (-(a / 2 + 1 / 4)) := by
    congr 1; ring
  have hgam_1 : (1 / 4 + a / 2) * (Gamma ((1 / 4 + a / 2) + 1))⁻¹ =
      (Gamma (1 / 4 + a / 2))⁻¹ :=
    (one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 / 4 + a / 2)).symm.trans (by simp)
  have hgam_2 : (Gamma (3 / 4 + a / 2 - 1))⁻¹ =
      (3 / 4 + a / 2 - 1) * (Gamma (3 / 4 + a / 2))⁻¹ := by
    have h := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (3 / 4 + a / 2 - 1)
    rwa [sub_add_cancel] at h
  have heven := kummerM_add_one_sub_two_mul_kummerM α u
  have hodd := two_mul_kummerM_add_one_sub_kummerM_half β u
  have hβ_eq : β - 1 / 2 = 3 / 4 + a / 2 - 1 := by dsimp [β]; ring
  have hβ2_eq : 2 * β = a + 1 / 2 := by dsimp [β]; ring
  have hz2_eq : 2 * u = z ^ 2 := by dsimp [u]; ring
  rw [hβ_eq, hβ2_eq] at hodd
  rw [hz2_eq] at heven
  rw [hp2_1, hp2_2, hp2_sub1, hp2_add2,
    show (a - 1) / 2 + 1 / 4 = α by dsimp [α]; ring,
    show (a - 1) / 2 + 3 / 4 = β by dsimp [β]; ring,
    show a / 2 + 3 / 4 = α + 1 by dsimp [α]; ring,
    show (a + 1) / 2 + 1 / 4 = α + 1 by dsimp [α]; ring,
    show (a + 1) / 2 + 3 / 4 = β + 1 by dsimp [β]; ring,
    show 3 / 4 + (a - 1) / 2 = 1 / 4 + a / 2 by ring,
    show 1 / 4 + (a - 1) / 2 = 3 / 4 + a / 2 - 1 by ring,
    show 3 / 4 + (a + 1) / 2 = (1 / 4 + a / 2) + 1 by ring,
    show 1 / 4 + (a + 1) / 2 = 3 / 4 + a / 2 by ring,
    show -(a / 2 - 1 / 4) = -α by rfl,
    show -(a / 2 + 1 / 4) = -β by rfl]
  have hpart_e :
      (2 : ℂ) ^ (-α) / Gamma (1 / 4 + a / 2) * kummerM α (1 / 2) u =
        z * (-((2 : ℂ) ^ (-α) * z / Gamma (1 / 4 + a / 2) * kummerM (α + 1) (3 / 2) u)) +
          (a + 1 / 2) * ((2 : ℂ) ^ (-α) * 2⁻¹ / Gamma ((1 / 4 + a / 2) + 1) *
            kummerM (α + 1) (1 / 2) u) := by
    calc (2 : ℂ) ^ (-α) / Gamma (1 / 4 + a / 2) * kummerM α (1 / 2) u
        = (2 : ℂ) ^ (-α) * (Gamma (1 / 4 + a / 2))⁻¹ *
            (kummerM (α + 1) (1 / 2) u - z ^ 2 * kummerM (α + 1) (3 / 2) u) := by
          rw [heven, div_eq_mul_inv]
      _ = (2 : ℂ) ^ (-α) * ((1 / 4 + a / 2) * (Gamma ((1 / 4 + a / 2) + 1))⁻¹) *
              kummerM (α + 1) (1 / 2) u -
            (2 : ℂ) ^ (-α) * (Gamma (1 / 4 + a / 2))⁻¹ * z ^ 2 *
              kummerM (α + 1) (3 / 2) u := by rw [hgam_1]; ring
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hpart_o :
      -((2 : ℂ) ^ (-β) * 2 * z / Gamma (3 / 4 + a / 2 - 1) * kummerM β (3 / 2) u) =
        z * ((2 : ℂ) ^ (-β) / Gamma (3 / 4 + a / 2) * kummerM β (1 / 2) u) +
          (a + 1 / 2) * (-((2 : ℂ) ^ (-β) * z / Gamma (3 / 4 + a / 2) *
            kummerM (β + 1) (3 / 2) u)) := by
    calc -((2 : ℂ) ^ (-β) * 2 * z / Gamma (3 / 4 + a / 2 - 1) * kummerM β (3 / 2) u)
        = -((2 : ℂ) ^ (-β) * z * (Gamma (3 / 4 + a / 2))⁻¹ *
            (2 * (3 / 4 + a / 2 - 1) * kummerM β (3 / 2) u)) := by
          rw [div_eq_mul_inv, hgam_2]; ring
      _ = -((2 : ℂ) ^ (-β) * z * (Gamma (3 / 4 + a / 2))⁻¹ *
            ((a + 1 / 2) * kummerM (β + 1) (3 / 2) u - kummerM β (1 / 2) u)) := by
          rw [hodd]
      _ = _ := by simp only [div_eq_mul_inv]; ring
  calc (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) *
        ((2 : ℂ) ^ (-α) / Gamma (1 / 4 + a / 2) * kummerM α (1 / 2) u -
          (2 : ℂ) ^ (-β) * 2 * z / Gamma (3 / 4 + a / 2 - 1) * kummerM β (3 / 2) u)
      = (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) *
          ((2 : ℂ) ^ (-α) / Gamma (1 / 4 + a / 2) * kummerM α (1 / 2) u +
            (-((2 : ℂ) ^ (-β) * 2 * z / Gamma (3 / 4 + a / 2 - 1) * kummerM β (3 / 2) u))) := by
        ring
    _ = _ := by rw [hpart_e, hpart_o]; ring

/-- **Lowering differential recurrence** in `HasDerivAt` form:
`U_p'(a, z) = (z / 2) * U_p(a, z) - U_p(a - 1, z)`. -/
theorem hasDerivAt_parabolicCylinderU_sub (a z : ℂ) :
    HasDerivAt (parabolicCylinderU a)
      ((z / 2) * parabolicCylinderU a z - parabolicCylinderU (a - 1) z) z := by
  refine (hasDerivAt_parabolicCylinderU_add a z).congr_deriv ?_
  linear_combination parabolicCylinderU_sub_one_eq a z

/-- **Lowering differential recurrence** in `deriv` form:
`deriv (parabolicCylinderU a) z = (z / 2) * U_p(a, z) - U_p(a - 1, z)`. -/
theorem deriv_parabolicCylinderU_sub (a z : ℂ) :
    deriv (parabolicCylinderU a) z =
      (z / 2) * parabolicCylinderU a z - parabolicCylinderU (a - 1) z :=
  (hasDerivAt_parabolicCylinderU_sub a z).deriv

/-- **Weber's differential equation** for `Complex.parabolicCylinderU`:
`U_p''(a, z) - (z ^ 2 / 4 + a) * U_p(a, z) = 0`. -/
theorem parabolicCylinderU_ode (a z : ℂ) :
    deriv (deriv (parabolicCylinderU a)) z - (z ^ 2 / 4 + a) * parabolicCylinderU a z = 0 := by
  have hd1 : deriv (parabolicCylinderU a) =
      fun w : ℂ ↦ -(w / 2) * parabolicCylinderU a w - (a + 1 / 2) * parabolicCylinderU (a + 1) w :=
    funext (deriv_parabolicCylinderU_add a)
  have hlin : HasDerivAt (fun w : ℂ ↦ -(w / 2)) (-(1 / 2)) z :=
    ((hasDerivAt_id z).div_const 2).neg
  have hd_prod := hlin.fun_mul (hasDerivAt_parabolicCylinderU_add a z)
  have hd_next := (hasDerivAt_parabolicCylinderU_sub (a + 1) z).const_mul (a + 1 / 2)
  rw [add_sub_cancel_right] at hd_next
  have hd2 := hd_prod.fun_sub hd_next
  rw [← hd1] at hd2
  rw [hd2.deriv]
  ring

private lemma parabolicCylinderU_scaled_ode (a' c z : ℂ) :
    deriv (deriv (fun w : ℂ ↦ parabolicCylinderU a' (c * w))) z -
      c ^ 2 * ((c * z) ^ 2 / 4 + a') * parabolicCylinderU a' (c * z) = 0 := by
  have hc : ∀ w : ℂ, HasDerivAt (fun t : ℂ ↦ parabolicCylinderU a' (c * t))
      (c * deriv (parabolicCylinderU a') (c * w)) w := fun w ↦ by
    have hm := (differentiable_parabolicCylinderU a' (c * w)).hasDerivAt.comp w
      ((hasDerivAt_id w).const_mul c)
    refine hm.congr_deriv ?_
    ring
  have hd1 : deriv (fun w : ℂ ↦ parabolicCylinderU a' (c * w)) =
      fun w : ℂ ↦ c * deriv (parabolicCylinderU a') (c * w) :=
    funext fun w ↦ (hc w).deriv
  have hdiff' : DifferentiableAt ℂ (deriv (parabolicCylinderU a')) (c * z) :=
    ((analyticAt_parabolicCylinderU a' (c * z)).deriv).differentiableAt
  have hd2 := ((hdiff'.hasDerivAt.comp z ((hasDerivAt_id z).const_mul c)).const_mul c)
  have hd2' : HasDerivAt (fun w : ℂ ↦ c * deriv (parabolicCylinderU a') (c * w))
      (c * (deriv (deriv (parabolicCylinderU a')) (c * z) * c)) z := by
    refine hd2.congr_deriv ?_
    ring
  rw [← hd1] at hd2'
  have hode := parabolicCylinderU_ode a' (c * z)
  rw [hd2'.deriv]
  linear_combination c ^ 2 * hode

/-- **Rotated Weber's ODE** for `z ↦ U_p(-a, -I * z)`:
`d²/dz² U_p(-a, -I * z) - (z ^ 2 / 4 + a) * U_p(-a, -I * z) = 0`. -/
theorem parabolicCylinderU_neg_mul_I_ode (a z : ℂ) :
    deriv (deriv (fun w ↦ parabolicCylinderU (-a) (-I * w))) z -
      (z ^ 2 / 4 + a) * parabolicCylinderU (-a) (-I * z) = 0 := by
  have h := parabolicCylinderU_scaled_ode (-a) (-I) z
  have hI : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, I_sq]
  have hIz : (-I * z) ^ 2 = -(z ^ 2) := by rw [mul_pow, hI, neg_one_mul]
  rw [hI, hIz] at h
  linear_combination h

/-- **Rotated Weber's ODE** for `z ↦ U_p(-a, I * z)`:
`d²/dz² U_p(-a, I * z) - (z ^ 2 / 4 + a) * U_p(-a, I * z) = 0`. -/
theorem parabolicCylinderU_pos_mul_I_ode (a z : ℂ) :
    deriv (deriv (fun w ↦ parabolicCylinderU (-a) (I * w))) z -
      (z ^ 2 / 4 + a) * parabolicCylinderU (-a) (I * z) = 0 := by
  have h := parabolicCylinderU_scaled_ode (-a) I z
  have hIz : (I * z) ^ 2 = -(z ^ 2) := by rw [mul_pow, I_sq, neg_one_mul]
  rw [I_sq, hIz] at h
  linear_combination h

/-- **Reflected Weber's ODE** for `z ↦ U_p(a, -z)`:
`d²/dz² U_p(a, -z) - (z ^ 2 / 4 + a) * U_p(a, -z) = 0`. -/
theorem parabolicCylinderU_neg_arg_ode (a z : ℂ) :
    deriv (deriv (fun w ↦ parabolicCylinderU a (-w))) z -
      (z ^ 2 / 4 + a) * parabolicCylinderU a (-z) = 0 := by
  simpa using parabolicCylinderU_scaled_ode a (-1) z

end CalculusAndODE

/-! ### Section 3: Wronskians, Simple Zeros, and Riccati Reduction -/

section WronskianAndRiccati

private lemma wronskian_weber_const {u v : ℂ → ℂ}
    (hu : Differentiable ℂ u) (hu' : Differentiable ℂ (deriv u))
    (hv : Differentiable ℂ v) (hv' : Differentiable ℂ (deriv v))
    {a : ℂ} (hode_u : ∀ z, deriv (deriv u) z - (z ^ 2 / 4 + a) * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z - (z ^ 2 / 4 + a) * v z = 0) (z : ℂ) :
    u z * deriv v z - deriv u z * v z = u 0 * deriv v 0 - deriv u 0 * v 0 := by
  let W : ℂ → ℂ := fun w ↦ u w * deriv v w - deriv u w * v w
  have hW_deriv (w : ℂ) : HasDerivAt W 0 w := by
    refine (((hu w).hasDerivAt.fun_mul (hv' w).hasDerivAt).fun_sub
      ((hu' w).hasDerivAt.fun_mul (hv w).hasDerivAt)).congr_deriv ?_
    linear_combination u w * hode_v w - v w * hode_u w
  exact is_const_of_deriv_eq_zero (fun w ↦ (hW_deriv w).differentiableAt)
    (fun w ↦ (hW_deriv w).deriv) z 0

private lemma differentiable_deriv_parabolicCylinderU (a : ℂ) :
    Differentiable ℂ (deriv (parabolicCylinderU a)) :=
  fun z ↦ ((analyticAt_parabolicCylinderU a z).deriv).differentiableAt

private lemma differentiable_parabolicCylinderU_scaled (a' c : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ parabolicCylinderU a' (c * w)) :=
  (differentiable_parabolicCylinderU a').comp (differentiable_id.const_mul c)

private lemma differentiable_deriv_parabolicCylinderU_scaled (a' c : ℂ) :
    Differentiable ℂ (deriv (fun w : ℂ ↦ parabolicCylinderU a' (c * w))) := by
  have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ parabolicCylinderU a' (c * w)) Set.univ :=
    fun w _ ↦ (analyticAt_parabolicCylinderU a' (c * w)).comp (analyticAt_const.mul analyticAt_id)
  exact fun z ↦ ((han z trivial).deriv).differentiableAt

private lemma deriv_parabolicCylinderU_scaled_zero (a' c : ℂ) :
    deriv (fun w : ℂ ↦ parabolicCylinderU a' (c * w)) 0 = c * deriv (parabolicCylinderU a') 0 := by
  have hq : HasDerivAt (fun w : ℂ ↦ c * w) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have h := ((differentiable_parabolicCylinderU a' (c * 0)).hasDerivAt.comp (0 : ℂ) hq).deriv
  change deriv (fun w : ℂ ↦ parabolicCylinderU a' (c * w)) 0 = _ at h
  simpa [mul_zero, mul_comm] using h

/-- **Reflected Wronskian identity**:
`W{U_p(a, ·), U_p(a, -·)}(z) = √(2 * π) / Γ(a + 1 / 2)` unconditionally on `ℂ × ℂ`. -/
theorem wronskian_parabolicCylinderU_neg (a z : ℂ) :
    parabolicCylinderU a z * deriv (fun w ↦ parabolicCylinderU a (-w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU a (-z) =
      Complex.sqrt (2 * π) / Gamma (a + 1 / 2) := by
  have hfn : (fun w : ℂ ↦ parabolicCylinderU a (-w)) =
      fun w : ℂ ↦ parabolicCylinderU a ((-1 : ℂ) * w) := by ext w; simp
  have hc := wronskian_weber_const (differentiable_parabolicCylinderU a)
    (differentiable_deriv_parabolicCylinderU a)
    (by simpa [hfn] using differentiable_parabolicCylinderU_scaled a (-1))
    (by simpa [hfn] using differentiable_deriv_parabolicCylinderU_scaled a (-1))
    (parabolicCylinderU_ode a) (parabolicCylinderU_neg_arg_ode a) z
  rw [hc, neg_zero, hfn, deriv_parabolicCylinderU_scaled_zero, parabolicCylinderU_zero,
    deriv_parabolicCylinderU_zero]
  have hdup := inv_Gamma_two_mul_eq (a / 2 + 1 / 4)
  rw [show 2 * (a / 2 + 1 / 4) = a + 1 / 2 by ring,
    show 1 - (a + 1 / 2) = 1 / 2 - a by ring,
    show a / 2 + 1 / 4 + 1 / 2 = 3 / 4 + a / 2 by ring,
    show a / 2 + 1 / 4 = 1 / 4 + a / 2 by ring] at hdup
  rw [sqrt_two_pi_eq, div_eq_mul_inv (((Real.sqrt 2 * Real.sqrt π : ℝ) : ℂ)), hdup]
  have hpow : (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) =
      (2 : ℂ) ^ (1 / 2 - a) * (Real.sqrt 2 : ℂ)⁻¹ := by
    have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [cpow_neg, sqrt_two_eq_two_cpow]
    rw [hsq2, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    congr 1; ring
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2sq : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
    rw [← div_eq_mul_inv, div_eq_iff hsq2_ne, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  push_cast
  simp only [div_eq_mul_inv]
  calc (Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ *
        (-1 * (-(Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹)) -
        -(Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ *
        ((Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹)
      = ((Real.sqrt π : ℂ) * (Real.sqrt π : ℂ)) *
          (2 * ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (2 : ℂ) ^ (-(a / 2 - 1 / 4)))) *
          (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹ := by ring
    _ = ((Real.sqrt π : ℂ) * (Real.sqrt π : ℂ)) *
          (2 * ((2 : ℂ) ^ (1 / 2 - a) * (Real.sqrt 2 : ℂ)⁻¹)) *
          (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹ := by rw [hpow]
    _ = ((Real.sqrt π : ℂ) * (Real.sqrt π : ℂ)) *
          ((2 : ℂ) ^ (1 / 2 - a) * (2 * (Real.sqrt 2 : ℂ)⁻¹)) *
          (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹ := by ring
    _ = (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) *
          ((2 : ℂ) ^ (1 / 2 - a) * (Real.sqrt π : ℂ) *
            (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹) := by rw [h2sq]; ring

private lemma wronskian_parabolicCylinderU_mul_I_aux (a ε z : ℂ) (hε : ε ^ 2 = 1) :
    parabolicCylinderU a z * deriv (fun w ↦ parabolicCylinderU (-a) (ε * I * w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU (-a) (ε * I * z) =
      exp (ε * I * π * (a - 1 / 2) / 2) := by
  have hode_s : ∀ w, deriv (deriv (fun t ↦ parabolicCylinderU (-a) (ε * I * t))) w -
      (w ^ 2 / 4 + a) * parabolicCylinderU (-a) (ε * I * w) = 0 := fun w ↦ by
    have h := parabolicCylinderU_scaled_ode (-a) (ε * I) w
    have hsq : (ε * I) ^ 2 = -1 := by rw [mul_pow, hε, I_sq, one_mul]
    have hsqw : (ε * I * w) ^ 2 = -(w ^ 2) := by rw [mul_pow, hsq, neg_one_mul]
    rw [hsq, hsqw] at h
    linear_combination h
  have hc := wronskian_weber_const (differentiable_parabolicCylinderU a)
    (differentiable_deriv_parabolicCylinderU a)
    (differentiable_parabolicCylinderU_scaled (-a) (ε * I))
    (differentiable_deriv_parabolicCylinderU_scaled (-a) (ε * I))
    (parabolicCylinderU_ode a) hode_s z
  rw [hc, mul_zero, deriv_parabolicCylinderU_scaled_zero, parabolicCylinderU_zero,
    parabolicCylinderU_zero, deriv_parabolicCylinderU_zero, deriv_parabolicCylinderU_zero]
  set s : ℂ := a / 2 + 1 / 4
  have hs1 : 3 / 4 + a / 2 = s + 1 / 2 := by dsimp [s]; ring
  have hs2 : 1 / 4 + a / 2 = s := by dsimp [s]; ring
  have hs3 : 3 / 4 + (-a) / 2 = 1 - s := by dsimp [s]; ring
  have hs4 : 1 / 4 + (-a) / 2 = 1 - (s + 1 / 2) := by dsimp [s]; ring
  have hp1 : (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (2 : ℂ) ^ (-((-a) / 2 - 1 / 4)) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, show -(a / 2 + 1 / 4) + -((-a) / 2 - 1 / 4) = 0 by ring,
      cpow_zero]
  have hp2 : (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (2 : ℂ) ^ (-((-a) / 2 + 1 / 4)) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, show -(a / 2 - 1 / 4) + -((-a) / 2 + 1 / 4) = 0 by ring,
      cpow_zero]
  have hpi : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = (π : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_nonneg]
  have href1 := pi_div_Gamma_mul_Gamma_one_sub s
  have href2 := pi_div_Gamma_mul_Gamma_one_sub (s + 1 / 2)
  rw [show (π : ℂ) * (s + 1 / 2) = π * s + π / 2 by ring, sin_add_pi_div_two] at href2
  have hexp : exp (ε * I * π * (a - 1 / 2) / 2) = sin (π * s) - ε * I * cos (π * s) := by
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · rw [show 1 * I * π * (a - 1 / 2) / 2 = (π * s) * I - (π / 2) * I by dsimp [s]; ring,
        exp_sub, exp_mul_I, exp_pi_div_two_mul_I, div_eq_iff I_ne_zero]
      linear_combination cos (π * s) * I_sq
    · rw [show -1 * I * π * (a - 1 / 2) / 2 = -(π * s) * I + (π / 2) * I by dsimp [s]; ring,
        exp_add, exp_mul_I, exp_pi_div_two_mul_I, cos_neg, sin_neg]
      simp only [neg_mul, one_mul, sub_eq_add_neg]
      linear_combination -sin (π * s) * I_sq
  rw [hexp, hs1, hs2, hs3, hs4]
  have hterm1 : (Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 + 1 / 4)) / Gamma (s + 1 / 2) *
        (ε * I * (-(Real.sqrt π : ℂ) * (2 : ℂ) ^ (-((-a) / 2 - 1 / 4)) /
          Gamma (1 - (s + 1 / 2)))) =
      -(ε * I) * ((π : ℂ) / (Gamma (s + 1 / 2) * Gamma (1 - (s + 1 / 2)))) := by
    calc _ = -(ε * I) * (((Real.sqrt π : ℂ) * (Real.sqrt π : ℂ)) *
          ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (2 : ℂ) ^ (-((-a) / 2 - 1 / 4))) /
            (Gamma (s + 1 / 2) * Gamma (1 - (s + 1 / 2)))) := by ring
      _ = _ := by rw [hpi, hp1, mul_one]
  have hterm2 : -(Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) / Gamma s *
        ((Real.sqrt π : ℂ) * (2 : ℂ) ^ (-((-a) / 2 + 1 / 4)) / Gamma (1 - s)) =
      -((π : ℂ) / (Gamma s * Gamma (1 - s))) := by
    calc _ = -(((Real.sqrt π : ℂ) * (Real.sqrt π : ℂ)) *
          ((2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (2 : ℂ) ^ (-((-a) / 2 + 1 / 4))) /
            (Gamma s * Gamma (1 - s))) := by ring
      _ = _ := by rw [hpi, hp2, mul_one]
  rw [hterm1, hterm2, href1, href2]
  ring

/-- **Rotated Wronskian identity (`-I * z`)**:
`W{U_p(a, ·), U_p(-a, -I * ·)}(z) = exp (-I * π * (a - 1 / 2) / 2)` on `ℂ × ℂ`. -/
theorem wronskian_parabolicCylinderU_neg_mul_I (a z : ℂ) :
    parabolicCylinderU a z * deriv (fun w ↦ parabolicCylinderU (-a) (-I * w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU (-a) (-I * z) =
      exp (-I * π * (a - 1 / 2) / 2) := by
  simpa [neg_mul] using wronskian_parabolicCylinderU_mul_I_aux a (-1) z (by norm_num)

/-- **Rotated Wronskian identity (`I * z`)**:
`W{U_p(a, ·), U_p(-a, I * ·)}(z) = exp (I * π * (a - 1 / 2) / 2)` on `ℂ × ℂ`. -/
theorem wronskian_parabolicCylinderU_pos_mul_I (a z : ℂ) :
    parabolicCylinderU a z * deriv (fun w ↦ parabolicCylinderU (-a) (I * w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU (-a) (I * z) =
      exp (I * π * (a - 1 / 2) / 2) := by
  simpa using wronskian_parabolicCylinderU_mul_I_aux a 1 z (by norm_num)

/-- `Complex.parabolicCylinderU a` and its derivative never vanish simultaneously at any
`z : ℂ`, unconditionally for all `a : ℂ`. -/
theorem parabolicCylinderU_ne_zero_or_deriv_ne_zero (a z : ℂ) :
    parabolicCylinderU a z ≠ 0 ∨ deriv (parabolicCylinderU a) z ≠ 0 := by
  by_contra! h
  rcases h with ⟨hz0, hz1⟩
  let u : ℂ → ℂ := parabolicCylinderU a
  let P : ℂ → ℂ := fun w ↦ w ^ 2 / 4 + a
  have hiter : ∀ n : ℕ, iteratedDeriv n u z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa [u] using hz0
      | succ k =>
        cases k with
        | zero => simpa [u] using hz1
        | succ m =>
          have hode_fn : deriv (deriv u) = fun w ↦ P w * u w :=
            funext fun w ↦ sub_eq_zero.mp (parabolicCylinderU_ode a w)
          have hP : ContDiffAt ℂ m P z := by
            dsimp only [P]
            fun_prop
          have hu : ContDiffAt ℂ m u z := (analyticAt_parabolicCylinderU a z).contDiffAt
          rw [iteratedDeriv_succ', iteratedDeriv_succ', hode_fn, iteratedDeriv_fun_mul hP hu]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hlt : m - j < m + 2 := by
            have := Finset.mem_range.mp hj
            omega
          rw [ih (m - j) hlt]; simp
  have htop : analyticOrderAt u z = ⊤ := by
    by_contra hne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    have hspec := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (analyticAt_parabolicCylinderU a z) (n := k)).mp hk.symm
    exact hspec.2 (hiter k)
  have hev : u =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hall : ∀ w : ℂ, u w = 0 := fun w ↦
    (analyticOnNhd_parabolicCylinderU a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial hev trivial
  have h0 : u 0 = 0 := hall 0
  have hd0 : deriv u 0 = 0 := by
    have hfun : u = fun _ ↦ (0 : ℂ) := funext hall
    rw [hfun, deriv_const]
  dsimp only [u] at h0 hd0
  rw [parabolicCylinderU_zero] at h0
  rw [deriv_parabolicCylinderU_zero] at hd0
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hp1 : (2 : ℂ) ^ (-(a / 2 + 1 / 4)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hp2 : (2 : ℂ) ^ (-(a / 2 - 1 / 4)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hG1 : Gamma (3 / 4 + a / 2) = 0 := by
    rcases div_eq_zero_iff.mp h0 with hnum | hden
    · exact absurd hnum (mul_ne_zero hpi hp1)
    · exact hden
  have hG2 : Gamma (1 / 4 + a / 2) = 0 := by
    rcases div_eq_zero_iff.mp hd0 with hnum | hden
    · exact absurd hnum (mul_ne_zero (neg_ne_zero.mpr hpi) hp2)
    · exact hden
  obtain ⟨m, hm⟩ := (Gamma_eq_zero_iff (3 / 4 + a / 2)).mp hG1
  obtain ⟨n, hn⟩ := (Gamma_eq_zero_iff (1 / 4 + a / 2)).mp hG2
  have hre : ((1 / 2 : ℝ) : ℂ) = (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) := by
    push_cast
    linear_combination hm - hn
  have hreal := congrArg Complex.re hre
  simp only [ofReal_re, intCast_re] at hreal
  have hreal2 : ((1 : ℤ) : ℝ) = ((2 * ((n : ℤ) - (m : ℤ)) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_two, ← hreal]; ring
  have hint : (1 : ℤ) = 2 * ((n : ℤ) - (m : ℤ)) := Int.cast_injective hreal2
  omega

/-- Every zero of `Complex.parabolicCylinderU a` avoids `a + 1 / 2 = 0` and has nonvanishing
forward shift `U_p(a + 1, z) ≠ 0`. -/
theorem parabolicCylinderU_add_one_ne_zero_of_eq_zero {a z : ℂ}
    (hz : parabolicCylinderU a z = 0) : parabolicCylinderU (a + 1) z ≠ 0 := by
  intro h1
  have hder := (parabolicCylinderU_ne_zero_or_deriv_ne_zero a z).resolve_left (not_not.mpr hz)
  rw [deriv_parabolicCylinderU_add, hz, h1, mul_zero, mul_zero, sub_self] at hder
  exact hder rfl

/-- At any zero `z` of `Complex.parabolicCylinderU a`, the analytic vanishing order equals `1`. -/
theorem analyticOrderAt_parabolicCylinderU_eq_one_of_eq_zero {a z : ℂ}
    (hz : parabolicCylinderU a z = 0) :
    analyticOrderAt (parabolicCylinderU a) z = 1 := by
  have hder := (parabolicCylinderU_ne_zero_or_deriv_ne_zero a z).resolve_left (not_not.mpr hz)
  rw [← Nat.cast_one, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (analyticAt_parabolicCylinderU a z)]
  refine ⟨fun k hk ↦ ?_, by simpa using hder⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  simpa using hz

/-- **Riccati logarithmic-derivative reduction**: on any set `S ⊆ ℂ` where
`Complex.parabolicCylinderU a z ≠ 0`, the ratio
`w(z) = -(a + 1 / 2) * U_p(a + 1, z) / U_p(a, z)` solves the scalar Riccati equation
`w' = (a + 1 / 2) + z * w - w ^ 2` within `S`. -/
theorem isRiccatiSolOn_parabolicCylinderU_ratio (a : ℂ) {S : Set ℂ}
    (hS : ∀ z ∈ S, parabolicCylinderU a z ≠ 0) :
    ODE.IsRiccatiSolOn (fun _ ↦ a + 1 / 2) (fun z ↦ z) (fun _ ↦ -1)
      (fun z ↦ -(a + 1 / 2) * parabolicCylinderU (a + 1) z / parabolicCylinderU a z) S := by
  rw [ODE.isRiccatiSolOn_iff]
  intro z hz
  have hne : parabolicCylinderU a z ≠ 0 := hS z hz
  have hu := (hasDerivAt_parabolicCylinderU_add a z).hasDerivWithinAt (s := S)
  have hv := (hasDerivAt_parabolicCylinderU_sub (a + 1) z).hasDerivWithinAt (s := S)
  rw [add_sub_cancel_right] at hv
  refine ((hv.const_mul (-(a + 1 / 2))).div hu hne).congr_deriv ?_
  field_simp [hne]
  ring

/- Non-vacuity witness for `Complex.isRiccatiSolOn_parabolicCylinderU_ratio` at `a = -3 / 2`:
`w(z) = z⁻¹` solves `w' = -1 + z * w - w ^ 2` on `{z : ℂ | z ≠ 0}`. -/
example :
    ODE.IsRiccatiSolOn (fun _ : ℂ ↦ (-1 : ℂ)) (fun z ↦ z) (fun _ ↦ -1)
      (fun z ↦ z⁻¹) {z : ℂ | z ≠ 0} := by
  have hS : ∀ z ∈ ({z : ℂ | z ≠ 0} : Set ℂ), parabolicCylinderU (-3 / 2) z ≠ 0 := by
    intro z hz
    rw [parabolicCylinderU_neg_three_halves]
    exact mul_ne_zero hz (exp_ne_zero _)
  have hric := isRiccatiSolOn_parabolicCylinderU_ratio (-3 / 2) hS
  refine hric.congr (fun _ _ ↦ by norm_num) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun z hz ↦ ?_
  have hz' : z ≠ 0 := hz
  dsimp only
  rw [show (-3 / 2 : ℂ) + 1 = -1 / 2 by norm_num, parabolicCylinderU_neg_half,
    parabolicCylinderU_neg_three_halves]
  have hexp : exp (-z ^ 2 / 4) ≠ 0 := exp_ne_zero _
  field_simp [hz', hexp]
  ring

end WronskianAndRiccati

/-! ### Section 4: Connection Formulas (DLMF 12.2.19) -/

section ConnectionFormulas

private lemma parabolicCylinderU_eq_neg_add_mul_I_aux (a ε z : ℂ) (hε : ε ^ 2 = 1) :
    parabolicCylinderU a z =
      exp (ε * I * π * (a + 1 / 2)) * parabolicCylinderU a (-z) +
        (Complex.sqrt (2 * π) / Gamma (a + 1 / 2)) * exp (ε * I * π * (a - 1 / 2) / 2) *
          parabolicCylinderU (-a) (ε * I * z) := by
  set E : ℂ := (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) * kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2)
  set O : ℂ :=
    (Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) * z * kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)
  set s : ℂ := a / 2 + 1 / 4
  have hU_pos : parabolicCylinderU a z =
      (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ * E -
        (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ * O := by
    rw [parabolicCylinderU_def]
    dsimp only [E, O]
    simp only [div_eq_mul_inv]
    ring
  have hU_neg : parabolicCylinderU a (-z) =
      (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ * E +
        (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ * O := by
    rw [parabolicCylinderU_def, neg_sq]
    dsimp only [E, O]
    simp only [div_eq_mul_inv]
    ring
  have hI_sq : (ε * I * z) ^ 2 = -(z ^ 2) := by
    rw [mul_pow, mul_pow, hε, I_sq]; ring
  have htrans1 : kummerM ((-a) / 2 + 1 / 4) (1 / 2) (-(z ^ 2 / 2)) =
      exp (-(z ^ 2 / 2)) * kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2) := by
    have h := kummerM_kummer_transform ((-a) / 2 + 1 / 4) one_half_add_nat_ne_zero (-(z ^ 2 / 2))
    rwa [show (1 / 2 : ℂ) - ((-a) / 2 + 1 / 4) = a / 2 + 1 / 4 by ring, neg_neg] at h
  have htrans2 : kummerM ((-a) / 2 + 3 / 4) (3 / 2) (-(z ^ 2 / 2)) =
      exp (-(z ^ 2 / 2)) * kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2) := by
    have h := kummerM_kummer_transform ((-a) / 2 + 3 / 4) three_halves_add_nat_ne_zero
      (-(z ^ 2 / 2))
    rwa [show (3 / 2 : ℂ) - ((-a) / 2 + 3 / 4) = a / 2 + 3 / 4 by ring, neg_neg] at h
  have hexp_mul : exp (z ^ 2 / 4) * exp (-(z ^ 2 / 2)) = exp (-z ^ 2 / 4) := by
    rw [← exp_add]; congr 1; ring
  have hU_rot : parabolicCylinderU (-a) (ε * I * z) =
      (2 : ℂ) ^ (a / 2 - 1 / 4) * (Gamma (3 / 4 - a / 2))⁻¹ * E -
        (ε * I) * (2 : ℂ) ^ (a / 2 + 1 / 4) * (Gamma (1 / 4 - a / 2))⁻¹ * O := by
    rw [parabolicCylinderU_def, hI_sq, show -(-(z ^ 2)) / 4 = z ^ 2 / 4 by ring,
      show -(z ^ 2) / 2 = -(z ^ 2 / 2) by ring, htrans1, htrans2,
      show -((-a) / 2 + 1 / 4) = a / 2 - 1 / 4 by ring,
      show -((-a) / 2 - 1 / 4) = a / 2 + 1 / 4 by ring,
      show 3 / 4 + (-a) / 2 = 3 / 4 - a / 2 by ring,
      show 1 / 4 + (-a) / 2 = 1 / 4 - a / 2 by ring]
    dsimp only [E, O]
    calc (Real.sqrt π : ℂ) * exp (z ^ 2 / 4) *
          ((2 : ℂ) ^ (a / 2 - 1 / 4) / Gamma (3 / 4 - a / 2) *
              (exp (-(z ^ 2 / 2)) * kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2)) -
            (2 : ℂ) ^ (a / 2 + 1 / 4) * (ε * I * z) / Gamma (1 / 4 - a / 2) *
              (exp (-(z ^ 2 / 2)) * kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)))
        = (2 : ℂ) ^ (a / 2 - 1 / 4) * (Gamma (3 / 4 - a / 2))⁻¹ *
            ((Real.sqrt π : ℂ) * (exp (z ^ 2 / 4) * exp (-(z ^ 2 / 2))) *
              kummerM (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2)) -
          ε * I * (2 : ℂ) ^ (a / 2 + 1 / 4) * (Gamma (1 / 4 - a / 2))⁻¹ *
            ((Real.sqrt π : ℂ) * (exp (z ^ 2 / 4) * exp (-(z ^ 2 / 2))) * z *
              kummerM (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)) := by
          simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [hexp_mul]
  have hdup := inv_Gamma_two_mul_eq s
  rw [show 2 * s = a + 1 / 2 by dsimp [s]; ring,
    show 1 - (a + 1 / 2) = 1 / 2 - a by ring,
    show s + 1 / 2 = 3 / 4 + a / 2 by dsimp [s]; ring,
    show s = 1 / 4 + a / 2 by dsimp [s]; ring] at hdup
  have hpre : Complex.sqrt (2 * π) / Gamma (a + 1 / 2) =
      2 * (π : ℂ) * (2 : ℂ) ^ (-a) * (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹ := by
    rw [sqrt_two_pi_eq, div_eq_mul_inv, hdup]
    push_cast
    have hpow2 : (Real.sqrt 2 : ℂ) * (2 : ℂ) ^ (1 / 2 - a) = 2 * (2 : ℂ) ^ (-a) := by
      have h1 : (2 : ℂ) * (2 : ℂ) ^ (-a) = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-a) := by
        rw [cpow_one]
      rw [sqrt_two_eq_two_cpow, h1, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
      congr 1; ring
    have hpi : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = (π : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_nonneg]
    calc (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) *
          ((2 : ℂ) ^ (1 / 2 - a) * (Real.sqrt π : ℂ) *
            (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹)
        = ((Real.sqrt 2 : ℂ) * (2 : ℂ) ^ (1 / 2 - a)) *
            ((Real.sqrt π : ℂ) * (Real.sqrt π : ℂ)) *
            (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹ := by ring
      _ = _ := by rw [hpow2, hpi]; ring
  have href1 := pi_div_Gamma_mul_Gamma_one_sub s
  have href2 := pi_div_Gamma_mul_Gamma_one_sub (s + 1 / 2)
  rw [show (π : ℂ) * (s + 1 / 2) = π * s + π / 2 by ring, sin_add_pi_div_two] at href2
  have href1' : (π : ℂ) / (Gamma (1 / 4 + a / 2) * Gamma (3 / 4 - a / 2)) = sin (π * s) := by
    rw [show (1 / 4 + a / 2) = s by dsimp [s]; ring,
      show 3 / 4 - a / 2 = 1 - s by dsimp [s]; ring]
    exact href1
  have href2' : (π : ℂ) / (Gamma (3 / 4 + a / 2) * Gamma (1 / 4 - a / 2)) = cos (π * s) := by
    rwa [show s + 1 / 2 = 3 / 4 + a / 2 by dsimp [s]; ring,
      show 1 - (3 / 4 + a / 2) = 1 / 4 - a / 2 by ring] at href2
  have hp_e : (2 : ℂ) ^ (-a) * (2 : ℂ) ^ (a / 2 - 1 / 4) = (2 : ℂ) ^ (-(a / 2 + 1 / 4)) := by
    rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
  have hp_o : (2 : ℂ) ^ (-a) * (2 : ℂ) ^ (a / 2 + 1 / 4) = (2 : ℂ) ^ (-(a / 2 - 1 / 4)) := by
    rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
  have hz_eq : exp (π * s * I) = cos (π * s) + sin (π * s) * I := exp_mul_I (π * s)
  have hw_eq : exp (-(π * s * I)) = cos (π * s) - sin (π * s) * I := by
    rw [← neg_mul, exp_mul_I, cos_neg, sin_neg, neg_mul, sub_eq_add_neg]
  have hzw : exp (π * s * I) * exp (-(π * s * I)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h2sin : 2 * sin (π * s) = (exp (-(π * s * I)) - exp (π * s * I)) * I := by
    rw [hz_eq, hw_eq]
    linear_combination 2 * sin (π * s) * I_sq
  have h2cos : 2 * cos (π * s) = exp (π * s * I) + exp (-(π * s * I)) := by
    rw [hz_eq, hw_eq]; ring
  have htrig_e : exp (ε * I * π * (a + 1 / 2)) +
      2 * sin (π * s) * exp (ε * I * π * (a - 1 / 2) / 2) = 1 := by
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · rw [show (1 : ℂ) * I * π * (a + 1 / 2) = 2 * (π * s * I) by dsimp [s]; ring,
        show (1 : ℂ) * I * π * (a - 1 / 2) / 2 = π * s * I - π / 2 * I by dsimp [s]; ring,
        show (2 : ℂ) * (π * s * I) = π * s * I + π * s * I by ring,
        exp_add, exp_sub, exp_pi_div_two_mul_I, h2sin]
      calc exp (π * s * I) * exp (π * s * I) +
            (exp (-(π * s * I)) - exp (π * s * I)) * I * (exp (π * s * I) / I)
          = exp (π * s * I) * exp (π * s * I) +
              (exp (π * s * I) * exp (-(π * s * I)) - exp (π * s * I) * exp (π * s * I)) := by
            field_simp [I_ne_zero]
        _ = 1 := by rw [hzw]; ring
    · rw [show (-1 : ℂ) * I * π * (a + 1 / 2) = -(2 * (π * s * I)) by dsimp [s]; ring,
        show (-1 : ℂ) * I * π * (a - 1 / 2) / 2 = -(π * s * I) + π / 2 * I by dsimp [s]; ring,
        show -(2 * (π * s * I)) = -(π * s * I) + -(π * s * I) by ring,
        exp_add, exp_add, exp_pi_div_two_mul_I, h2sin]
      calc exp (-(π * s * I)) * exp (-(π * s * I)) +
            (exp (-(π * s * I)) - exp (π * s * I)) * I * (exp (-(π * s * I)) * I)
          = exp (-(π * s * I)) * exp (-(π * s * I)) +
              I ^ 2 * (exp (-(π * s * I)) * exp (-(π * s * I)) -
                exp (π * s * I) * exp (-(π * s * I))) := by ring
        _ = 1 := by rw [I_sq, hzw]; ring
  have htrig_o : -exp (ε * I * π * (a + 1 / 2)) +
      2 * (ε * I) * cos (π * s) * exp (ε * I * π * (a - 1 / 2) / 2) = 1 := by
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · rw [show (1 : ℂ) * I * π * (a + 1 / 2) = 2 * (π * s * I) by dsimp [s]; ring,
        show (1 : ℂ) * I * π * (a - 1 / 2) / 2 = π * s * I - π / 2 * I by dsimp [s]; ring,
        show (2 : ℂ) * (π * s * I) = π * s * I + π * s * I by ring,
        show 2 * ((1 : ℂ) * I) * cos (π * s) = (1 * I) * (2 * cos (π * s)) by ring,
        exp_add, exp_sub, exp_pi_div_two_mul_I, h2cos]
      calc -(exp (π * s * I) * exp (π * s * I)) +
            (1 * I) * (exp (π * s * I) + exp (-(π * s * I))) * (exp (π * s * I) / I)
          = -(exp (π * s * I) * exp (π * s * I)) +
              (exp (π * s * I) + exp (-(π * s * I))) * exp (π * s * I) := by
            field_simp [I_ne_zero]
        _ = -(exp (π * s * I) * exp (π * s * I)) +
              (exp (π * s * I) * exp (π * s * I) + exp (π * s * I) * exp (-(π * s * I))) := by
            ring
        _ = 1 := by rw [hzw]; ring
    · rw [show (-1 : ℂ) * I * π * (a + 1 / 2) = -(2 * (π * s * I)) by dsimp [s]; ring,
        show (-1 : ℂ) * I * π * (a - 1 / 2) / 2 = -(π * s * I) + π / 2 * I by dsimp [s]; ring,
        show -(2 * (π * s * I)) = -(π * s * I) + -(π * s * I) by ring,
        show 2 * ((-1 : ℂ) * I) * cos (π * s) = (-1 * I) * (2 * cos (π * s)) by ring,
        exp_add, exp_add, exp_pi_div_two_mul_I, h2cos]
      calc -(exp (-(π * s * I)) * exp (-(π * s * I))) +
            (-1 * I) * (exp (π * s * I) + exp (-(π * s * I))) * (exp (-(π * s * I)) * I)
          = -(exp (-(π * s * I)) * exp (-(π * s * I))) -
              I ^ 2 * ((exp (π * s * I) + exp (-(π * s * I))) * exp (-(π * s * I))) := by ring
        _ = -(exp (-(π * s * I)) * exp (-(π * s * I))) +
              (exp (π * s * I) * exp (-(π * s * I)) +
                exp (-(π * s * I)) * exp (-(π * s * I))) := by
            rw [I_sq]; ring
        _ = 1 := by rw [hzw]; ring
  have hprod_comb :
      (Complex.sqrt (2 * π) / Gamma (a + 1 / 2)) * exp (ε * I * π * (a - 1 / 2) / 2) *
        parabolicCylinderU (-a) (ε * I * z) =
      2 * sin (π * s) * exp (ε * I * π * (a - 1 / 2) / 2) *
          ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ * E) -
        2 * (ε * I) * cos (π * s) * exp (ε * I * π * (a - 1 / 2) / 2) *
          ((2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ * O) := by
    rw [hpre, hU_rot]
    calc (2 * (π : ℂ) * (2 : ℂ) ^ (-a) * (Gamma (1 / 4 + a / 2))⁻¹ *
            (Gamma (3 / 4 + a / 2))⁻¹) * exp (ε * I * π * (a - 1 / 2) / 2) *
          ((2 : ℂ) ^ (a / 2 - 1 / 4) * (Gamma (3 / 4 - a / 2))⁻¹ * E -
            ε * I * (2 : ℂ) ^ (a / 2 + 1 / 4) * (Gamma (1 / 4 - a / 2))⁻¹ * O)
        = 2 * ((π : ℂ) / (Gamma (1 / 4 + a / 2) * Gamma (3 / 4 - a / 2))) *
            exp (ε * I * π * (a - 1 / 2) / 2) *
            (((2 : ℂ) ^ (-a) * (2 : ℂ) ^ (a / 2 - 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ * E) -
          2 * (ε * I) * ((π : ℂ) / (Gamma (3 / 4 + a / 2) * Gamma (1 / 4 - a / 2))) *
            exp (ε * I * π * (a - 1 / 2) / 2) *
            (((2 : ℂ) ^ (-a) * (2 : ℂ) ^ (a / 2 + 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ * O) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [href1', href2', hp_e, hp_o]
  rw [hU_pos, hU_neg, hprod_comb]
  linear_combination
    (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ * E * (-htrig_e) +
    (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ * O * htrig_o

/-- **DLMF 12.2.19 connection formula (`-I * z` branch)**: unconditionally for all `a, z : ℂ`,
`U_p(a, z) = exp (-I * π * (a + 1 / 2)) * U_p(a, -z) +`
`(Complex.sqrt (2 * π) / Gamma (a + 1 / 2)) * exp (-I * π * (a - 1 / 2) / 2) * U_p(-a, -I * z)`. -/
theorem parabolicCylinderU_eq_neg_add_neg_mul_I (a z : ℂ) :
    parabolicCylinderU a z =
      exp (-I * π * (a + 1 / 2)) * parabolicCylinderU a (-z) +
        (Complex.sqrt (2 * π) / Gamma (a + 1 / 2)) * exp (-I * π * (a - 1 / 2) / 2) *
          parabolicCylinderU (-a) (-I * z) := by
  simpa [neg_mul] using parabolicCylinderU_eq_neg_add_mul_I_aux a (-1) z (by norm_num)

/-- **DLMF 12.2.19 connection formula (`I * z` branch)**: unconditionally for all `a, z : ℂ`,
`U_p(a, z) = exp (I * π * (a + 1 / 2)) * U_p(a, -z) +`
`(Complex.sqrt (2 * π) / Gamma (a + 1 / 2)) * exp (I * π * (a - 1 / 2) / 2) * U_p(-a, I * z)`. -/
theorem parabolicCylinderU_eq_neg_add_pos_mul_I (a z : ℂ) :
    parabolicCylinderU a z =
      exp (I * π * (a + 1 / 2)) * parabolicCylinderU a (-z) +
        (Complex.sqrt (2 * π) / Gamma (a + 1 / 2)) * exp (I * π * (a - 1 / 2) / 2) *
          parabolicCylinderU (-a) (I * z) := by
  simpa using parabolicCylinderU_eq_neg_add_mul_I_aux a 1 z (by norm_num)

end ConnectionFormulas

end Complex

end
