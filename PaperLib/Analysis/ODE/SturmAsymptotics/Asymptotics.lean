module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Trigonometric Root Inversion and Nodal Zero Asymptotics

This module establishes quantitative trigonometric characteristic root inversion, reciprocal
root expansions, uniform nodal zero counting and asymptotics on `(0, 1)`, and concrete
cosine nodal zero witnesses on `[0, 1]`.

## Main declarations

* `ODE.trig_sin_root_inversion`, `ODE.trig_cos_root_inversion`,
  `ODE.trig_sin_root_inversion_of_alternating`, `ODE.trig_cos_root_inversion_of_alternating`:
  asymptotic inversion of perturbed sine and cosine characteristic equations near `n * π` and
  `(n + 1 / 2) * π`.
* `ODE.not_trig_sin_root_inversion_alternating_cos`,
  `ODE.not_trig_cos_root_inversion_alternating_sin`: hypothesis-sharpness counterexamples showing
  that combining both `(-1)^n` and a trigonometric factor on the second term fails at odd `n`.
* `ODE.inv_sturmRoot_asymp`, `ODE.inv_sq_sturmRoot_asymp`, `ODE.inv_sturmRoot_asymp_mul_pi`,
  `ODE.inv_sturmRoot_asymp_add_half_mul_pi`, `ODE.inv_sq_sturmRoot_asymp_mul_pi`,
  `ODE.inv_sq_sturmRoot_asymp_add_half_mul_pi`: reciprocal expansions `1 / k n` and
  `1 / (k n)^2` for general `k₀ n ≥ c * n`, `k₀ n = n * π`, and `k₀ n = (n + 1 / 2) * π`.
* `ODE.cosineProfile_nodalZeros`, `ODE.sineProfile_nodalZeros`,
  `ODE.reflectedSineProfile_nodalZeros`: exact nodal zero count `n` on `(0, 1)` and uniform
  `O(n⁻²)` phase asymptotics for cosine, Dirichlet-at-`0` sine, and Dirichlet-at-`1` reflected
  sine profiles.
* `ODE.cos_nodalZeros_unitInterval`: exact nodal zeros `(j + 1 / 2) / n` of
  `x ↦ Real.cos (n * π * x)` on `(0, 1)` for `n ≥ 1`.

## References

* A. Sinan Ozkan, İbrahim Adalar, *Inverse nodal problems for Sturm-Liouville equation with
  nonlocal boundary conditions*, arXiv:2202.03336 (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set
open scoped Real

namespace ODE

/-! ### Trigonometric Root Inversion and Reciprocal Expansions -/

section TrigRootInversion

private lemma abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have h1 : 0 ≤ 1 - Real.cos x := sub_nonneg.2 (Real.cos_le_one x)
  have h2 : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  rwa [abs_of_nonneg h1]

private lemma abs_cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_sub_comm]; exact abs_one_sub_cos_le x

private lemma trig_delta_bound {k k₀ κ θ : ℕ → ℝ} {c C M : ℝ} (hc : 0 < c)
    (hk₀ : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ k₀ n) (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hθ : ∀ n, |θ n| ≤ 1) (hclose : ∀ᶠ (n : ℕ) in atTop, |k n - k₀ n| ≤ 1 / 4)
    (heqn : ∀ᶠ (n : ℕ) in atTop, |k n * Real.sin (k n - k₀ n) - κ n * θ n| ≤ C / (n : ℝ)) :
    ∃ B ≥ 0, ∀ᶠ (n : ℕ) in atTop,
      |k n - k₀ n| ≤ B / (n : ℝ) ∧ (c / 2) * (n : ℝ) ≤ k n ∧ c * (n : ℝ) ≤ k₀ n ∧ 1 ≤ (n : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₁ N₁ le_rfl)
  set C₀ : ℝ := max C 0; set c₁ : ℝ := c / 2; set B₁ : ℝ := M + C₀
  have hC₀ : 0 ≤ C₀ := le_max_right C 0; have hc₁ : 0 < c₁ := half_pos hc
  have hB₁ : 0 ≤ B₁ := add_nonneg hM hC₀; set B₂ : ℝ := Real.pi / 2 * B₁ / c₁
  refine ⟨B₂, by positivity, ?_⟩
  have hnat : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ∧ 1 / 2 ≤ c * (n : ℝ) := by
    refine (eventually_ge_atTop (Nat.ceil (max 1 (1 / (2 * c))))).mono fun n hn ↦ ?_
    have hceil : max 1 (1 / (2 * c)) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    refine ⟨(le_max_left _ _).trans hceil, ?_⟩
    calc (1 / 2 : ℝ) = c * (1 / (2 * c)) := by field_simp
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hceil) hc.le
  filter_upwards [hk₀, hκ, hclose, heqn, hnat] with n hk₀n hκn hcn heq ⟨hn1, hcn_half⟩
  set δ : ℝ := k n - k₀ n
  have hk_ge : c₁ * (n : ℝ) ≤ k n := by
    have hlow : k₀ n - 1 / 4 ≤ k n := by linarith [(abs_le.1 hcn).1]
    dsimp only [c₁]; linarith
  have hk_pos : 0 < k n := (mul_pos hc₁ (zero_lt_one.trans_le hn1)).trans_le hk_ge
  have htri : |k n * Real.sin δ| ≤ B₁ := by
    have h1 : |k n * Real.sin δ| ≤ |k n * Real.sin δ - κ n * θ n| + |κ n * θ n| := by
      simpa [sub_add_cancel] using abs_add_le (k n * Real.sin δ - κ n * θ n) (κ n * θ n)
    have hC_le : C / (n : ℝ) ≤ C₀ :=
      (div_le_div_of_nonneg_right (le_max_left C 0) (zero_le_one.trans hn1)).trans
        ((div_le_div_of_nonneg_left hC₀ zero_lt_one hn1).trans_eq (div_one C₀))
    have hκθ : |κ n * θ n| ≤ M := by
      rw [abs_mul]; exact (mul_le_mul hκn (hθ n) (abs_nonneg _) hM).trans_eq (mul_one M)
    linarith
  have hsin_le : |Real.sin δ| ≤ B₁ / (c₁ * (n : ℝ)) := by
    rw [abs_mul, abs_of_pos hk_pos] at htri
    exact ((le_div_iff₀' hk_pos).2 htri).trans
      (div_le_div_of_nonneg_left hB₁ (mul_pos hc₁ (zero_lt_one.trans_le hn1)) hk_ge)
  have hδ_le : |δ| ≤ B₂ / (n : ℝ) := by
    calc |δ| = Real.pi / 2 * (2 / Real.pi * |δ|) := by field_simp
      _ ≤ Real.pi / 2 * |Real.sin δ| :=
          mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin
            (hcn.trans (by linarith [Real.two_le_pi]))) (by positivity)
      _ ≤ Real.pi / 2 * (B₁ / (c₁ * (n : ℝ))) := mul_le_mul_of_nonneg_left hsin_le (by positivity)
      _ = B₂ / (n : ℝ) := by dsimp only [B₂]; ring
  exact ⟨hδ_le, hk_ge, hk₀n, hn1⟩

private lemma trig_delta_inversion {k k₀ κ : ℕ → ℝ} {c C M : ℝ} (hc : 0 < c)
    (hk₀ : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ k₀ n) (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hclose : ∀ᶠ (n : ℕ) in atTop, |k n - k₀ n| ≤ 1 / 4)
    (heqn : ∀ᶠ (n : ℕ) in atTop,
      |k n * Real.sin (k n - k₀ n) - κ n * Real.cos (k n - k₀ n)| ≤ C / (n : ℝ)) :
    ∃ C' ≥ 0, ∀ᶠ (n : ℕ) in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ C' / (n : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₁ N₁ le_rfl)
  obtain ⟨B₂, hB₂, hδ_bound⟩ := trig_delta_bound hc hk₀ hκ (fun _ ↦ Real.abs_cos_le_one _)
    hclose heqn
  set C₀ : ℝ := max C 0; set c₁ : ℝ := c / 2; have hc₁ : 0 < c₁ := half_pos hc
  set C' : ℝ := C₀ / c₁ + B₂ ^ 3 / 6 + M * B₂ ^ 2 / (2 * c₁) + M * B₂ / (c₁ * c)
  refine ⟨C', by positivity, ?_⟩
  filter_upwards [hδ_bound, hκ, heqn] with n ⟨hδ_le, hk_ge, hk₀_ge, hn1⟩ hκn heq
  set δ : ℝ := k n - k₀ n; have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hk_pos : 0 < k n := (mul_pos hc₁ hn_pos).trans_le hk_ge
  have hk₀_pos : 0 < k₀ n := (mul_pos hc hn_pos).trans_le hk₀_ge
  have ht1 : |(k n * Real.sin δ - κ n * Real.cos δ) / k n| ≤ (C₀ / c₁) / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos hk_pos]
    exact (div_le_div₀ (by positivity)
      (heq.trans (div_le_div_of_nonneg_right (le_max_left C 0) hn_pos.le))
      (mul_pos hc₁ hn_pos) hk_ge).trans_eq (by ring)
  have ht2 : |δ - Real.sin δ| ≤ (B₂ ^ 3 / 6) / (n : ℝ) ^ 2 :=
    (Real.abs_sub_sin_le δ).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      hδ_le 3) (by positivity)).trans ((by ring : (B₂ / (n : ℝ)) ^ 3 / 6 =
        (B₂ ^ 3 / 6) / (n : ℝ) ^ 3).le.trans (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hn_pos) (by nlinarith))))
  have ht3 : |(κ n / k n) * (Real.cos δ - 1)| ≤ (M * B₂ ^ 2 / (2 * c₁)) / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hk_pos]
    have hcos_le : |Real.cos δ - 1| ≤ (B₂ / (n : ℝ)) ^ 2 / 2 :=
      (abs_cos_sub_one_le δ).trans (by rw [← sq_abs δ]; gcongr)
    calc (|κ n| / k n) * |Real.cos δ - 1|
        ≤ (M / (c₁ * (n : ℝ))) * ((B₂ / (n : ℝ)) ^ 2 / 2) :=
          mul_le_mul (div_le_div₀ hM hκn (mul_pos hc₁ hn_pos) hk_ge) hcos_le (abs_nonneg _)
            (by positivity)
      _ = (M * B₂ ^ 2 / (2 * c₁)) / (n : ℝ) ^ 3 := by ring
      _ ≤ (M * B₂ ^ 2 / (2 * c₁)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) (by nlinarith)
  have ht4 : |κ n / k n - κ n / k₀ n| ≤ (M * B₂ / (c₁ * c)) / (n : ℝ) ^ 2 := by
    have hdiff : κ n / k n - κ n / k₀ n = -(κ n * δ) / (k n * k₀ n) := by
      dsimp only [δ]; field_simp [hk_pos.ne', hk₀_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos hk_pos hk₀_pos)]
    calc |κ n| * |δ| / (k n * k₀ n)
        ≤ (M * (B₂ / (n : ℝ))) / (c₁ * (n : ℝ) * (c * (n : ℝ))) :=
          div_le_div₀ (by positivity) (mul_le_mul hκn hδ_le (abs_nonneg _) hM)
            (mul_pos (mul_pos hc₁ hn_pos) (mul_pos hc hn_pos))
            (mul_le_mul hk_ge hk₀_ge (mul_pos hc hn_pos).le hk_pos.le)
      _ = (M * B₂ / (c₁ * c)) / (n : ℝ) ^ 3 := by ring
      _ ≤ (M * B₂ / (c₁ * c)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) (by nlinarith)
  rw [show k n - (k₀ n + κ n / k₀ n) =
      (k n * Real.sin δ - κ n * Real.cos δ) / k n + (δ - Real.sin δ) +
        (κ n / k n) * (Real.cos δ - 1) + (κ n / k n - κ n / k₀ n) by
      dsimp only [δ]; field_simp [hk_pos.ne', hk₀_pos.ne']; ring]
  calc |(k n * Real.sin δ - κ n * Real.cos δ) / k n + (δ - Real.sin δ) +
        (κ n / k n) * (Real.cos δ - 1) + (κ n / k n - κ n / k₀ n)|
      ≤ |(k n * Real.sin δ - κ n * Real.cos δ) / k n| + |δ - Real.sin δ| +
          |(κ n / k n) * (Real.cos δ - 1)| + |κ n / k n - κ n / k₀ n| := by
        grw [abs_add_le, abs_add_le, abs_add_le]
    _ ≤ (C₀ / c₁) / (n : ℝ) ^ 2 + (B₂ ^ 3 / 6) / (n : ℝ) ^ 2 +
          (M * B₂ ^ 2 / (2 * c₁)) / (n : ℝ) ^ 2 + (M * B₂ / (c₁ * c)) / (n : ℝ) ^ 2 := by gcongr
    _ = C' / (n : ℝ) ^ 2 := by dsimp only [C']; ring

/-- **Sine trigonometric root inversion.** If `k n` stays within `1 / 4` of `n * π`, `κ` is
eventually bounded, and `|k n * Real.sin (k n) - κ n * Real.cos (k n)| ≤ C / n` eventually, then
`k n = n * π + κ n / (n * π) + O(n⁻²)`. -/
theorem trig_sin_root_inversion {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hclose : ∀ᶠ n in atTop, |k n - (n : ℝ) * Real.pi| ≤ 1 / 4)
    (heqn : ∀ᶠ n in atTop, |k n * Real.sin (k n) - κ n * Real.cos (k n)| ≤ C / (n : ℝ)) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |k n - ((n : ℝ) * Real.pi + κ n / ((n : ℝ) * Real.pi))| ≤ C' / (n : ℝ) ^ 2 := by
  refine trig_delta_inversion (k₀ := fun n : ℕ ↦ (n : ℝ) * Real.pi) (C := C) Real.pi_pos
    (Eventually.of_forall fun (n : ℕ) ↦ by rw [mul_comm]) hκ hclose (heqn.mono fun n hn ↦ ?_)
  have hsplit : k n = (k n - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi := by ring
  have hsin : Real.sin (k n) = (-1 : ℝ) ^ n * Real.sin (k n - (n : ℝ) * Real.pi) := by
    conv_lhs => rw [hsplit]; exact Real.sin_add_nat_mul_pi (k n - (n : ℝ) * Real.pi) n
  have hcos : Real.cos (k n) = (-1 : ℝ) ^ n * Real.cos (k n - (n : ℝ) * Real.pi) := by
    conv_lhs => rw [hsplit]; exact Real.cos_add_nat_mul_pi (k n - (n : ℝ) * Real.pi) n
  have hfac : k n * Real.sin (k n) - κ n * Real.cos (k n) =
      (-1 : ℝ) ^ n * (k n * Real.sin (k n - (n : ℝ) * Real.pi) -
        κ n * Real.cos (k n - (n : ℝ) * Real.pi)) := by rw [hsin, hcos]; ring
  rwa [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hn

/-- **Cosine trigonometric root inversion.** If `k n` stays within `1 / 4` of `(n + 1 / 2) * π`,
`κ` is eventually bounded, and `|k n * Real.cos (k n) + κ n * Real.sin (k n)| ≤ C / n`
eventually, then `k n = (n + 1 / 2) * π + κ n / ((n + 1 / 2) * π) + O(n⁻²)`. -/
theorem trig_cos_root_inversion {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hclose : ∀ᶠ n in atTop, |k n - ((n : ℝ) + 1 / 2) * Real.pi| ≤ 1 / 4)
    (heqn : ∀ᶠ n in atTop, |k n * Real.cos (k n) + κ n * Real.sin (k n)| ≤ C / (n : ℝ)) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |k n - (((n : ℝ) + 1 / 2) * Real.pi + κ n / (((n : ℝ) + 1 / 2) * Real.pi))| ≤
        C' / (n : ℝ) ^ 2 := by
  refine trig_delta_inversion (k₀ := fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi) (C := C)
    Real.pi_pos (Eventually.of_forall fun (n : ℕ) ↦ by
      rw [add_mul, mul_comm Real.pi (n : ℝ)]; linarith [Real.pi_pos]) hκ hclose
    (heqn.mono fun n hn ↦ ?_)
  set δ : ℝ := k n - ((n : ℝ) + 1 / 2) * Real.pi
  have hsplit : k n = (δ + Real.pi / 2) + (n : ℝ) * Real.pi := by dsimp only [δ]; ring
  have hcos : Real.cos (k n) = (-1 : ℝ) ^ n * (-Real.sin δ) := by
    conv_lhs => rw [hsplit]; rw [Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
  have hsin : Real.sin (k n) = (-1 : ℝ) ^ n * Real.cos δ := by
    conv_lhs => rw [hsplit]; rw [Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
  have hfac : k n * Real.cos (k n) + κ n * Real.sin (k n) =
      -((-1 : ℝ) ^ n * (k n * Real.sin δ - κ n * Real.cos δ)) := by rw [hcos, hsin]; ring
  rwa [hfac, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hn

private lemma trig_delta_inversion_of_alternating {k k₀ κ : ℕ → ℝ} {c C M : ℝ} (hc : 0 < c)
    (hk₀ : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ k₀ n) (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hclose : ∀ᶠ (n : ℕ) in atTop, |k n - k₀ n| ≤ 1 / 4)
    (heqn : ∀ᶠ (n : ℕ) in atTop, |k n * Real.sin (k n - k₀ n) - κ n| ≤ C / (n : ℝ)) :
    ∃ C' ≥ 0, ∀ᶠ (n : ℕ) in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ C' / (n : ℝ) ^ 2 := by
  have heqn1 : ∀ᶠ (n : ℕ) in atTop, |k n * Real.sin (k n - k₀ n) - κ n * 1| ≤ C / (n : ℝ) := by
    simpa only [mul_one] using heqn
  obtain ⟨B, _, hδ⟩ := trig_delta_bound hc hk₀ hκ (fun _ ↦ by norm_num) hclose heqn1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₁ N₁ le_rfl)
  refine trig_delta_inversion (C := max C 0 + M * B ^ 2 / 2) hc hk₀ hκ hclose ?_
  filter_upwards [heqn, hδ, hκ] with n hn ⟨hδn, _, _, hn1⟩ hκn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hdiff : k n * Real.sin (k n - k₀ n) - κ n * Real.cos (k n - k₀ n) =
      (k n * Real.sin (k n - k₀ n) - κ n) + κ n * (1 - Real.cos (k n - k₀ n)) := by ring
  have hrem : |κ n * (1 - Real.cos (k n - k₀ n))| ≤ (M * B ^ 2 / 2) / (n : ℝ) := by
    rw [abs_mul]
    calc |κ n| * |1 - Real.cos (k n - k₀ n)|
        ≤ M * ((k n - k₀ n) ^ 2 / 2) := mul_le_mul hκn (abs_one_sub_cos_le _) (abs_nonneg _) hM
      _ = M * (|k n - k₀ n| ^ 2 / 2) := by rw [sq_abs]
      _ ≤ M * ((B / (n : ℝ)) ^ 2 / 2) := by gcongr
      _ = (M * B ^ 2 / 2) / (n : ℝ) ^ 2 := by ring
      _ ≤ (M * B ^ 2 / 2) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos (by nlinarith)
  have hC_le : C / (n : ℝ) ≤ max C 0 / (n : ℝ) :=
    div_le_div_of_nonneg_right (le_max_left C 0) hn_pos.le
  calc |k n * Real.sin (k n - k₀ n) - κ n * Real.cos (k n - k₀ n)|
      ≤ |k n * Real.sin (k n - k₀ n) - κ n| + |κ n * (1 - Real.cos (k n - k₀ n))| := by
        rw [hdiff]; exact abs_add_le _ _
    _ ≤ max C 0 / (n : ℝ) + (M * B ^ 2 / 2) / (n : ℝ) := add_le_add (hn.trans hC_le) hrem
    _ = (max C 0 + M * B ^ 2 / 2) / (n : ℝ) := by ring

/-- **Alternating sine root inversion.** Companion to `ODE.trig_sin_root_inversion` where the
perturbation term uses `(-1)^n * (-κ n)` without a `Real.cos (k n)` factor. -/
theorem trig_sin_root_inversion_of_alternating {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hclose : ∀ᶠ n in atTop, |k n - (n : ℝ) * Real.pi| ≤ 1 / 4)
    (heqn : ∀ᶠ n in atTop, |k n * Real.sin (k n) + (-1 : ℝ) ^ n * (-κ n)| ≤ C / (n : ℝ)) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |k n - ((n : ℝ) * Real.pi + κ n / ((n : ℝ) * Real.pi))| ≤ C' / (n : ℝ) ^ 2 := by
  refine trig_delta_inversion_of_alternating (k₀ := fun n : ℕ ↦ (n : ℝ) * Real.pi) (C := C)
    Real.pi_pos (Eventually.of_forall fun (n : ℕ) ↦ by rw [mul_comm]) hκ hclose
    (heqn.mono fun n hn ↦ ?_)
  have hsplit : k n = (k n - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi := by ring
  have hsin : Real.sin (k n) = (-1 : ℝ) ^ n * Real.sin (k n - (n : ℝ) * Real.pi) := by
    conv_lhs => rw [hsplit]; exact Real.sin_add_nat_mul_pi (k n - (n : ℝ) * Real.pi) n
  have hfac : k n * Real.sin (k n) + (-1 : ℝ) ^ n * (-κ n) =
      (-1 : ℝ) ^ n * (k n * Real.sin (k n - (n : ℝ) * Real.pi) - κ n) := by rw [hsin]; ring
  rwa [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hn

/-- **Alternating cosine root inversion.** Companion to `ODE.trig_cos_root_inversion` where the
perturbation term uses `(-1)^n * κ n` without a `Real.sin (k n)` factor. -/
theorem trig_cos_root_inversion_of_alternating {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hclose : ∀ᶠ n in atTop, |k n - ((n : ℝ) + 1 / 2) * Real.pi| ≤ 1 / 4)
    (heqn : ∀ᶠ n in atTop, |k n * Real.cos (k n) + (-1 : ℝ) ^ n * κ n| ≤ C / (n : ℝ)) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |k n - (((n : ℝ) + 1 / 2) * Real.pi + κ n / (((n : ℝ) + 1 / 2) * Real.pi))| ≤
        C' / (n : ℝ) ^ 2 := by
  refine trig_delta_inversion_of_alternating
    (k₀ := fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi) (C := C) Real.pi_pos
    (Eventually.of_forall fun (n : ℕ) ↦ by
      rw [add_mul, mul_comm Real.pi (n : ℝ)]; linarith [Real.pi_pos]) hκ hclose
    (heqn.mono fun n hn ↦ ?_)
  set δ : ℝ := k n - ((n : ℝ) + 1 / 2) * Real.pi
  have hcos : Real.cos (k n) = (-1 : ℝ) ^ n * (-Real.sin δ) := by
    rw [show k n = (δ + Real.pi / 2) + (n : ℝ) * Real.pi by dsimp only [δ]; ring,
      Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
  have hfac : k n * Real.cos (k n) + (-1 : ℝ) ^ n * κ n =
      -((-1 : ℝ) ^ n * (k n * Real.sin δ - κ n)) := by rw [hcos]; ring
  rwa [hfac, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hn

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma sin_neg_one_pow_mul (n : ℕ) (x : ℝ) :
    Real.sin ((-1 : ℝ) ^ n * x) = (-1 : ℝ) ^ n * Real.sin x := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [h]

private lemma cos_neg_one_pow_mul (n : ℕ) (x : ℝ) :
    Real.cos ((-1 : ℝ) ^ n * x) = Real.cos x := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [h]

private lemma abs_sin_sub_cos_rem_le {r s : ℝ} (hr : 3 ≤ r) (hs : s ^ 2 = 1) :
    |r * Real.sin (1 / r) - Real.cos (1 / r) + s * (1 / r) * Real.sin (1 / r)| ≤ 2 / r := by
  have hr_pos : 0 < r := by linarith
  set t : ℝ := 1 / r; have ht_pos : 0 < t := one_div_pos.2 hr_pos
  have ht_le : t ≤ 1 / 3 := by dsimp only [t]; rw [div_le_iff₀ hr_pos]; linarith
  have hrt : r * t = 1 := by dsimp only [t]; field_simp [hr_pos.ne']
  have h1 : |r * Real.sin t - Real.cos t| ≤ r * (t ^ 3 / 6) + t ^ 2 / 2 := by
    rw [show r * Real.sin t - Real.cos t = r * (Real.sin t - t) + (1 - Real.cos t) by
      rw [mul_sub, hrt]; ring]
    calc |r * (Real.sin t - t) + (1 - Real.cos t)|
        ≤ |r * (Real.sin t - t)| + |1 - Real.cos t| := abs_add_le _ _
      _ ≤ r * (t ^ 3 / 6) + t ^ 2 / 2 := by
          rw [abs_mul, abs_of_pos hr_pos, abs_sub_comm]
          exact add_le_add (mul_le_mul_of_nonneg_left ((Real.abs_sub_sin_le t).trans_eq
            (by rw [abs_of_pos ht_pos])) hr_pos.le) (abs_one_sub_cos_le t)
  have h2 : |s * t * Real.sin t| ≤ t ^ 2 := by
    have habs_s : |s| = 1 :=
      (sq_eq_one_iff.1 (by simpa [sq_abs] using hs)).resolve_right (by linarith [abs_nonneg s])
    rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_pos ht_pos]
    exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs ht_pos.le).trans_eq
      (by rw [abs_of_pos ht_pos, sq])
  calc |r * Real.sin t - Real.cos t + s * t * Real.sin t|
      ≤ |r * Real.sin t - Real.cos t| + |s * t * Real.sin t| := abs_add_le _ _
    _ ≤ r * (t ^ 3 / 6) + t ^ 2 / 2 + t ^ 2 := add_le_add h1 h2
    _ = (r * t) * (t ^ 2 / 6) + 3 / 2 * t ^ 2 := by ring
    _ = 5 / 3 * t ^ 2 := by rw [hrt]; ring
    _ ≤ 5 / 3 * ((1 / 3) * t) := by
        nlinarith [show t ^ 2 ≤ (1 / 3) * t from
          (sq t).symm ▸ mul_le_mul_of_nonneg_right ht_le ht_pos.le]
    _ = (5 / 9) / r := by dsimp only [t]; ring
    _ ≤ 2 / r := div_le_div_of_nonneg_right (by norm_num) hr_pos.le

private lemma not_trig_contradiction {f : ℕ → ℝ} (N : ℕ) {C' : ℝ}
    (hf_pos : ∀ n ≥ 1, 0 < f n) (hf_le : ∀ n ≥ 1, f n ≤ 2 * (n : ℝ) * Real.pi)
    (hbad : ∀ m ≥ N, 2 / f (2 * m + 1) ≤ C' / ((2 * m + 1 : ℕ) : ℝ) ^ 2) : False := by
  let m : ℕ := max N (Nat.ceil (max 0 C' * Real.pi + 1)); let n : ℕ := 2 * m + 1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hbound := hbad m (le_max_left _ _)
  rw [div_le_div_iff₀ (hf_pos n hn1) (sq_pos_of_pos hn_pos)] at hbound
  have hC'0 : 0 ≤ max 0 C' := le_max_left 0 C'; have hf_p : 0 ≤ f n := (hf_pos n hn1).le
  have h1 : (n : ℝ) ≤ max 0 C' * Real.pi := by
    have hlin : 2 * (n : ℝ) ^ 2 ≤ 2 * (max 0 C' * Real.pi) * (n : ℝ) :=
      hbound.trans (by nlinarith [hf_le n hn1, le_max_right 0 C'])
    nlinarith
  have hm_ge : max 0 C' * Real.pi + 1 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hm_le : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  linarith

/-- Sharpness counterexample (sine case): including both `(-1)^n` and `Real.cos (k n)` on the
second term breaks `trig_sin_root_inversion`, as shown by `κ n = 1` and
`k n = n * π + (-1)^n / (n * π)`. -/
theorem not_trig_sin_root_inversion_alternating_cos :
    ¬ ∀ (k κ : ℕ → ℝ) (C M : ℝ),
      (∀ᶠ n in atTop, |κ n| ≤ M) →
      (∀ᶠ n in atTop, |k n - (n : ℝ) * Real.pi| ≤ 1 / 4) →
      (∀ᶠ n in atTop, |k n * Real.sin (k n) + (-1 : ℝ) ^ n * (-κ n) * Real.cos (k n)| ≤
        C / (n : ℝ)) →
      ∃ C' ≥ 0, ∀ᶠ n in atTop,
        |k n - ((n : ℝ) * Real.pi + κ n / ((n : ℝ) * Real.pi))| ≤ C' / (n : ℝ) ^ 2 := by
  intro h
  let k : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.pi + (-1 : ℝ) ^ n / ((n : ℝ) * Real.pi)
  let κ : ℕ → ℝ := fun _ ↦ 1
  have hκ : ∀ᶠ n in atTop, |κ n| ≤ (1 : ℝ) := Eventually.of_forall fun _ ↦ by simp [κ]
  have hclose : ∀ᶠ n in atTop, |k n - (n : ℝ) * Real.pi| ≤ 1 / 4 := by
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.2 hn
    have hnπ : (0 : ℝ) < n * Real.pi := mul_pos (by linarith) Real.pi_pos
    simp only [k, add_sub_cancel_left, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hnπ]
    rw [div_le_div_iff₀ hnπ (by norm_num : (0 : ℝ) < 4)]; nlinarith [Real.two_le_pi]
  have heqn : ∀ᶠ n in atTop,
      |k n * Real.sin (k n) + (-1 : ℝ) ^ n * (-κ n) * Real.cos (k n)| ≤ 1 / (n : ℝ) := by
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.2 hn; have hn_pos : (0 : ℝ) < n := by linarith
    have hr : 3 ≤ (n : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
    have hsq := neg_one_pow_sq n; set t : ℝ := 1 / ((n : ℝ) * Real.pi)
    have hsplit : k n = (-1 : ℝ) ^ n * t + (n : ℝ) * Real.pi := by dsimp only [k, t]; ring
    have hsin : Real.sin (k n) = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.sin t) := by
      conv_lhs => rw [hsplit]; rw [Real.sin_add_nat_mul_pi, sin_neg_one_pow_mul]
    have hcos : Real.cos (k n) = (-1 : ℝ) ^ n * Real.cos t := by
      conv_lhs => rw [hsplit]; rw [Real.cos_add_nat_mul_pi, cos_neg_one_pow_mul]
    rw [show k n * Real.sin (k n) + (-1 : ℝ) ^ n * (-κ n) * Real.cos (k n) =
        (n : ℝ) * Real.pi * Real.sin t - Real.cos t + (-1 : ℝ) ^ n * t * Real.sin t by
      rw [hsin, hcos]; dsimp only [k, κ, t]
      calc ((n : ℝ) * Real.pi + (-1 : ℝ) ^ n / ((n : ℝ) * Real.pi)) *
              ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.sin (1 / ((n : ℝ) * Real.pi)))) +
            (-1 : ℝ) ^ n * -1 * ((-1 : ℝ) ^ n * Real.cos (1 / ((n : ℝ) * Real.pi)))
          = ((-1 : ℝ) ^ n) ^ 2 * ((n : ℝ) * Real.pi * Real.sin (1 / ((n : ℝ) * Real.pi)) -
              Real.cos (1 / ((n : ℝ) * Real.pi)) +
              (-1 : ℝ) ^ n * (1 / ((n : ℝ) * Real.pi)) * Real.sin (1 / ((n : ℝ) * Real.pi))) := by
            ring
        _ = _ := by rw [hsq, one_mul]]
    exact (abs_sin_sub_cos_rem_le hr hsq).trans
      ((div_le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) * Real.pi) hn_pos).2
        (by nlinarith [Real.two_le_pi]))
  obtain ⟨C', _, hbad⟩ := h k κ 1 1 hκ hclose heqn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbad
  refine not_trig_contradiction (C' := C') N (f := fun n ↦ (n : ℝ) * Real.pi)
    (fun n hn ↦ mul_pos (by exact_mod_cast hn) Real.pi_pos)
    (fun n _ ↦ by nlinarith [Real.pi_pos]) fun m hm ↦ ?_
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  have hbound := hN (2 * m + 1) (by omega)
  have hdiff : |k (2 * m + 1) -
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi + κ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * Real.pi))| =
      2 / (((2 * m + 1 : ℕ) : ℝ) * Real.pi) := by
    simp only [k, κ, hodd]
    rw [show ((2 * m + 1 : ℕ) : ℝ) * Real.pi + -1 / (((2 * m + 1 : ℕ) : ℝ) * Real.pi) -
        (((2 * m + 1 : ℕ) : ℝ) * Real.pi + 1 / (((2 * m + 1 : ℕ) : ℝ) * Real.pi)) =
        -(2 / (((2 * m + 1 : ℕ) : ℝ) * Real.pi)) by ring, abs_neg, abs_of_pos (by positivity)]
  rwa [hdiff] at hbound

/-- Sharpness counterexample (cosine case): including both `(-1)^n` and `Real.sin (k n)` on the
second term breaks `trig_cos_root_inversion`, as shown by `κ n = 1` and
`k n = (n + 1 / 2) * π + (-1)^n / ((n + 1 / 2) * π)`. -/
theorem not_trig_cos_root_inversion_alternating_sin :
    ¬ ∀ (k κ : ℕ → ℝ) (C M : ℝ),
      (∀ᶠ n in atTop, |κ n| ≤ M) →
      (∀ᶠ n in atTop, |k n - ((n : ℝ) + 1 / 2) * Real.pi| ≤ 1 / 4) →
      (∀ᶠ n in atTop, |k n * Real.cos (k n) + (-1 : ℝ) ^ n * κ n * Real.sin (k n)| ≤
        C / (n : ℝ)) →
      ∃ C' ≥ 0, ∀ᶠ n in atTop,
        |k n - (((n : ℝ) + 1 / 2) * Real.pi + κ n / (((n : ℝ) + 1 / 2) * Real.pi))| ≤
          C' / (n : ℝ) ^ 2 := by
  intro h
  let k₀ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) * Real.pi
  let k : ℕ → ℝ := fun n ↦ k₀ n + (-1 : ℝ) ^ n / k₀ n
  let κ : ℕ → ℝ := fun _ ↦ 1
  have hκ : ∀ᶠ n in atTop, |κ n| ≤ (1 : ℝ) := Eventually.of_forall fun _ ↦ by simp [κ]
  have hclose : ∀ᶠ n in atTop, |k n - k₀ n| ≤ 1 / 4 := by
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hk₀_pos : 0 < k₀ n := by dsimp only [k₀]; positivity
    simp only [k, add_sub_cancel_left, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hk₀_pos]
    rw [div_le_div_iff₀ hk₀_pos (by norm_num : (0 : ℝ) < 4)]
    dsimp only [k₀]; nlinarith [Real.two_le_pi]
  have heqn : ∀ᶠ n in atTop,
      |k n * Real.cos (k n) + (-1 : ℝ) ^ n * κ n * Real.sin (k n)| ≤ 1 / (n : ℝ) := by
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hr : 3 ≤ k₀ n := by dsimp only [k₀]; nlinarith [Real.two_le_pi]
    have hsq := neg_one_pow_sq n; set t : ℝ := 1 / k₀ n
    have hsplit : k n = ((-1 : ℝ) ^ n * t + Real.pi / 2) + (n : ℝ) * Real.pi := by
      dsimp only [k, k₀, t]; ring
    have hcos : Real.cos (k n) = (-1 : ℝ) ^ n * (-((-1 : ℝ) ^ n * Real.sin t)) := by
      conv_lhs => rw [hsplit]
      rw [Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two, sin_neg_one_pow_mul]
    have hsin : Real.sin (k n) = (-1 : ℝ) ^ n * Real.cos t := by
      conv_lhs => rw [hsplit]
      rw [Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two, cos_neg_one_pow_mul]
    rw [show k n * Real.cos (k n) + (-1 : ℝ) ^ n * κ n * Real.sin (k n) =
        -(k₀ n * Real.sin t - Real.cos t + (-1 : ℝ) ^ n * t * Real.sin t) by
      rw [hcos, hsin]; dsimp only [k, κ, t]
      calc (k₀ n + (-1 : ℝ) ^ n / k₀ n) * ((-1 : ℝ) ^ n * -((-1 : ℝ) ^ n * Real.sin (1 / k₀ n))) +
            (-1 : ℝ) ^ n * 1 * ((-1 : ℝ) ^ n * Real.cos (1 / k₀ n))
          = -(((-1 : ℝ) ^ n) ^ 2 * (k₀ n * Real.sin (1 / k₀ n) - Real.cos (1 / k₀ n) +
              (-1 : ℝ) ^ n * (1 / k₀ n) * Real.sin (1 / k₀ n))) := by ring
        _ = _ := by rw [hsq, one_mul]]
    rw [abs_neg]
    exact (abs_sin_sub_cos_rem_le hr hsq).trans
      ((div_le_div_iff₀ (by linarith : 0 < k₀ n) hn_pos).2
        (by dsimp only [k₀]; nlinarith [Real.two_le_pi]))
  obtain ⟨C', _, hbad⟩ := h k κ 1 1 hκ hclose heqn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbad
  refine not_trig_contradiction (C' := C') N (f := k₀)
    (fun n _ ↦ by dsimp only [k₀]; positivity)
    (fun n hn ↦ by
      dsimp only [k₀]; nlinarith [Real.pi_pos, show (1 : ℝ) ≤ n from Nat.one_le_cast.2 hn])
    fun m hm ↦ ?_
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  have hbound := hN (2 * m + 1) (by omega)
  have hk₀_pos : 0 < k₀ (2 * m + 1) := by dsimp only [k₀]; positivity
  have hdiff : |k (2 * m + 1) - (k₀ (2 * m + 1) + κ (2 * m + 1) / k₀ (2 * m + 1))| =
      2 / k₀ (2 * m + 1) := by
    simp only [k, κ, hodd]
    rw [show k₀ (2 * m + 1) + -1 / k₀ (2 * m + 1) - (k₀ (2 * m + 1) + 1 / k₀ (2 * m + 1)) =
        -(2 / k₀ (2 * m + 1)) by ring, abs_neg, abs_of_pos (by positivity)]
  rwa [hdiff] at hbound

private lemma sturmRoot_lower_bound {k k₀ κ : ℕ → ℝ} {c C M : ℝ} (hc : 0 < c)
    (hk₀ : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ k₀ n)
    (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ (n : ℕ) in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ C / (n : ℝ) ^ 2) :
    ∀ᶠ (n : ℕ) in atTop, 1 ≤ (n : ℝ) ∧ c * (n : ℝ) ≤ k₀ n ∧ (c / 2) * (n : ℝ) ≤ k n := by
  set C₀ : ℝ := max C 0
  set N_cut : ℕ := Nat.ceil (max 1 (max (2 * M / c ^ 2) (2 * C₀ / c) * 2))
  filter_upwards [hk₀, hκ, hk, eventually_ge_atTop N_cut] with n hk₀n hκn hkn hn_cut
  have hceil : max 1 (max (2 * M / c ^ 2) (2 * C₀ / c) * 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hn_cut)
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hceil
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hk₀_pos : 0 < k₀ n := (mul_pos hc hn_pos).trans_le hk₀n
  have hbig := (le_max_right _ _).trans hceil
  have hterm1 : |κ n| / k₀ n ≤ k₀ n / 4 := by
    have h1a := (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le_two).trans hbig
    have h1 : (4 * M) / c ^ 2 ≤ (n : ℝ) := by
      linarith [show (4 * M) / c ^ 2 = 2 * M / c ^ 2 * 2 by ring]
    have h2 : 4 * M ≤ c ^ 2 * (n : ℝ) := by
      simpa [mul_comm (n : ℝ) (c ^ 2)] using (div_le_iff₀ (sq_pos_of_pos hc)).1 h1
    have hsq : c ^ 2 * (n : ℝ) ^ 2 ≤ (k₀ n) ^ 2 := by
      calc c ^ 2 * (n : ℝ) ^ 2 = (c * (n : ℝ)) ^ 2 := by ring
        _ ≤ (k₀ n) ^ 2 := by gcongr
    exact (div_le_iff₀ hk₀_pos).2 (by nlinarith [hn1])
  have hterm2 : C₀ / (n : ℝ) ^ 2 ≤ k₀ n / 4 := by
    have h1a := (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le_two).trans hbig
    have h1 : (4 * C₀) / c ≤ (n : ℝ) := by
      linarith [show (4 * C₀) / c = 2 * C₀ / c * 2 by ring]
    have h2 : 4 * C₀ ≤ c * (n : ℝ) := by
      simpa [mul_comm (n : ℝ) c] using (div_le_iff₀ hc).1 h1
    have h3 : 4 * C₀ ≤ k₀ n * (n : ℝ) ^ 2 :=
      h2.trans (hk₀n.trans ((mul_one (k₀ n)).symm.trans_le (by gcongr; nlinarith)))
    exact (div_le_iff₀ (sq_pos_of_pos hn_pos)).2 (by linarith)
  have hlow : k₀ n + κ n / k₀ n - C₀ / (n : ℝ) ^ 2 ≤ k n := by
    linarith [(abs_le.1 (hkn.trans (div_le_div_of_nonneg_right (le_max_left C 0)
      (sq_nonneg (n : ℝ))))).1]
  have hneg : -(k₀ n / 4) ≤ κ n / k₀ n := by
    rw [neg_le]; exact (neg_le_abs _).trans ((by rw [abs_div, abs_of_pos hk₀_pos] :
      |κ n / k₀ n| = |κ n| / k₀ n).le.trans hterm1)
  exact ⟨hn1, hk₀n, by linarith⟩

/-- **Reciprocal Sturm root asymptotic expansion.** If `k₀ n ≥ c * n` (`c > 0`), `κ` is
eventually bounded, and `k n = k₀ n + κ n / k₀ n + O(n⁻²)`, then
`1 / k n = 1 / k₀ n - κ n / (k₀ n) ^ 3 + O(n⁻⁴)`. -/
theorem inv_sturmRoot_asymp {k k₀ κ : ℕ → ℝ} {c C M : ℝ} (hc : 0 < c)
    (hk₀ : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ k₀ n)
    (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ (n : ℕ) in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ C / (n : ℝ) ^ 2) :
    ∃ C' ≥ 0, ∀ᶠ (n : ℕ) in atTop,
      |1 / k n - (1 / k₀ n - κ n / (k₀ n) ^ 3)| ≤ C' / (n : ℝ) ^ 4 := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₁ N₁ le_rfl)
  set C₀ : ℝ := max C 0; set c₁ : ℝ := c / 2; have hc₁ : 0 < c₁ := half_pos hc
  set C' : ℝ := 2 * M ^ 2 / c ^ 5 + C₀ / (c₁ * c) + C₀ * M / (c₁ * c ^ 3)
  refine ⟨C', by positivity, ?_⟩
  filter_upwards [sturmRoot_lower_bound hc hk₀ hκ hk, hκ, hk] with n ⟨hn1, hk₀n, hk_ge⟩ hκn hkn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hk_pos : 0 < k n := (mul_pos hc₁ hn_pos).trans_le hk_ge
  have hk₀_pos : 0 < k₀ n := (mul_pos hc hn_pos).trans_le hk₀n
  set ε : ℝ := k n - (k₀ n + κ n / k₀ n)
  have hε : |ε| ≤ C₀ / (n : ℝ) ^ 2 :=
    hkn.trans (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  have hid : 1 / k n - (1 / k₀ n - κ n / (k₀ n) ^ 3) =
      (κ n) ^ 2 / (k n * (k₀ n) ^ 4) - ε / (k n * k₀ n) + ε * κ n / (k n * (k₀ n) ^ 3) := by
    have hk_eq : k n = k₀ n + κ n / k₀ n + ε := by dsimp only [ε]; ring
    field_simp [hk_pos.ne', hk₀_pos.ne']; rw [hk_eq]; field_simp [hk₀_pos.ne']; ring
  have hb1 : |(κ n) ^ 2 / (k n * (k₀ n) ^ 4)| ≤ (2 * M ^ 2 / c ^ 5) / (n : ℝ) ^ 4 := by
    rw [abs_div, abs_pow, abs_of_pos (mul_pos hk_pos (pow_pos hk₀_pos 4))]
    calc |κ n| ^ 2 / (k n * (k₀ n) ^ 4)
        ≤ M ^ 2 / (c₁ * (n : ℝ) * (c * (n : ℝ)) ^ 4) :=
          div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hκn 2)
            (mul_pos (mul_pos hc₁ hn_pos) (pow_pos (mul_pos hc hn_pos) 4))
            (mul_le_mul hk_ge (pow_le_pow_left₀ (mul_pos hc hn_pos).le hk₀n 4)
              (by positivity) hk_pos.le)
      _ = (2 * M ^ 2 / c ^ 5) / (n : ℝ) ^ 5 := by dsimp only [c₁]; ring
      _ ≤ (2 * M ^ 2 / c ^ 5) / (n : ℝ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hn_pos 4)
            (pow_le_pow_right₀ hn1 (by norm_num))
  have hb2 : |ε / (k n * k₀ n)| ≤ (C₀ / (c₁ * c)) / (n : ℝ) ^ 4 := by
    rw [abs_div, abs_of_pos (mul_pos hk_pos hk₀_pos)]
    exact (div_le_div₀ (by positivity) hε (mul_pos (mul_pos hc₁ hn_pos) (mul_pos hc hn_pos))
      (mul_le_mul hk_ge hk₀n (mul_pos hc hn_pos).le hk_pos.le)).trans_eq (by ring)
  have hb3 : |ε * κ n / (k n * (k₀ n) ^ 3)| ≤ (C₀ * M / (c₁ * c ^ 3)) / (n : ℝ) ^ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hk_pos (pow_pos hk₀_pos 3))]
    calc |ε| * |κ n| / (k n * (k₀ n) ^ 3)
        ≤ ((C₀ / (n : ℝ) ^ 2) * M) / (c₁ * (n : ℝ) * (c * (n : ℝ)) ^ 3) :=
          div_le_div₀ (by positivity) (mul_le_mul hε hκn (abs_nonneg _) (by positivity))
            (mul_pos (mul_pos hc₁ hn_pos) (pow_pos (mul_pos hc hn_pos) 3))
            (mul_le_mul hk_ge (pow_le_pow_left₀ (mul_pos hc hn_pos).le hk₀n 3)
              (by positivity) hk_pos.le)
      _ = (C₀ * M / (c₁ * c ^ 3)) / (n : ℝ) ^ 6 := by ring
      _ ≤ (C₀ * M / (c₁ * c ^ 3)) / (n : ℝ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hn_pos 4)
            (pow_le_pow_right₀ hn1 (by norm_num))
  rw [hid]
  calc |(κ n) ^ 2 / (k n * (k₀ n) ^ 4) - ε / (k n * k₀ n) + ε * κ n / (k n * (k₀ n) ^ 3)|
      ≤ |(κ n) ^ 2 / (k n * (k₀ n) ^ 4)| + |ε / (k n * k₀ n)| +
          |ε * κ n / (k n * (k₀ n) ^ 3)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (2 * M ^ 2 / c ^ 5) / (n : ℝ) ^ 4 + (C₀ / (c₁ * c)) / (n : ℝ) ^ 4 +
          (C₀ * M / (c₁ * c ^ 3)) / (n : ℝ) ^ 4 := by gcongr
    _ = C' / (n : ℝ) ^ 4 := by dsimp only [C']; ring

/-- **Reciprocal-square Sturm root asymptotic expansion.** If `k₀ n ≥ c * n` (`c > 0`), `κ` is
eventually bounded, and `k n = k₀ n + κ n / k₀ n + O(n⁻²)`, then
`1 / (k n) ^ 2 = 1 / (k₀ n) ^ 2 + O(n⁻⁴)`. -/
theorem inv_sq_sturmRoot_asymp {k k₀ κ : ℕ → ℝ} {c C M : ℝ} (hc : 0 < c)
    (hk₀ : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ k₀ n)
    (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ (n : ℕ) in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ C / (n : ℝ) ^ 2) :
    ∃ C' ≥ 0, ∀ᶠ (n : ℕ) in atTop,
      |1 / (k n) ^ 2 - 1 / (k₀ n) ^ 2| ≤ C' / (n : ℝ) ^ 4 := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₁ N₁ le_rfl)
  set C₀ : ℝ := max C 0; set c₁ : ℝ := c / 2
  have hC₀ : 0 ≤ C₀ := le_max_right C 0; have hc₁ : 0 < c₁ := half_pos hc
  set B : ℝ := M / c + C₀; set C' : ℝ := B * (1 / (c₁ ^ 2 * c) + 1 / (c₁ * c ^ 2))
  refine ⟨C', by positivity, ?_⟩
  filter_upwards [sturmRoot_lower_bound hc hk₀ hκ hk, hκ, hk] with n ⟨hn1, hk₀n, hk_ge⟩ hκn hkn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hk_pos : 0 < k n := (mul_pos hc₁ hn_pos).trans_le hk_ge
  have hk₀_pos : 0 < k₀ n := (mul_pos hc hn_pos).trans_le hk₀n
  have hdiff_k : |k₀ n - k n| ≤ B / (n : ℝ) := by
    have hC_le : C / (n : ℝ) ^ 2 ≤ C₀ / (n : ℝ) :=
      (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hC₀ hn_pos (by nlinarith))
    have hκ_le : |κ n / k₀ n| ≤ (M / c) / (n : ℝ) := by
      rw [abs_div, abs_of_pos hk₀_pos]
      exact (div_le_div₀ hM hκn (mul_pos hc hn_pos) hk₀n).trans_eq (by ring)
    rw [abs_sub_comm]
    calc |k n - k₀ n| = |(k n - (k₀ n + κ n / k₀ n)) + κ n / k₀ n| := by ring_nf
      _ ≤ C₀ / (n : ℝ) + (M / c) / (n : ℝ) :=
          (abs_add_le _ _).trans (add_le_add (hkn.trans hC_le) hκ_le)
      _ = B / (n : ℝ) := by dsimp only [B]; ring
  have hfac : |1 / ((k n) ^ 2 * k₀ n) + 1 / (k n * (k₀ n) ^ 2)| ≤
      (1 / (c₁ ^ 2 * c) + 1 / (c₁ * c ^ 2)) / (n : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have h_a : 1 / ((k n) ^ 2 * k₀ n) ≤ (1 / (c₁ ^ 2 * c)) / (n : ℝ) ^ 3 :=
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul (pow_le_pow_left₀
        (mul_pos hc₁ hn_pos).le hk_ge 2) hk₀n (mul_pos hc hn_pos).le (by positivity))).trans_eq
        (by ring)
    have h_b : 1 / (k n * (k₀ n) ^ 2) ≤ (1 / (c₁ * c ^ 2)) / (n : ℝ) ^ 3 :=
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul hk_ge (pow_le_pow_left₀
        (mul_pos hc hn_pos).le hk₀n 2) (by positivity) hk_pos.le)).trans_eq (by ring)
    calc 1 / ((k n) ^ 2 * k₀ n) + 1 / (k n * (k₀ n) ^ 2)
        ≤ (1 / (c₁ ^ 2 * c)) / (n : ℝ) ^ 3 + (1 / (c₁ * c ^ 2)) / (n : ℝ) ^ 3 := add_le_add h_a h_b
      _ = (1 / (c₁ ^ 2 * c) + 1 / (c₁ * c ^ 2)) / (n : ℝ) ^ 3 := by ring
  rw [show 1 / (k n) ^ 2 - 1 / (k₀ n) ^ 2 =
      (k₀ n - k n) * (1 / ((k n) ^ 2 * k₀ n) + 1 / (k n * (k₀ n) ^ 2)) by
      field_simp [hk_pos.ne', hk₀_pos.ne']; ring, abs_mul]
  calc |k₀ n - k n| * |1 / ((k n) ^ 2 * k₀ n) + 1 / (k n * (k₀ n) ^ 2)|
      ≤ (B / (n : ℝ)) * ((1 / (c₁ ^ 2 * c) + 1 / (c₁ * c ^ 2)) / (n : ℝ) ^ 3) :=
        mul_le_mul hdiff_k hfac (abs_nonneg _) (by positivity)
    _ = C' / (n : ℝ) ^ 4 := by dsimp only [C']; ring

/-- Reciprocal root expansion specialized to `k₀ n = n * π`. -/
theorem inv_sturmRoot_asymp_mul_pi {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ n in atTop, |k n - ((n : ℝ) * Real.pi + κ n / ((n : ℝ) * Real.pi))| ≤
      C / (n : ℝ) ^ 2) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |1 / k n - (1 / ((n : ℝ) * Real.pi) - κ n / ((n : ℝ) * Real.pi) ^ 3)| ≤
        C' / (n : ℝ) ^ 4 :=
  inv_sturmRoot_asymp (k₀ := fun n : ℕ ↦ (n : ℝ) * Real.pi) Real.pi_pos
    (Eventually.of_forall fun (n : ℕ) ↦ by rw [mul_comm]) hκ hk

/-- Reciprocal root expansion specialized to `k₀ n = (n + 1 / 2) * π`. -/
theorem inv_sturmRoot_asymp_add_half_mul_pi {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ n in atTop,
      |k n - (((n : ℝ) + 1 / 2) * Real.pi + κ n / (((n : ℝ) + 1 / 2) * Real.pi))| ≤
        C / (n : ℝ) ^ 2) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |1 / k n - (1 / (((n : ℝ) + 1 / 2) * Real.pi) -
        κ n / (((n : ℝ) + 1 / 2) * Real.pi) ^ 3)| ≤ C' / (n : ℝ) ^ 4 :=
  inv_sturmRoot_asymp (k₀ := fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi) Real.pi_pos
    (Eventually.of_forall fun (n : ℕ) ↦ by
      rw [add_mul, mul_comm Real.pi (n : ℝ)]; linarith [Real.pi_pos]) hκ hk

/-- Reciprocal-square root expansion specialized to `k₀ n = n * π`. -/
theorem inv_sq_sturmRoot_asymp_mul_pi {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ n in atTop, |k n - ((n : ℝ) * Real.pi + κ n / ((n : ℝ) * Real.pi))| ≤
      C / (n : ℝ) ^ 2) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |1 / (k n) ^ 2 - 1 / ((n : ℝ) * Real.pi) ^ 2| ≤ C' / (n : ℝ) ^ 4 :=
  inv_sq_sturmRoot_asymp (k₀ := fun n : ℕ ↦ (n : ℝ) * Real.pi) Real.pi_pos
    (Eventually.of_forall fun (n : ℕ) ↦ by rw [mul_comm]) hκ hk

/-- Reciprocal-square root expansion specialized to `k₀ n = (n + 1 / 2) * π`. -/
theorem inv_sq_sturmRoot_asymp_add_half_mul_pi {k κ : ℕ → ℝ} {C M : ℝ}
    (hκ : ∀ᶠ n in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ n in atTop,
      |k n - (((n : ℝ) + 1 / 2) * Real.pi + κ n / (((n : ℝ) + 1 / 2) * Real.pi))| ≤
        C / (n : ℝ) ^ 2) :
    ∃ C' ≥ 0, ∀ᶠ n in atTop,
      |1 / (k n) ^ 2 - 1 / (((n : ℝ) + 1 / 2) * Real.pi) ^ 2| ≤ C' / (n : ℝ) ^ 4 :=
  inv_sq_sturmRoot_asymp (k₀ := fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi) Real.pi_pos
    (Eventually.of_forall fun (n : ℕ) ↦ by
      rw [add_mul, mul_comm Real.pi (n : ℝ)]; linarith [Real.pi_pos]) hκ hk

end TrigRootInversion

/-! ### Nodal Zero Counting and Uniform Asymptotics on `(0, 1)` -/

section NodalZeroAsymptotics

private lemma half_le_cos_of_abs_le_pi_div_three {θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos θ := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ
  rwa [Real.cos_abs, Real.cos_pi_div_three] at hcos

private lemma existsUnique_zero_of_hasDerivWithinAt {u u' : ℝ → ℝ} {a b s : ℝ}
    (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x)
    (hs : s = 1 ∨ s = -1) (ha_pos : 0 < s * u a) (hb_neg : s * u b < 0)
    (hder_neg : ∀ x ∈ Ioo a b, s * u' x < 0) :
    ∃! x ∈ Ioo a b, u x = 0 := by
  let v : ℝ → ℝ := fun x ↦ s * u x
  have hv_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt v (s * u' x) (Icc a b) x := fun x hx ↦
    ((hderiv x ⟨ha0.trans hx.1, hx.2.trans hb1⟩).mono (Icc_subset_Icc ha0 hb1)).const_mul s
  have hv_cont : ContinuousOn v (Icc a b) := fun x hx ↦ (hv_deriv x hx).continuousWithinAt
  have hv_anti : StrictAntiOn v (Icc a b) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hv_cont
      (fun x hx ↦ (hv_deriv x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ hder_neg x (by simpa [interior_Icc] using hx))
  obtain ⟨x, hx_mem, hvx⟩ := intermediate_value_Icc' hab.le hv_cont ⟨hb_neg.le, ha_pos.le⟩
  have hx_ioo : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx_mem.1 (fun h ↦ by rw [← h] at hvx; linarith),
    lt_of_le_of_ne hx_mem.2 (fun h ↦ by rw [h] at hvx; linarith)⟩
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨x, ⟨hx_ioo, (mul_eq_zero.1 hvx).resolve_left hs_ne⟩, fun y ⟨hy_ioo, huy⟩ ↦ ?_⟩
  have hvy : v y = 0 := by dsimp only [v]; rw [huy, mul_zero]
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · exact absurd (hv_anti (Ioo_subset_Icc_self hy_ioo) hx_mem hyx) (by linarith)
  · rfl
  · exact absurd (hv_anti hx_mem (Ioo_subset_Icc_self hy_ioo) hxy) (by linarith)

private lemma pos_on_Ioc_of_zero_of_deriv_pos {u u' : ℝ → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hu0 : u 0 = 0)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x)
    (hder_pos : ∀ x ∈ Ioo 0 c, 0 < u' x) :
    ∀ x ∈ Ioc 0 c, 0 < u x := by
  have hsub : Icc (0 : ℝ) c ⊆ Icc 0 1 := Icc_subset_Icc_right hc1
  have hmono : StrictMonoOn u (Icc 0 c) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 c)
    (fun x hx ↦ ((hderiv x (hsub hx)).mono hsub).continuousWithinAt)
    (fun x hx ↦ (hderiv x (hsub (interior_subset hx))).mono (interior_subset.trans hsub))
    (fun x hx ↦ hder_pos x (by simpa [interior_Icc] using hx))
  intro x hx
  simpa [hu0] using hmono ⟨le_rfl, hc0.le⟩ (Ioc_subset_Icc_self hx) hx.1

private lemma nodalZeros_of_isolated_intervals {n : ℕ} (hn : 1 ≤ n) {u : ℝ → ℝ}
    {a b : Fin n → ℝ} (hab : ∀ j : Fin n, a j < b j)
    (hstep : ∀ (j : Fin n) (hj : (j : ℕ) + 1 < n), b j ≤ a ⟨(j : ℕ) + 1, hj⟩)
    (huniq : ∀ j : Fin n, ∃! x ∈ Ioo (a j) (b j), u x = 0)
    (hzero_left : ∀ y ∈ Ioc 0 (a ⟨0, hn⟩), u y ≠ 0)
    (hzero_mid : ∀ (j : Fin n) (hj : (j : ℕ) + 1 < n),
      ∀ y ∈ Icc (b j) (a ⟨(j : ℕ) + 1, hj⟩), u y ≠ 0)
    (hzero_right : ∀ y ∈ Ico (b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) 1, u y ≠ 0) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ j, x j ∈ Ioo (a j) (b j)) ∧
      (∀ y ∈ Ioo 0 1, u y = 0 ↔ ∃ j, x j = y) := by
  classical
  let x : Fin n → ℝ := fun j ↦ Classical.choose (huniq j)
  have hx_mem : ∀ j : Fin n, x j ∈ Ioo (a j) (b j) ∧ u (x j) = 0 := fun j ↦
    (Classical.choose_spec (huniq j)).1
  have hx_uniq : ∀ j : Fin n, ∀ y ∈ Ioo (a j) (b j), u y = 0 → y = x j := fun j y hy huy ↦
    (Classical.choose_spec (huniq j)).2 y ⟨hy, huy⟩
  have hle_a : ∀ i j : Fin n, i ≤ j → a i ≤ a j := by
    intro i j hij
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.1 hij)
    induction m generalizing i with
    | zero => have : i = j := Fin.ext (by omega); subst this; exact le_rfl
    | succ m ih =>
      have hi1 : (i : ℕ) + 1 < n := by omega
      exact ((hab i).trans_le (hstep i hi1)).le.trans
        (ih ⟨(i : ℕ) + 1, hi1⟩ (by simp [Fin.le_iff_val_le_val]; omega) (by simp; omega))
  have hmono : StrictMono x := fun i j hij ↦ by
    have hi1 : (i : ℕ) + 1 < n := by omega
    linarith [(hx_mem i).1.2, hstep i hi1,
      hle_a ⟨(i : ℕ) + 1, hi1⟩ j (show (i : ℕ) + 1 ≤ j from Fin.lt_def.1 hij), (hx_mem j).1.1]
  have hrange : ∀ y ∈ Ioo 0 1, u y = 0 → ∃ j : Fin n, y ∈ Ioo (a j) (b j) := by
    intro y hy huy; by_contra hnone; push Not at hnone
    have hge_b : ∀ (k : ℕ) (hk : k < n), b ⟨k, hk⟩ ≤ y := fun k hk ↦ by
      induction k with
      | zero =>
        have hya : a ⟨0, hn⟩ < y := by by_contra hle; exact hzero_left y ⟨hy.1, not_lt.1 hle⟩ huy
        by_contra hlt
        exact hnone ⟨0, hk⟩ ⟨hya, lt_of_le_of_ne (not_le.1 hlt).le fun heq ↦ by
          by_cases hn1 : 1 < n
          · exact hzero_mid ⟨0, hn⟩ hn1 y ⟨heq.symm.le, heq ▸ hstep ⟨0, hn⟩ hn1⟩ huy
          · have h0eq : (⟨0, hk⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
              ext; simp; omega
            rw [h0eq] at heq; exact hzero_right y ⟨heq.symm.le, hy.2⟩ huy⟩
      | succ k ih =>
        have hk0 : k < n := Nat.lt_of_succ_lt hk
        have hya : a ⟨k + 1, hk⟩ < y := by
          by_contra hle; exact hzero_mid ⟨k, hk0⟩ hk y ⟨ih hk0, not_lt.1 hle⟩ huy
        by_contra hlt
        exact hnone ⟨k + 1, hk⟩ ⟨hya, lt_of_le_of_ne (not_le.1 hlt).le fun heq ↦ by
          by_cases hk2 : k + 2 < n
          · exact hzero_mid ⟨k + 1, hk⟩ hk2 y ⟨heq.symm.le, heq ▸ hstep ⟨k + 1, hk⟩ hk2⟩ huy
          · have hkeq : (⟨k + 1, hk⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
              ext; simp; omega
            rw [hkeq] at heq; exact hzero_right y ⟨heq.symm.le, hy.2⟩ huy⟩
    exact hzero_right y ⟨hge_b (n - 1) (Nat.sub_lt hn zero_lt_one), hy.2⟩ huy
  refine ⟨x, hmono, fun j ↦ (hx_mem j).1, fun y hy ↦ ⟨fun huy ↦ ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hrange y hy huy; exact ⟨j, (hx_uniq j y hj huy).symm⟩
  · rintro ⟨j, rfl⟩; exact (hx_mem j).2

private lemma phase_asymp_of_sin_eq {η A B₀ R k : ℝ} {n : ℕ} {C₀ c₁ : ℝ}
    (hn1 : 1 ≤ (n : ℝ)) (hc₁ : 0 < c₁) (hk : c₁ * (n : ℝ) ≤ k)
    (hη_pi : |η| ≤ Real.pi / 2) (hA : |A| ≤ C₀) (hB₀ : |B₀| ≤ C₀)
    (hR : |R| ≤ C₀ / (n : ℝ) ^ 2) (hC₀ : 0 ≤ C₀)
    (hsin : Real.sin η = (A / k) * Real.cos η + B₀ / k + R) :
    |η - (A + B₀) / k| ≤ ((Real.pi / 2 * (2 * C₀ / c₁ + C₀)) ^ 3 / 6 +
      (C₀ / c₁) * (Real.pi / 2 * (2 * C₀ / c₁ + C₀)) ^ 2 / 2 + C₀) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hk_pos : 0 < k := (mul_pos hc₁ hn_pos).trans_le hk
  set B : ℝ := Real.pi / 2 * (2 * C₀ / c₁ + C₀)
  have hB : 0 ≤ B := by positivity
  have hA_div : |A / k| ≤ (C₀ / c₁) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hk_pos]
    exact (div_le_div₀ hC₀ hA (mul_pos hc₁ hn_pos) hk).trans_eq (by ring)
  have hB_div : |B₀ / k| ≤ (C₀ / c₁) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hk_pos]
    exact (div_le_div₀ hC₀ hB₀ (mul_pos hc₁ hn_pos) hk).trans_eq (by ring)
  have hsin_le : |Real.sin η| ≤ (2 * C₀ / c₁ + C₀) / (n : ℝ) := by
    have h1 : |A / k * Real.cos η| ≤ (C₀ / c₁) / (n : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul hA_div (Real.abs_cos_le_one η) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have hR_le : |R| ≤ C₀ / (n : ℝ) :=
      hR.trans (div_le_div_of_nonneg_left hC₀ hn_pos (by nlinarith))
    rw [hsin]
    calc |(A / k) * Real.cos η + B₀ / k + R|
        ≤ |(A / k) * Real.cos η| + |B₀ / k| + |R| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (C₀ / c₁) / (n : ℝ) + (C₀ / c₁) / (n : ℝ) + C₀ / (n : ℝ) :=
          add_le_add (add_le_add h1 hB_div) hR_le
      _ = (2 * C₀ / c₁ + C₀) / (n : ℝ) := by ring
  have hη_le : |η| ≤ B / (n : ℝ) := by
    calc |η| = Real.pi / 2 * (2 / Real.pi * |η|) := by field_simp
      _ ≤ Real.pi / 2 * |Real.sin η| :=
          mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hη_pi) (by positivity)
      _ ≤ Real.pi / 2 * ((2 * C₀ / c₁ + C₀) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsin_le (by positivity)
      _ = B / (n : ℝ) := by dsimp only [B]; ring
  have ht1 : |η - Real.sin η| ≤ (B ^ 3 / 6) / (n : ℝ) ^ 2 :=
    (Real.abs_sub_sin_le η).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      hη_le 3) (by positivity)).trans ((by ring : (B / (n : ℝ)) ^ 3 / 6 =
        (B ^ 3 / 6) / (n : ℝ) ^ 3).le.trans (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hn_pos) (by nlinarith))))
  have ht2 : |(A / k) * (Real.cos η - 1)| ≤ ((C₀ / c₁) * B ^ 2 / 2) / (n : ℝ) ^ 2 := by
    have hcos_le : |Real.cos η - 1| ≤ (B / (n : ℝ)) ^ 2 / 2 :=
      (abs_cos_sub_one_le η).trans (by rw [← sq_abs η]; gcongr)
    rw [abs_mul]
    calc |A / k| * |Real.cos η - 1|
        ≤ ((C₀ / c₁) / (n : ℝ)) * ((B / (n : ℝ)) ^ 2 / 2) :=
          mul_le_mul hA_div hcos_le (abs_nonneg _) (by positivity)
      _ = ((C₀ / c₁) * B ^ 2 / 2) / (n : ℝ) ^ 3 := by ring
      _ ≤ ((C₀ / c₁) * B ^ 2 / 2) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) (by nlinarith)
  rw [show η - (A + B₀) / k = (η - Real.sin η) + (A / k) * (Real.cos η - 1) + R by rw [hsin]; ring]
  calc |(η - Real.sin η) + (A / k) * (Real.cos η - 1) + R|
      ≤ |η - Real.sin η| + |(A / k) * (Real.cos η - 1)| + |R| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (B ^ 3 / 6) / (n : ℝ) ^ 2 + ((C₀ / c₁) * B ^ 2 / 2) / (n : ℝ) ^ 2 +
          C₀ / (n : ℝ) ^ 2 := add_le_add (add_le_add ht1 ht2) hR
    _ = (B ^ 3 / 6 + (C₀ / c₁) * B ^ 2 / 2 + C₀) / (n : ℝ) ^ 2 := by ring

private lemma sturmProfile_cutoffs {k k₀ κ : ℕ → ℝ} {c C₀ Cₖ₀ M : ℝ} (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hCₖ₀ : 0 ≤ Cₖ₀) (hM : 0 ≤ M)
    (hk₀ : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ k₀ n)
    (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ (n : ℕ) in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ Cₖ₀ / (n : ℝ) ^ 2) :
    ∀ᶠ (n : ℕ) in atTop,
      1 ≤ n ∧ (c / 2) * (n : ℝ) ≤ k n ∧ |k n - k₀ n| ≤ Real.pi / 12 ∧
        (2 * C₀ / k n + C₀ / (n : ℝ) ^ 2 < 1 / 2) ∧ (C₀ < 1 / 2 * k n) := by
  set c₁ : ℝ := c / 2
  have hc₁ : 0 < c₁ := half_pos hc
  let B_cut : ℝ := max 1 (max ((2 * C₀ / c₁ + C₀) * 4)
    (max ((2 * C₀ + 1) / c₁) ((M / c + Cₖ₀) / (Real.pi / 12) + 1)))
  filter_upwards [sturmRoot_lower_bound hc hk₀ hκ hk, hκ, hk,
    eventually_ge_atTop (Nat.ceil B_cut)] with n ⟨hn1, hk₀n, hk_ge⟩ hκn hkn hn_cut
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hceil : B_cut ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn_cut)
  have hk₀_pos : 0 < k₀ n := (mul_pos hc hn_pos).trans_le hk₀n
  have hk_ge' : c₁ * (n : ℝ) ≤ k n := hk_ge
  have hk_diff : |k n - k₀ n| ≤ (M / c + Cₖ₀) / (n : ℝ) := by
    have hκ_le : |κ n / k₀ n| ≤ (M / c) / (n : ℝ) := by
      rw [abs_div, abs_of_pos hk₀_pos]
      exact (div_le_div₀ hM hκn (mul_pos hc hn_pos) hk₀n).trans_eq (by ring)
    calc |k n - k₀ n| = |(k n - (k₀ n + κ n / k₀ n)) + κ n / k₀ n| := by ring_nf
      _ ≤ Cₖ₀ / (n : ℝ) + (M / c) / (n : ℝ) :=
          (abs_add_le _ _).trans (add_le_add (hkn.trans (div_le_div_of_nonneg_left hCₖ₀
            hn_pos (by nlinarith))) hκ_le)
      _ = (M / c + Cₖ₀) / (n : ℝ) := by ring
  have hdiff_le : |k n - k₀ n| ≤ Real.pi / 12 := by
    have hB : (M / c + Cₖ₀) / (Real.pi / 12) + 1 ≤ (n : ℝ) :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hceil
    have h1 := (div_le_iff₀ (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 12))).1
      (by linarith : (M / c + Cₖ₀) / (Real.pi / 12) ≤ (n : ℝ))
    exact hk_diff.trans ((div_le_iff₀ hn_pos).2 (by linarith))
  have hrem_lt : 2 * C₀ / k n + C₀ / (n : ℝ) ^ 2 < 1 / 2 := by
    have hB : (2 * C₀ / c₁ + C₀) * 4 ≤ (n : ℝ) :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hceil
    have h1 : 2 * C₀ / k n ≤ (2 * C₀ / c₁) / (n : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ hn_pos) hk_ge').trans_eq (by ring)
    calc 2 * C₀ / k n + C₀ / (n : ℝ) ^ 2 ≤ (2 * C₀ / c₁) / (n : ℝ) + C₀ / (n : ℝ) :=
          add_le_add h1 (div_le_div_of_nonneg_left hC₀ hn_pos (by nlinarith))
      _ = (2 * C₀ / c₁ + C₀) / (n : ℝ) := by ring
      _ ≤ 1 / 4 := (div_le_iff₀ hn_pos).2 (by linarith)
      _ < 1 / 2 := by norm_num
  have he_lt : C₀ < 1 / 2 * k n := by
    have hB : (2 * C₀ + 1) / c₁ ≤ (n : ℝ) :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hceil
    have h1 : 2 * C₀ + 1 ≤ c₁ * (n : ℝ) := by
      simpa [mul_comm (n : ℝ) c₁] using (div_le_iff₀ hc₁).1 hB
    linarith
  exact ⟨Nat.one_le_cast.1 hn1, hk_ge', hdiff_le, hrem_lt, he_lt⟩

private lemma affineGrid_mem {n : ℕ} (hn : 1 ≤ n) {p q k : ℝ} (hp : 0 < p) (hpq : p < q)
    (hk : 0 < k) (hk_top : ((n : ℝ) - 1 + q) * Real.pi < k) (j : Fin n) :
    0 < ((j : ℝ) + p) * Real.pi / k ∧ ((j : ℝ) + p) * Real.pi / k < ((j : ℝ) + q) * Real.pi / k ∧
      ((j : ℝ) + q) * Real.pi / k < 1 := by
  have h1 : 0 < ((j : ℝ) + p) * Real.pi / k := by positivity
  have h2 : ((j : ℝ) + p) * Real.pi / k < ((j : ℝ) + q) * Real.pi / k :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) hk
  have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have : ((j : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_pred_of_lt j.isLt)
    rwa [Nat.cast_sub hn, Nat.cast_one] at this
  have h3 : ((j : ℝ) + q) * Real.pi / k < 1 := by
    rw [div_lt_one hk]
    exact (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le).trans_lt hk_top
  exact ⟨h1, h2, h3⟩

private lemma cosineProfile_cos_sign {u α β r : ℝ → ℝ} {k C₀ : ℝ} {n m : ℕ} {y : ℝ}
    (hk_pos : 0 < k) (hun : u y = Real.cos (k * y) + (α y / k) * Real.sin (k * y) + β y / k + r y)
    (hα : |α y| ≤ C₀) (hβ : |β y| ≤ C₀) (hr : |r y| ≤ C₀ / (n : ℝ) ^ 2)
    (hrem : 2 * C₀ / k + C₀ / (n : ℝ) ^ 2 < 1 / 2)
    (hmy : |k * y - (m : ℝ) * Real.pi| ≤ Real.pi / 3) : 0 < (-1 : ℝ) ^ m * u y := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans hα
  have hcos_half : 1 / 2 ≤ (-1 : ℝ) ^ m * Real.cos (k * y) := by
    have hsplit : k * y = (k * y - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi := by ring
    have hcos : Real.cos (k * y) = (-1 : ℝ) ^ m * Real.cos (k * y - (m : ℝ) * Real.pi) := by
      conv_lhs => rw [hsplit]; exact Real.cos_add_nat_mul_pi _ m
    calc (1 / 2 : ℝ) ≤ Real.cos (k * y - (m : ℝ) * Real.pi) :=
          half_le_cos_of_abs_le_pi_div_three hmy
      _ = ((-1 : ℝ) ^ m) ^ 2 * Real.cos (k * y - (m : ℝ) * Real.pi) := by
          rw [neg_one_pow_sq, one_mul]
      _ = (-1 : ℝ) ^ m * Real.cos (k * y) := by rw [hcos]; ring
  have hrem_y : |(-1 : ℝ) ^ m * ((α y / k) * Real.sin (k * y) + β y / k + r y)| < 1 / 2 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 : |(α y / k) * Real.sin (k * y)| ≤ C₀ / k := by
      rw [abs_mul, abs_div, abs_of_pos hk_pos]
      exact (mul_le_mul (div_le_div_of_nonneg_right hα hk_pos.le)
        (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have h2 : |β y / k| ≤ C₀ / k := by
      rw [abs_div, abs_of_pos hk_pos]; exact div_le_div_of_nonneg_right hβ hk_pos.le
    calc |(α y / k) * Real.sin (k * y) + β y / k + r y|
        ≤ |(α y / k) * Real.sin (k * y) + β y / k| + |r y| := abs_add_le _ _
      _ ≤ |(α y / k) * Real.sin (k * y)| + |β y / k| + |r y| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ C₀ / k + C₀ / k + C₀ / (n : ℝ) ^ 2 := add_le_add (add_le_add h1 h2) hr
      _ = 2 * C₀ / k + C₀ / (n : ℝ) ^ 2 := by ring
      _ < 1 / 2 := hrem
  have hsplit_u : (-1 : ℝ) ^ m * u y = (-1 : ℝ) ^ m * Real.cos (k * y) +
      (-1 : ℝ) ^ m * ((α y / k) * Real.sin (k * y) + β y / k + r y) := by rw [hun]; ring
  linarith [(abs_lt.1 hrem_y).1]

private lemma cosineProfile_intervals {n : ℕ} (hn : 1 ≤ n) {u u' α β r e : ℝ → ℝ}
    {k C₀ : ℝ} (hk_pos : 0 < k) (hdiff_le : |k - (n : ℝ) * Real.pi| ≤ Real.pi / 12)
    (hrem_lt : 2 * C₀ / k + C₀ / (n : ℝ) ^ 2 < 1 / 2) (he_lt : C₀ < 1 / 2 * k)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1,
      u x = Real.cos (k * x) + (α x / k) * Real.sin (k * x) + β x / k + r x)
    (hu' : ∀ x ∈ Icc (0 : ℝ) 1, u' x = -k * Real.sin (k * x) + e x)
    (hα : ∀ x ∈ Icc (0 : ℝ) 1, |α x| ≤ C₀) (hβ : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ C₀)
    (hr : ∀ x ∈ Icc (0 : ℝ) 1, |r x| ≤ C₀ / (n : ℝ) ^ 2)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ C₀) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ j : Fin n,
        x j ∈ Ioo ((((j : ℝ) + 1 / 3) * Real.pi) / k) ((((j : ℝ) + 2 / 3) * Real.pi) / k)) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, u y = 0 ↔ ∃ j, x j = y) := by
  have hk_low : ((n : ℝ) - 1 + 2 / 3) * Real.pi < k := by
    have h1 := (abs_le.1 hdiff_le).1; nlinarith [Real.pi_pos]
  let a : Fin n → ℝ := fun j ↦ (((j : ℝ) + 1 / 3) * Real.pi) / k
  let b : Fin n → ℝ := fun j ↦ (((j : ℝ) + 2 / 3) * Real.pi) / k
  have ha_mul : ∀ j : Fin n, k * a j = ((j : ℝ) + 1 / 3) * Real.pi :=
    fun j ↦ mul_div_cancel₀ _ hk_pos.ne'
  have hb_mul : ∀ j : Fin n, k * b j = ((j : ℝ) + 2 / 3) * Real.pi :=
    fun j ↦ mul_div_cancel₀ _ hk_pos.ne'
  have hgrid : ∀ j : Fin n, 0 < a j ∧ a j < b j ∧ b j < 1 :=
    fun j ↦ affineGrid_mem hn (by norm_num) (by norm_num) hk_pos hk_low j
  have ha_mem : ∀ j : Fin n, a j ∈ Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨(hgrid j).1.le, (hgrid j).2.1.le.trans (hgrid j).2.2.le⟩
  have hb_mem : ∀ j : Fin n, b j ∈ Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨(hgrid j).1.le.trans (hgrid j).2.1.le, (hgrid j).2.2.le⟩
  have hsign : ∀ (m : ℕ) (y : ℝ), ∀ hy : y ∈ Icc (0 : ℝ) 1,
      |k * y - (m : ℝ) * Real.pi| ≤ Real.pi / 3 → 0 < (-1 : ℝ) ^ m * u y :=
    fun m y hy hmy ↦ cosineProfile_cos_sign hk_pos (hu y hy) (hα y hy) (hβ y hy) (hr y hy)
      hrem_lt hmy
  refine nodalZeros_of_isolated_intervals hn (fun j ↦ (hgrid j).2.1) (fun j hj ↦ ?_)
    (fun j ↦ ?_) (fun y hy huy ↦ ?_) (fun j hj y hy huy ↦ ?_) (fun y hy huy ↦ ?_)
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le) hk_pos.le
    simp only [Nat.cast_add, Nat.cast_one]; linarith
  · have ha_pos := hsign j (a j) (ha_mem j) (by
      rw [ha_mul j, show ((j : ℝ) + 1 / 3) * Real.pi - (j : ℝ) * Real.pi = Real.pi / 3 by ring,
        abs_of_pos (div_pos Real.pi_pos (by norm_num))])
    have hb_neg : (-1 : ℝ) ^ (j : ℕ) * u (b j) < 0 := by
      have hpos1 := hsign ((j : ℕ) + 1) (b j) (hb_mem j) (by
        rw [hb_mul j, Nat.cast_add, Nat.cast_one,
          show ((j : ℝ) + 2 / 3) * Real.pi - ((j : ℝ) + 1) * Real.pi = -(Real.pi / 3) by ring,
          abs_neg, abs_of_pos (div_pos Real.pi_pos (by norm_num))])
      rw [pow_succ] at hpos1; linarith
    refine existsUnique_zero_of_hasDerivWithinAt (hgrid j).2.1 (ha_mem j).1 (hb_mem j).2
      hderiv (neg_one_pow_eq_or ℝ j) ha_pos hb_neg fun x hx ↦ ?_
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨(ha_mem j).1.trans hx.1.le, hx.2.le.trans (hb_mem j).2⟩
    set θ : ℝ := k * x - ((j : ℝ) + 1 / 2) * Real.pi
    have hθ : |θ| ≤ Real.pi / 3 := abs_le.2
      ⟨by have := (ha_mul j).symm.trans_lt (mul_lt_mul_of_pos_left hx.1 hk_pos); dsimp only [θ]
          linarith [Real.pi_pos],
       by have := (mul_lt_mul_of_pos_left hx.2 hk_pos).trans_eq (hb_mul j); dsimp only [θ]
          linarith [Real.pi_pos]⟩
    have hsin_half : 1 / 2 ≤ (-1 : ℝ) ^ (j : ℕ) * Real.sin (k * x) := by
      have hsin : Real.sin (k * x) = (-1 : ℝ) ^ (j : ℕ) * Real.cos θ := by
        rw [show k * x = (θ + Real.pi / 2) + (j : ℝ) * Real.pi by dsimp only [θ]; ring,
          Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
      calc (1 / 2 : ℝ) ≤ Real.cos θ := half_le_cos_of_abs_le_pi_div_three hθ
        _ = ((-1 : ℝ) ^ (j : ℕ)) ^ 2 * Real.cos θ := by rw [neg_one_pow_sq, one_mul]
        _ = (-1 : ℝ) ^ (j : ℕ) * Real.sin (k * x) := by rw [hsin]; ring
    have he_le : |(-1 : ℝ) ^ (j : ℕ) * e x| ≤ C₀ := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact he x hx_mem
    rw [hu' x hx_mem, show (-1 : ℝ) ^ (j : ℕ) * (-k * Real.sin (k * x) + e x) =
      -(k * ((-1 : ℝ) ^ (j : ℕ) * Real.sin (k * x))) + (-1 : ℝ) ^ (j : ℕ) * e x by ring]
    have hk_sin : 1 / 2 * k ≤ k * ((-1 : ℝ) ^ (j : ℕ) * Real.sin (k * x)) :=
      (by ring : 1 / 2 * k = k * (1 / 2)).symm ▸ mul_le_mul_of_nonneg_left hsin_half hk_pos.le
    linarith [(abs_le.1 he_le).2]
  · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.trans (ha_mem _).2⟩
    have h0y : |k * y - (0 : ℕ) * Real.pi| ≤ Real.pi / 3 := by
      have h1 := mul_le_mul_of_nonneg_left hy.2 hk_pos.le
      rw [ha_mul ⟨0, hn⟩, Nat.cast_zero, zero_add] at h1
      rw [Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg (mul_nonneg hk_pos.le hy.1.le)]; linarith
    have hpos := hsign 0 y hy_mem h0y
    simp only [pow_zero, one_mul] at hpos; linarith
  · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨(hb_mem j).1.trans hy.1, hy.2.trans (ha_mem _).2⟩
    have h1 := (hb_mul j).symm.trans_le (mul_le_mul_of_nonneg_left hy.1 hk_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hy.2 hk_pos.le
    rw [ha_mul ⟨(j : ℕ) + 1, hj⟩] at h2; simp only [Nat.cast_add, Nat.cast_one] at h2
    have hpos := hsign ((j : ℕ) + 1) y hy_mem (by
      rw [Nat.cast_add, Nat.cast_one]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    rw [huy, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨(hb_mem _).1.trans hy.1, hy.2.le⟩
    have h1 := mul_le_mul_of_nonneg_left hy.1 hk_pos.le
    rw [hb_mul ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, Nat.cast_sub hn, Nat.cast_one] at h1
    have h2 : k * y ≤ k := by nlinarith [hy.2, hk_pos]
    have h3 := (abs_le.1 hdiff_le).2
    have hpos := hsign n y hy_mem (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [huy, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Cosine-profile nodal zero counting and asymptotics on `(0, 1)`.** For sufficiently large
`n`, a `C¹([0, 1])` family `u n` with `k n = n * π + κ n / (n * π) + O(n⁻²)`,
`u n x = cos (k n * x) + (α n x / k n) * sin (k n * x) + β n x / k n + r n x`, and
`u' n x = -k n * sin (k n * x) + e n x` under uniform bounds has exactly `n` simple ordered
zeros `x : Fin n → ℝ` in `(0, 1)`, each satisfying
`k n * x j = (j + 1 / 2) * π + (α n (x j) + (-1)^j * β n (x j)) / k n + O(n⁻²)` uniformly in
`j : Fin n`. -/
theorem cosineProfile_nodalZeros {u u' α β r e : ℕ → ℝ → ℝ} {k κ : ℕ → ℝ} {Cₖ C M : ℝ}
    (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ (n : ℕ) in atTop,
      |k n - ((n : ℝ) * Real.pi + κ n / ((n : ℝ) * Real.pi))| ≤ Cₖ / (n : ℝ) ^ 2)
    (hderiv : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (u n) (u' n x) (Icc 0 1) x)
    (hu : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      u n x = Real.cos (k n * x) + (α n x / k n) * Real.sin (k n * x) + β n x / k n + r n x)
    (hu' : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      u' n x = -k n * Real.sin (k n * x) + e n x)
    (hα : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |α n x| ≤ C)
    (hβ : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |β n x| ≤ C)
    (hr : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |r n x| ≤ C / (n : ℝ) ^ 2)
    (he : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |e n x| ≤ C) :
    ∃ N₀ : ℕ, ∃ C₁ ≥ 0, ∀ n ≥ N₀, ∃ x : Fin n → ℝ, StrictMono x ∧
      (∀ j, x j ∈ Ioo (0 : ℝ) 1) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, u n y = 0 ↔ ∃ j, x j = y) ∧
      ∀ j : Fin n, |k n * x j - (((j : ℝ) + 1 / 2) * Real.pi +
        (α n (x j) + (-1 : ℝ) ^ (j : ℕ) * β n (x j)) / k n)| ≤ C₁ / (n : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₁ N₁ le_rfl)
  set C₀ : ℝ := max C 0; set Cₖ₀ : ℝ := max Cₖ 0; set c₁ : ℝ := Real.pi / 2
  set B₁ : ℝ := Real.pi / 2 * (2 * C₀ / c₁ + C₀)
  set C₁ : ℝ := B₁ ^ 3 / 6 + (C₀ / c₁) * B₁ ^ 2 / 2 + C₀
  have hsmall := sturmProfile_cutoffs (k₀ := fun n : ℕ ↦ (n : ℝ) * Real.pi) Real.pi_pos
    (le_max_right C 0) (le_max_right Cₖ 0) hM (Eventually.of_forall fun (n : ℕ) ↦ by rw [mul_comm])
    hκ (hk.mono fun n hn ↦ hn.trans (div_le_div_of_nonneg_right (le_max_left Cₖ 0) (sq_nonneg _)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hsmall.and (hderiv.and (hu.and (hu'.and
    (hα.and (hβ.and (hr.and he)))))))
  refine ⟨N₀, C₁, by positivity, fun n hn_ge ↦ ?_⟩
  obtain ⟨⟨hn1_nat, hk_ge, hdiff_le, hrem_lt, he_lt⟩,
    hderivn, hun, hu'n, hαn, hβn, hrn, hen⟩ := hN₀ n hn_ge
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1_nat
  have hk_pos : 0 < k n :=
    (mul_pos (half_pos Real.pi_pos) (zero_lt_one.trans_le hn1)).trans_le hk_ge
  have hk_low : ((n : ℝ) - 1 + 2 / 3) * Real.pi < k n := by
    have h1 := (abs_le.1 hdiff_le).1; nlinarith [Real.pi_pos]
  obtain ⟨x, hx_mono, hx_int, hx_iff⟩ := cosineProfile_intervals hn1_nat hk_pos hdiff_le hrem_lt
    he_lt hderivn hun hu'n (fun y hy ↦ (hαn y hy).trans (le_max_left C 0))
    (fun y hy ↦ (hβn y hy).trans (le_max_left C 0))
    (fun y hy ↦ (hrn y hy).trans (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)))
    (fun y hy ↦ (hen y hy).trans (le_max_left C 0))
  have hx_ioo : ∀ j, x j ∈ Ioo (0 : ℝ) 1 := fun j ↦
    let hg := affineGrid_mem hn1_nat (by norm_num) (by norm_num) hk_pos hk_low j
    ⟨hg.1.trans (hx_int j).1, (hx_int j).2.trans hg.2.2⟩
  refine ⟨x, hx_mono, hx_ioo, hx_iff, fun j ↦ ?_⟩
  have hxj_mem : x j ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hx_ioo j)
  set η : ℝ := k n * x j - ((j : ℝ) + 1 / 2) * Real.pi
  have hη_pi : |η| ≤ Real.pi / 2 := abs_le.2
    ⟨by have hka := mul_lt_mul_of_pos_left (hx_int j).1 hk_pos
        rw [mul_div_cancel₀ _ hk_pos.ne'] at hka; dsimp only [η]; linarith [Real.pi_pos],
     by have hkb := mul_lt_mul_of_pos_left (hx_int j).2 hk_pos
        rw [mul_div_cancel₀ _ hk_pos.ne'] at hkb; dsimp only [η]; linarith [Real.pi_pos]⟩
  have hsin_eq : Real.sin η = (α n (x j) / k n) * Real.cos η +
      ((-1 : ℝ) ^ (j : ℕ) * β n (x j)) / k n + (-1 : ℝ) ^ (j : ℕ) * r n (x j) := by
    have hsplit : k n * x j = (η + Real.pi / 2) + (j : ℝ) * Real.pi := by dsimp only [η]; ring
    have hcos : Real.cos (k n * x j) = (-1 : ℝ) ^ (j : ℕ) * (-Real.sin η) := by
      conv_lhs => rw [hsplit]; rw [Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
    have hsin : Real.sin (k n * x j) = (-1 : ℝ) ^ (j : ℕ) * Real.cos η := by
      conv_lhs => rw [hsplit]; rw [Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
    have hmul : (-1 : ℝ) ^ (j : ℕ) * u n (x j) = 0 := by
      rw [(hx_iff (x j) (hx_ioo j)).2 ⟨j, rfl⟩, mul_zero]
    rw [hun (x j) hxj_mem, hcos, hsin] at hmul
    have hmul' : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 * (-Real.sin η + (α n (x j) / k n) * Real.cos η) +
        ((-1 : ℝ) ^ (j : ℕ) * β n (x j)) / k n + (-1 : ℝ) ^ (j : ℕ) * r n (x j) = 0 :=
      (by ring : _ = (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * (-Real.sin η) +
        (α n (x j) / k n) * ((-1 : ℝ) ^ (j : ℕ) * Real.cos η) +
        β n (x j) / k n + r n (x j))).trans hmul
    rw [neg_one_pow_sq, one_mul] at hmul'; linarith
  have hB₀ : |(-1 : ℝ) ^ (j : ℕ) * β n (x j)| ≤ C₀ := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hβn (x j) hxj_mem).trans (le_max_left C 0)
  have hR : |(-1 : ℝ) ^ (j : ℕ) * r n (x j)| ≤ C₀ / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hrn (x j) hxj_mem).trans (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  simpa only [η, sub_sub] using phase_asymp_of_sin_eq hn1 (half_pos Real.pi_pos) hk_ge hη_pi
    ((hαn (x j) hxj_mem).trans (le_max_left C 0)) hB₀ hR (le_max_right C 0) hsin_eq

private lemma sineProfile_sin_sign {u α r : ℝ → ℝ} {k C₀ : ℝ} {n m : ℕ} {y : ℝ}
    (hk_pos : 0 < k) (hun : k * u y = Real.sin (k * y) - (α y / k) * Real.cos (k * y) + r y)
    (hα : |α y| ≤ C₀) (hr : |r y| ≤ C₀ / (n : ℝ) ^ 2)
    (hrem : 2 * C₀ / k + C₀ / (n : ℝ) ^ 2 < 1 / 2)
    (hmy : |k * y - ((m : ℝ) + 1 / 2) * Real.pi| ≤ Real.pi / 3) :
    0 < (-1 : ℝ) ^ m * (k * u y) := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans hα
  have hsin_half : 1 / 2 ≤ (-1 : ℝ) ^ m * Real.sin (k * y) := by
    set θ : ℝ := k * y - ((m : ℝ) + 1 / 2) * Real.pi
    have hsin : Real.sin (k * y) = (-1 : ℝ) ^ m * Real.cos θ := by
      rw [show k * y = (θ + Real.pi / 2) + (m : ℝ) * Real.pi by dsimp only [θ]; ring,
        Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
    calc (1 / 2 : ℝ) ≤ Real.cos θ := half_le_cos_of_abs_le_pi_div_three hmy
      _ = ((-1 : ℝ) ^ m) ^ 2 * Real.cos θ := by rw [neg_one_pow_sq, one_mul]
      _ = (-1 : ℝ) ^ m * Real.sin (k * y) := by rw [hsin]; ring
  have hrem_y : |(-1 : ℝ) ^ m * (-(α y / k) * Real.cos (k * y) + r y)| < 1 / 2 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 : |-(α y / k) * Real.cos (k * y)| ≤ C₀ / k := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hk_pos]
      exact (mul_le_mul (div_le_div_of_nonneg_right hα hk_pos.le)
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    calc |-(α y / k) * Real.cos (k * y) + r y|
        ≤ |-(α y / k) * Real.cos (k * y)| + |r y| := abs_add_le _ _
      _ ≤ C₀ / k + C₀ / (n : ℝ) ^ 2 := add_le_add h1 hr
      _ ≤ 2 * C₀ / k + C₀ / (n : ℝ) ^ 2 := by gcongr; linarith
      _ < 1 / 2 := hrem
  have hsplit_u : (-1 : ℝ) ^ m * (k * u y) = (-1 : ℝ) ^ m * Real.sin (k * y) +
      (-1 : ℝ) ^ m * (-(α y / k) * Real.cos (k * y) + r y) := by rw [hun]; ring
  linarith [(abs_lt.1 hrem_y).1]

private lemma sineProfile_intervals {n : ℕ} (hn : 1 ≤ n) {u u' α r e : ℝ → ℝ}
    {k C₀ : ℝ} (hk_pos : 0 < k) (hdiff_le : |k - ((n : ℝ) + 1 / 2) * Real.pi| ≤ Real.pi / 12)
    (hrem_lt : 2 * C₀ / k + C₀ / (n : ℝ) ^ 2 < 1 / 2) (he_lt : C₀ < 1 / 2 * k)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x) (hu0 : u 0 = 0)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1,
      k * u x = Real.sin (k * x) - (α x / k) * Real.cos (k * x) + r x)
    (hu' : ∀ x ∈ Icc (0 : ℝ) 1, k * u' x = k * Real.cos (k * x) + e x)
    (hα : ∀ x ∈ Icc (0 : ℝ) 1, |α x| ≤ C₀)
    (hr : ∀ x ∈ Icc (0 : ℝ) 1, |r x| ≤ C₀ / (n : ℝ) ^ 2)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ C₀) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ j : Fin n,
        x j ∈ Ioo ((((j : ℝ) + 2 / 3) * Real.pi) / k) ((((j : ℝ) + 4 / 3) * Real.pi) / k)) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, u y = 0 ↔ ∃ j, x j = y) := by
  have hk_low : ((n : ℝ) - 1 + 4 / 3) * Real.pi < k := by
    have h1 := (abs_le.1 hdiff_le).1; nlinarith [Real.pi_pos]
  let a : Fin n → ℝ := fun j ↦ (((j : ℝ) + 2 / 3) * Real.pi) / k
  let b : Fin n → ℝ := fun j ↦ (((j : ℝ) + 4 / 3) * Real.pi) / k
  have ha_mul : ∀ j : Fin n, k * a j = ((j : ℝ) + 2 / 3) * Real.pi :=
    fun j ↦ mul_div_cancel₀ _ hk_pos.ne'
  have hb_mul : ∀ j : Fin n, k * b j = ((j : ℝ) + 4 / 3) * Real.pi :=
    fun j ↦ mul_div_cancel₀ _ hk_pos.ne'
  have hgrid : ∀ j : Fin n, 0 < a j ∧ a j < b j ∧ b j < 1 :=
    fun j ↦ affineGrid_mem hn (by norm_num) (by norm_num) hk_pos hk_low j
  have ha_mem : ∀ j : Fin n, a j ∈ Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨(hgrid j).1.le, (hgrid j).2.1.le.trans (hgrid j).2.2.le⟩
  have hb_mem : ∀ j : Fin n, b j ∈ Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨(hgrid j).1.le.trans (hgrid j).2.1.le, (hgrid j).2.2.le⟩
  have hsign : ∀ (m : ℕ) (y : ℝ), ∀ hy : y ∈ Icc (0 : ℝ) 1,
      |k * y - ((m : ℝ) + 1 / 2) * Real.pi| ≤ Real.pi / 3 → 0 < (-1 : ℝ) ^ m * (k * u y) :=
    fun m y hy hmy ↦ sineProfile_sin_sign hk_pos (hu y hy) (hα y hy) (hr y hy) hrem_lt hmy
  refine nodalZeros_of_isolated_intervals hn (fun j ↦ (hgrid j).2.1) (fun j hj ↦ ?_)
    (fun j ↦ ?_) (fun y hy huy ↦ ?_) (fun j hj y hy huy ↦ ?_) (fun y hy huy ↦ ?_)
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le) hk_pos.le
    simp only [Nat.cast_add, Nat.cast_one]; linarith
  · have ha_pos : 0 < (-1 : ℝ) ^ (j : ℕ) * u (a j) := by
      have hku := hsign j (a j) (ha_mem j) (by
        rw [ha_mul j, show ((j : ℝ) + 2 / 3) * Real.pi - ((j : ℝ) + 1 / 2) * Real.pi =
          Real.pi / 6 by ring, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
        linarith [Real.pi_pos])
      rw [show (-1 : ℝ) ^ (j : ℕ) * (k * u (a j)) = k * ((-1 : ℝ) ^ (j : ℕ) * u (a j)) by ring]
        at hku
      exact pos_of_mul_pos_right hku hk_pos.le
    have hb_neg : (-1 : ℝ) ^ (j : ℕ) * u (b j) < 0 := by
      have hku := hsign ((j : ℕ) + 1) (b j) (hb_mem j) (by
        rw [hb_mul j, Nat.cast_add, Nat.cast_one,
          show ((j : ℝ) + 4 / 3) * Real.pi - ((j : ℝ) + 1 + 1 / 2) * Real.pi =
            -(Real.pi / 6) by ring, abs_neg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
        linarith [Real.pi_pos])
      rw [pow_succ, show (-1 : ℝ) ^ (j : ℕ) * -1 * (k * u (b j)) =
        -(k * ((-1 : ℝ) ^ (j : ℕ) * u (b j))) by ring] at hku
      exact neg_of_mul_neg_right (by linarith) hk_pos.le
    refine existsUnique_zero_of_hasDerivWithinAt (hgrid j).2.1 (ha_mem j).1 (hb_mem j).2
      hderiv (neg_one_pow_eq_or ℝ j) ha_pos hb_neg fun x hx ↦ ?_
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨(ha_mem j).1.trans hx.1.le, hx.2.le.trans (hb_mem j).2⟩
    set θ : ℝ := k * x - ((j : ℝ) + 1) * Real.pi
    have hθ : |θ| ≤ Real.pi / 3 := abs_le.2
      ⟨by have := (ha_mul j).symm.trans_lt (mul_lt_mul_of_pos_left hx.1 hk_pos); dsimp only [θ]
          linarith [Real.pi_pos],
       by have := (mul_lt_mul_of_pos_left hx.2 hk_pos).trans_eq (hb_mul j); dsimp only [θ]
          linarith [Real.pi_pos]⟩
    have hcos_half : 1 / 2 ≤ (-1 : ℝ) ^ ((j : ℕ) + 1) * Real.cos (k * x) := by
      have hcos : Real.cos (k * x) = (-1 : ℝ) ^ ((j : ℕ) + 1) * Real.cos θ := by
        rw [show k * x = θ + (((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi by dsimp only [θ]; push_cast; ring,
          Real.cos_add_nat_mul_pi]
      calc (1 / 2 : ℝ) ≤ Real.cos θ := half_le_cos_of_abs_le_pi_div_three hθ
        _ = ((-1 : ℝ) ^ ((j : ℕ) + 1)) ^ 2 * Real.cos θ := by rw [neg_one_pow_sq, one_mul]
        _ = (-1 : ℝ) ^ ((j : ℕ) + 1) * Real.cos (k * x) := by rw [hcos]; ring
    have he_le : |(-1 : ℝ) ^ (j : ℕ) * e x| ≤ C₀ := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact he x hx_mem
    have hku' : (-1 : ℝ) ^ (j : ℕ) * (k * u' x) < 0 := by
      rw [hu' x hx_mem, show (-1 : ℝ) ^ (j : ℕ) * (k * Real.cos (k * x) + e x) =
        -(k * ((-1 : ℝ) ^ ((j : ℕ) + 1) * Real.cos (k * x))) + (-1 : ℝ) ^ (j : ℕ) * e x by
        rw [pow_succ]; ring]
      have hk_cos : 1 / 2 * k ≤ k * ((-1 : ℝ) ^ ((j : ℕ) + 1) * Real.cos (k * x)) :=
        (by ring : 1 / 2 * k = k * (1 / 2)).symm ▸ mul_le_mul_of_nonneg_left hcos_half hk_pos.le
      linarith [(abs_le.1 he_le).2]
    rw [show (-1 : ℝ) ^ (j : ℕ) * (k * u' x) = k * ((-1 : ℝ) ^ (j : ℕ) * u' x) by ring] at hku'
    exact neg_of_mul_neg_right hku' hk_pos.le
  · let c₀ : ℝ := (Real.pi / 3) / k
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    have hc₀_le : c₀ ≤ a ⟨0, hn⟩ := by
      dsimp only [c₀, a]; refine div_le_div_of_nonneg_right ?_ hk_pos.le
      simp only [Nat.cast_zero, zero_add]; linarith [Real.pi_pos]
    have hc₀_le1 : c₀ ≤ 1 := hc₀_le.trans (ha_mem _).2
    have hpos_ioc := pos_on_Ioc_of_zero_of_deriv_pos hc₀_pos hc₀_le1 hu0 hderiv fun x hx ↦ by
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hc₀_le1⟩
      have hkx : |k * x| ≤ Real.pi / 3 := by
        have h1 := mul_le_mul_of_nonneg_left hx.2.le hk_pos.le
        dsimp only [c₀] at h1; rw [mul_div_cancel₀ _ hk_pos.ne'] at h1
        rwa [abs_of_nonneg (mul_nonneg hk_pos.le hx.1.le)]
      have hku' : 0 < k * u' x := by
        rw [hu' x hx_mem]
        have hk_cos : 1 / 2 * k ≤ k * Real.cos (k * x) :=
          (by ring : 1 / 2 * k = k * (1 / 2)).symm ▸
            mul_le_mul_of_nonneg_left (half_le_cos_of_abs_le_pi_div_three hkx) hk_pos.le
        linarith [(abs_le.1 (he x hx_mem)).1]
      exact pos_of_mul_pos_right hku' hk_pos.le
    by_cases hyc : y ≤ c₀
    · exact (hpos_ioc y ⟨hy.1, hyc⟩).ne' huy
    · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.trans (ha_mem _).2⟩
      have h1 := mul_le_mul_of_nonneg_left (not_le.1 hyc).le hk_pos.le
      dsimp only [c₀] at h1; rw [mul_div_cancel₀ _ hk_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left hy.2 hk_pos.le
      rw [ha_mul ⟨0, hn⟩] at h2; simp only [Nat.cast_zero, zero_add] at h2
      have hpos := hsign 0 y hy_mem (by
        rw [Nat.cast_zero, zero_add]
        exact abs_le.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      rw [huy, mul_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨(hb_mem j).1.trans hy.1, hy.2.trans (ha_mem _).2⟩
    have h1 := (hb_mul j).symm.trans_le (mul_le_mul_of_nonneg_left hy.1 hk_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hy.2 hk_pos.le
    rw [ha_mul ⟨(j : ℕ) + 1, hj⟩] at h2; simp only [Nat.cast_add, Nat.cast_one] at h2
    have hpos := hsign ((j : ℕ) + 1) y hy_mem (by
      rw [Nat.cast_add, Nat.cast_one]
      exact abs_le.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    rw [huy, mul_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨(hb_mem _).1.trans hy.1, hy.2.le⟩
    have h1 := mul_le_mul_of_nonneg_left hy.1 hk_pos.le
    rw [hb_mul ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, Nat.cast_sub hn, Nat.cast_one] at h1
    have h2 : k * y ≤ k := by nlinarith [hy.2, hk_pos]
    have h3 := (abs_le.1 hdiff_le).2
    have hpos := hsign n y hy_mem
      (abs_le.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    rw [huy, mul_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Sine-profile nodal zero counting and asymptotics on `(0, 1)`.** For sufficiently large
`n`, a `C¹([0, 1])` family `u n` with `u n 0 = 0`,
`k n = (n + 1 / 2) * π + κ n / ((n + 1 / 2) * π) + O(n⁻²)`,
`k n * u n x = sin (k n * x) - (α n x / k n) * cos (k n * x) + r n x`, and
`k n * u' n x = k n * cos (k n * x) + e n x` under uniform bounds has exactly `n` simple ordered
zeros `x : Fin n → ℝ` in `(0, 1)`, each satisfying
`k n * x j = (j + 1) * π + α n (x j) / k n + O(n⁻²)` uniformly in `j : Fin n`. -/
theorem sineProfile_nodalZeros {u u' α r e : ℕ → ℝ → ℝ} {k κ : ℕ → ℝ} {Cₖ C M : ℝ}
    (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ (n : ℕ) in atTop,
      |k n - (((n : ℝ) + 1 / 2) * Real.pi + κ n / (((n : ℝ) + 1 / 2) * Real.pi))| ≤
        Cₖ / (n : ℝ) ^ 2)
    (hderiv : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (u n) (u' n x) (Icc 0 1) x)
    (hu0 : ∀ᶠ (n : ℕ) in atTop, u n 0 = 0)
    (hu : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      k n * u n x = Real.sin (k n * x) - (α n x / k n) * Real.cos (k n * x) + r n x)
    (hu' : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      k n * u' n x = k n * Real.cos (k n * x) + e n x)
    (hα : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |α n x| ≤ C)
    (hr : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |r n x| ≤ C / (n : ℝ) ^ 2)
    (he : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |e n x| ≤ C) :
    ∃ N₀ : ℕ, ∃ C₁ ≥ 0, ∀ n ≥ N₀, ∃ x : Fin n → ℝ, StrictMono x ∧
      (∀ j, x j ∈ Ioo (0 : ℝ) 1) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, u n y = 0 ↔ ∃ j, x j = y) ∧
      ∀ j : Fin n, |k n * x j - ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi + α n (x j) / k n)| ≤
        C₁ / (n : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₁ N₁ le_rfl)
  set C₀ : ℝ := max C 0; set c₁ : ℝ := Real.pi / 2
  set B₁ : ℝ := Real.pi / 2 * (2 * C₀ / c₁ + C₀)
  set C₁ : ℝ := B₁ ^ 3 / 6 + (C₀ / c₁) * B₁ ^ 2 / 2 + C₀
  have hsmall := sturmProfile_cutoffs (k₀ := fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi) Real.pi_pos
    (le_max_right C 0) (le_max_right Cₖ 0) hM
    (Eventually.of_forall fun (n : ℕ) ↦ by
      rw [add_mul, mul_comm Real.pi (n : ℝ)]; linarith [Real.pi_pos])
    hκ (hk.mono fun n hn ↦ hn.trans (div_le_div_of_nonneg_right (le_max_left Cₖ 0) (sq_nonneg _)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hsmall.and (hderiv.and (hu0.and (hu.and (hu'.and
    (hα.and (hr.and he)))))))
  refine ⟨N₀, C₁, by positivity, fun n hn_ge ↦ ?_⟩
  obtain ⟨⟨hn1_nat, hk_ge, hdiff_le, hrem_lt, he_lt⟩,
    hderivn, hu0n, hun, hu'n, hαn, hrn, hen⟩ := hN₀ n hn_ge
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1_nat
  have hk_pos : 0 < k n :=
    (mul_pos (half_pos Real.pi_pos) (zero_lt_one.trans_le hn1)).trans_le hk_ge
  have hk_low : ((n : ℝ) - 1 + 4 / 3) * Real.pi < k n := by
    have h1 := (abs_le.1 hdiff_le).1; nlinarith [Real.pi_pos]
  obtain ⟨x, hx_mono, hx_int, hx_iff⟩ := sineProfile_intervals hn1_nat hk_pos hdiff_le hrem_lt
    he_lt hderivn hu0n hun hu'n (fun y hy ↦ (hαn y hy).trans (le_max_left C 0))
    (fun y hy ↦ (hrn y hy).trans (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)))
    (fun y hy ↦ (hen y hy).trans (le_max_left C 0))
  have hx_ioo : ∀ j, x j ∈ Ioo (0 : ℝ) 1 := fun j ↦
    let hg := affineGrid_mem hn1_nat (by norm_num) (by norm_num) hk_pos hk_low j
    ⟨hg.1.trans (hx_int j).1, (hx_int j).2.trans hg.2.2⟩
  refine ⟨x, hx_mono, hx_ioo, hx_iff, fun j ↦ ?_⟩
  have hxj_mem : x j ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hx_ioo j)
  set m : ℕ := (j : ℕ) + 1; set η : ℝ := k n * x j - (m : ℝ) * Real.pi
  have hm_cast : (m : ℝ) = (j : ℝ) + 1 := by dsimp only [m]; simp
  have hη_pi : |η| ≤ Real.pi / 2 := abs_le.2
    ⟨by have hka := mul_lt_mul_of_pos_left (hx_int j).1 hk_pos
        rw [mul_div_cancel₀ _ hk_pos.ne'] at hka
        dsimp only [η]; rw [hm_cast]; linarith [Real.pi_pos],
     by have hkb := mul_lt_mul_of_pos_left (hx_int j).2 hk_pos
        rw [mul_div_cancel₀ _ hk_pos.ne'] at hkb
        dsimp only [η]; rw [hm_cast]; linarith [Real.pi_pos]⟩
  have hsin_eq : Real.sin η = (α n (x j) / k n) * Real.cos η + 0 / k n +
      (-((-1 : ℝ) ^ m * r n (x j))) := by
    have hsplit : k n * x j = η + (m : ℝ) * Real.pi := by dsimp only [η]; ring
    have hsin : Real.sin (k n * x j) = (-1 : ℝ) ^ m * Real.sin η := by
      conv_lhs => rw [hsplit]; exact Real.sin_add_nat_mul_pi η m
    have hcos : Real.cos (k n * x j) = (-1 : ℝ) ^ m * Real.cos η := by
      conv_lhs => rw [hsplit]; exact Real.cos_add_nat_mul_pi η m
    have hmul : (-1 : ℝ) ^ m * (k n * u n (x j)) = 0 := by
      rw [(hx_iff (x j) (hx_ioo j)).2 ⟨j, rfl⟩, mul_zero, mul_zero]
    rw [hun (x j) hxj_mem, hsin, hcos] at hmul
    have hmul' : ((-1 : ℝ) ^ m) ^ 2 * (Real.sin η - (α n (x j) / k n) * Real.cos η) +
        (-1 : ℝ) ^ m * r n (x j) = 0 :=
      (by ring : _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Real.sin η -
        (α n (x j) / k n) * ((-1 : ℝ) ^ m * Real.cos η) + r n (x j))).trans hmul
    rw [neg_one_pow_sq, one_mul] at hmul'; rw [zero_div, add_zero]; linarith
  have hR : |-((-1 : ℝ) ^ m * r n (x j))| ≤ C₀ / (n : ℝ) ^ 2 := by
    rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hrn (x j) hxj_mem).trans (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  simpa only [η, m, add_zero, sub_sub] using phase_asymp_of_sin_eq hn1 (half_pos Real.pi_pos) hk_ge
    hη_pi ((hαn (x j) hxj_mem).trans (le_max_left C 0)) (by simp) hR
    (le_max_right C 0) hsin_eq

/-- **Reflected sine-profile nodal zero counting and asymptotics on `(0, 1)`.** Reducing via
`t ↦ u n (1 - t)` to `ODE.sineProfile_nodalZeros`, a `C¹([0, 1])` family `u n` with
`u n 1 = 0`, `k n = (n + 1 / 2) * π + κ n / ((n + 1 / 2) * π) + O(n⁻²)`,
`k n * u n x = sin (k n * (1 - x)) + (α n x / k n) * cos (k n * (1 - x)) + r n x`, and
`k n * u' n x = -k n * cos (k n * (1 - x)) + e n x` under uniform bounds has exactly `n` simple
ordered zeros `x : Fin n → ℝ` in `(0, 1)`, each satisfying
`k n * (1 - x j) = (n - j) * π - α n (x j) / k n + O(n⁻²)` uniformly in `j : Fin n`. -/
theorem reflectedSineProfile_nodalZeros {u u' α r e : ℕ → ℝ → ℝ} {k κ : ℕ → ℝ} {Cₖ C M : ℝ}
    (hκ : ∀ᶠ (n : ℕ) in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ (n : ℕ) in atTop,
      |k n - (((n : ℝ) + 1 / 2) * Real.pi + κ n / (((n : ℝ) + 1 / 2) * Real.pi))| ≤
        Cₖ / (n : ℝ) ^ 2)
    (hderiv : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (u n) (u' n x) (Icc 0 1) x)
    (hu1 : ∀ᶠ (n : ℕ) in atTop, u n 1 = 0)
    (hu : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      k n * u n x = Real.sin (k n * (1 - x)) +
        (α n x / k n) * Real.cos (k n * (1 - x)) + r n x)
    (hu' : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      k n * u' n x = -k n * Real.cos (k n * (1 - x)) + e n x)
    (hα : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |α n x| ≤ C)
    (hr : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |r n x| ≤ C / (n : ℝ) ^ 2)
    (he : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |e n x| ≤ C) :
    ∃ N₀ : ℕ, ∃ C₁ ≥ 0, ∀ n ≥ N₀, ∃ x : Fin n → ℝ, StrictMono x ∧
      (∀ j, x j ∈ Ioo (0 : ℝ) 1) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, u n y = 0 ↔ ∃ j, x j = y) ∧
      ∀ j : Fin n, |k n * (1 - x j) - (((n - (j : ℕ) : ℕ) : ℝ) * Real.pi -
        α n (x j) / k n)| ≤ C₁ / (n : ℝ) ^ 2 := by
  let v : ℕ → ℝ → ℝ := fun n t ↦ u n (1 - t); let v' : ℕ → ℝ → ℝ := fun n t ↦ -u' n (1 - t)
  let α' : ℕ → ℝ → ℝ := fun n t ↦ -α n (1 - t); let r' : ℕ → ℝ → ℝ := fun n t ↦ r n (1 - t)
  let e' : ℕ → ℝ → ℝ := fun n t ↦ -e n (1 - t)
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hderiv_v : ∀ᶠ (n : ℕ) in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (v n) (v' n t) (Icc 0 1) t := hderiv.mono fun n hn t ht ↦
    ((hn (1 - t) (hmaps ht)).comp t ((hasDerivWithinAt_id t (Icc 0 1)).const_sub 1) hmaps :
      HasDerivWithinAt (v n) (u' n (1 - t) * -1) (Icc 0 1) t).congr_deriv
      (by dsimp only [v']; ring)
  have hv0 : ∀ᶠ (n : ℕ) in atTop, v n 0 = 0 := hu1.mono fun n hn ↦ by simp [v, hn]
  have hv : ∀ᶠ (n : ℕ) in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      k n * v n t = Real.sin (k n * t) - (α' n t / k n) * Real.cos (k n * t) + r' n t :=
    hu.mono fun n hn t ht ↦ by
      have h1 := hn (1 - t) (hmaps ht); simp only [v, α', r', sub_sub_cancel] at h1 ⊢
      linarith [show -(α n (1 - t) / k n) * Real.cos (k n * t) =
        (-α n (1 - t) / k n) * Real.cos (k n * t) by ring]
  have hv' : ∀ᶠ (n : ℕ) in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      k n * v' n t = k n * Real.cos (k n * t) + e' n t :=
    hu'.mono fun n hn t ht ↦ by
      have h1 := hn (1 - t) (hmaps ht); simp only [v', e', sub_sub_cancel] at h1 ⊢; linarith
  obtain ⟨N₀, C₁, hC₁, hres⟩ := sineProfile_nodalZeros hκ hk hderiv_v hv0 hv hv'
    (hα.mono fun n hn t ht ↦ by simpa [α'] using hn (1 - t) (hmaps ht))
    (hr.mono fun n hn t ht ↦ by simpa [r'] using hn (1 - t) (hmaps ht))
    (he.mono fun n hn t ht ↦ by simpa [e'] using hn (1 - t) (hmaps ht))
  refine ⟨N₀, C₁, hC₁, fun n hn_ge ↦ ?_⟩
  obtain ⟨y, hy_mono, hy_ioo, hy_iff, hy_asymp⟩ := hres n hn_ge
  let x : Fin n → ℝ := fun j ↦ 1 - y (Fin.rev j)
  refine ⟨x, fun i j hij ↦ by dsimp only [x]; linarith [hy_mono (Fin.rev_lt_rev.2 hij)],
    fun j ↦ ⟨by linarith [(hy_ioo (Fin.rev j)).2], by linarith [(hy_ioo (Fin.rev j)).1]⟩,
    fun z hz ↦ ?_, fun j ↦ ?_⟩
  · have hiff := hy_iff (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    dsimp only [v] at hiff; rw [sub_sub_cancel] at hiff; rw [hiff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.rev i, by dsimp only [x]; rw [Fin.rev_rev]; linarith⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.rev j, by dsimp only [x] at hj; linarith⟩⟩
  · have hrev : ((Fin.rev j : ℕ) + 1 : ℕ) = n - (j : ℕ) := by rw [Fin.val_rev]; omega
    have hbase := hy_asymp (Fin.rev j); rw [hrev] at hbase
    have hid : k n * (1 - x j) - (((n - (j : ℕ) : ℕ) : ℝ) * Real.pi - α n (x j) / k n) =
        k n * y (Fin.rev j) -
          (((n - (j : ℕ) : ℕ) : ℝ) * Real.pi + α' n (y (Fin.rev j)) / k n) := by
      dsimp only [x, α']; rw [sub_sub_cancel]; ring
    rwa [hid]

end NodalZeroAsymptotics

/-! ### Concrete Nodal Zero Witness on `[0, 1]` -/

section ConcreteWitnesses

/-- **Concrete unit-interval nodal zero witness.** For every `n ≥ 1`, the cosine eigenfunction
`y ↦ Real.cos (n * π * y)` has exact strictly increasing zeros `(j + 1 / 2) / n` (`j : Fin n`)
in `(0, 1)`. -/
theorem cos_nodalZeros_unitInterval {n : ℕ} (hn : 1 ≤ n) :
    let x : Fin n → ℝ := fun j ↦ ((j : ℝ) + 1 / 2) / (n : ℝ)
    StrictMono x ∧ (∀ j : Fin n, x j ∈ Ioo (0 : ℝ) 1) ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, Real.cos ((n : ℝ) * Real.pi * y) = 0 ↔ ∃ j : Fin n, x j = y := by
  intro x; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨fun i j hij ↦ div_lt_div_of_pos_right (by
      have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij; linarith) hn_pos,
    fun j ↦ ⟨by dsimp only [x]; positivity, by
      dsimp only [x]; rw [div_lt_one hn_pos]
      have hj_lt : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      linarith⟩, fun y hy ↦ ?_⟩
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hy_eq : y = ((m : ℝ) + 1 / 2) / (n : ℝ) := by
      field_simp [Real.pi_ne_zero, hn_pos.ne'] at hm ⊢; linarith
    have hm_low : 0 ≤ m := by
      have h1 := (div_pos_iff_of_pos_right hn_pos).1 (hy_eq ▸ hy.1)
      have h3 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      omega
    have hm_high : m < (n : ℤ) := by
      have h1 := (div_lt_one hn_pos).1 (hy_eq ▸ hy.2)
      exact_mod_cast (by linarith : (m : ℝ) < n)
    refine ⟨⟨m.toNat, by omega⟩, ?_⟩; dsimp only [x]
    have hcast : ((⟨m.toNat, by omega⟩ : Fin n) : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hm_low
    rw [hcast, ← hy_eq]
  · rintro ⟨j, rfl⟩; refine ⟨(j : ℤ), ?_⟩
    dsimp only [x]; field_simp [hn_pos.ne']; push_cast; ring

end ConcreteWitnesses

end ODE
