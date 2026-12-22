module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.BlockLowerBounds
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.NevaiWeak
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.SoninBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted L² Asymptotics for Classical Jacobi Polynomials

Develops sharp two-sided `Θ`-asymptotics (Szegő, 1975, Theorem 7.34.1 and Exercise 91) under
standard Lean axioms for weighted `L²` integrals of classical Jacobi polynomials
`Polynomial.jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) against `(1 - x) ^ τ` on `[0, 1]`,
`(1 + x) ^ ξ` on `[-1, 0]`, and `(1 - x) ^ τ * (1 + x) ^ ξ` on `[-1, 1]` (`-1 < τ`, `-1 < ξ`),
together with algebraic pointwise exterior bounds, algebraic `1 / n`-block lower bounds, and
critical/supercritical concrete witnesses.

## Main declarations

* `Polynomial.jacobiWeightedL2Rate`, `Polynomial.jacobiWeightedL2Rate_def`,
  `Polynomial.jacobiWeightedL2Rate_of_lt_add_half`,
  `Polynomial.jacobiWeightedL2Rate_of_eq_add_half`,
  `Polynomial.jacobiWeightedL2Rate_of_lt`, `Polynomial.jacobiWeightedL2Rate_pos`:
  three-regime asymptotic rate `n ^ (2 * (α - τ - 1))` (`τ + 1 / 2 < α`),
  `n⁻¹ * Real.log n` (`α = τ + 1 / 2`), and `n⁻¹` (`α < τ + 1 / 2`).
* `Polynomial.abs_eval_jacobiPoly_le_rpow_one_sub_of_ge_neg_half`:
  algebraic exterior pointwise bound `|P_n^{(α, β)}(x)| ≤ C₃ * (1 - x) ^ (-(α / 2 + 1 / 4)) *
  n ^ (-1 / 2)` on `[0, 1 - c² / (2 n²)]` for `-1 / 2 ≤ α`.
* `Polynomial.exists_block_le_integral_one_sub_rpow_mul_jacobiPoly_sq`:
  algebraic `1 / n`-block lower bound for `∫ x in cos b..cos a, (1 - x) ^ τ * P_n^{(α, β)}(x)²`
  when `τ ≤ α`.
* `Polynomial.integral_one_sub_rpow_mul_jacobiPoly_sq_isTheta`:
  three-regime two-sided `Θ`-asymptotics on `[0, 1]`.
* `Polynomial.integral_one_add_rpow_mul_jacobiPoly_sq_Icc_neg_one_zero_isTheta`:
  reflected left-edge two-sided `Θ`-asymptotics on `[-1, 0]`.
* `Polynomial.integral_jacobiWeight_mul_jacobiPoly_sq_isTheta`:
  two-weight two-sided `Θ`-asymptotics on `[-1, 1]`.
* `Polynomial.integral_one_sub_rpow_mul_legendre_sq_critical`,
  `Polynomial.integral_one_sub_rpow_mul_jacobiPoly_sq_supercritical`:
  critical Legendre (`α = 0, β = 0, τ = -1 / 2`) `Θ(n⁻¹ * Real.log n)` witness (with
  non-`O(n⁻¹)` proof) and supercritical (`α = 1, β = 0, τ = 0`) `Θ(1)` witness.

## References

* Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette, *Only
  Tails Matter: Average-Case Universality and Robustness in the Convex Regime*, arXiv:2206.09901
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Asymptotics Nat Topology

namespace Polynomial

/-! ### Three-regime weighted L² rate -/

/-- Sharp asymptotic rate for the one-sided Jacobi weighted `L²` integral
`∫ x in 0..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2`:
- `n ^ (2 * (α - τ - 1))` when `τ + 1 / 2 < α`,
- `n⁻¹ * Real.log n` when `α = τ + 1 / 2`,
- `n⁻¹` when `α < τ + 1 / 2`. -/
@[expose] def jacobiWeightedL2Rate (α τ : ℝ) (n : ℕ) : ℝ :=
  if τ + 1 / 2 < α then (n : ℝ) ^ (2 * (α - τ - 1))
  else if α = τ + 1 / 2 then (n : ℝ)⁻¹ * Real.log n else (n : ℝ)⁻¹

/-- Definitional unfolding of `Polynomial.jacobiWeightedL2Rate`. -/
theorem jacobiWeightedL2Rate_def (α τ : ℝ) (n : ℕ) :
    jacobiWeightedL2Rate α τ n =
      if τ + 1 / 2 < α then (n : ℝ) ^ (2 * (α - τ - 1))
      else if α = τ + 1 / 2 then (n : ℝ)⁻¹ * Real.log n else (n : ℝ)⁻¹ :=
  rfl

/-- Supercritical branch (`τ + 1 / 2 < α`) of `Polynomial.jacobiWeightedL2Rate`. -/
theorem jacobiWeightedL2Rate_of_lt_add_half {α τ : ℝ} (h : τ + 1 / 2 < α) (n : ℕ) :
    jacobiWeightedL2Rate α τ n = (n : ℝ) ^ (2 * (α - τ - 1)) := by
  rw [jacobiWeightedL2Rate_def]; split_ifs; rfl

/-- Critical branch (`α = τ + 1 / 2`) of `Polynomial.jacobiWeightedL2Rate`. -/
@[simp]
theorem jacobiWeightedL2Rate_of_eq_add_half {α τ : ℝ} (h : α = τ + 1 / 2) (n : ℕ) :
    jacobiWeightedL2Rate α τ n = (n : ℝ)⁻¹ * Real.log n := by
  rw [jacobiWeightedL2Rate_def]; split_ifs <;> first | rfl | linarith

/-- Subcritical branch (`α < τ + 1 / 2`) of `Polynomial.jacobiWeightedL2Rate`. -/
theorem jacobiWeightedL2Rate_of_lt {α τ : ℝ} (h : α < τ + 1 / 2) (n : ℕ) :
    jacobiWeightedL2Rate α τ n = (n : ℝ)⁻¹ := by
  rw [jacobiWeightedL2Rate_def]; split_ifs <;> first | rfl | linarith

/-- Strict positivity of `jacobiWeightedL2Rate α τ n` for all `2 ≤ n`. -/
theorem jacobiWeightedL2Rate_pos (α τ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    0 < jacobiWeightedL2Rate α τ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rcases lt_trichotomy α (τ + 1 / 2) with hlt | heq | hgt
  · rw [jacobiWeightedL2Rate_of_lt hlt]; positivity
  · rw [jacobiWeightedL2Rate_of_eq_add_half heq]
    exact mul_pos (inv_pos.mpr hn_pos) (Real.log_pos hn_gt1)
  · rw [jacobiWeightedL2Rate_of_lt_add_half hgt]
    exact Real.rpow_pos_of_pos hn_pos _

private lemma isTheta_of_bounds {u g : ℕ → ℝ} (hg : ∀ᶠ n : ℕ in atTop, 0 < g n)
    (hb : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, c * g n ≤ u n ∧ u n ≤ C * g n) :
    (u =Θ[atTop] g) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, c * g n ≤ u n ∧ u n ≤ C * g n := by
  obtain ⟨c, C, hc, hC, hbound⟩ := hb
  refine ⟨⟨Asymptotics.IsBigO.of_bound C ?_, Asymptotics.IsBigO.of_bound c⁻¹ ?_⟩,
    c, C, hc, hC, hbound⟩ <;>
    filter_upwards [hg, hbound] with n hgn hbn
  · rw [Real.norm_of_nonneg (le_trans (mul_nonneg hc.le hgn.le) hbn.1),
      Real.norm_of_nonneg hgn.le]
    exact hbn.2
  · rw [Real.norm_of_nonneg hgn.le,
      Real.norm_of_nonneg (le_trans (mul_nonneg hc.le hgn.le) hbn.1)]
    exact (by field_simp [hc.ne'] : g n = c⁻¹ * (c * g n)).trans_le
      (mul_le_mul_of_nonneg_left hbn.1 (inv_nonneg.mpr hc.le))

/-! ### One-sided weighted L² asymptotics on `[0, 1]` -/

private lemma intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq {α β τ : ℝ} (hτ : -1 < τ)
    (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2)
      volume 0 1 :=
  (TauCeti.intervalIntegrable_sub_rpow hτ 0 1).mul_continuousOn
    ((jacobiPoly ℝ α β n).continuous.pow 2).continuousOn

/-- Algebraic exterior pointwise bound on `[0, 1]` away from a `O(n⁻²)` neighborhood of `x = 1`:
for `-1 / 2 ≤ α` and `-1 < β`, there exist `c > 0` and `C₃ > 0` such that whenever `1 ≤ n`,
`x ∈ [0, 1]`, and `c² / (2 n²) ≤ 1 - x`, one has
`|(jacobiPoly ℝ α β n).eval x| ≤ C₃ * (1 - x) ^ (-(α / 2 + 1 / 4)) * n ^ (-1 / 2)`. -/
theorem abs_eval_jacobiPoly_le_rpow_one_sub_of_ge_neg_half {α β : ℝ} (hα : -1 / 2 ≤ α)
    (hβ : -1 < β) :
    ∃ c C₃ : ℝ, 0 < c ∧ 0 < C₃ ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ 1 - x →
        |(jacobiPoly ℝ α β n).eval x| ≤
          C₃ * (1 - x) ^ (-(α / 2 + 1 / 4)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c, C₀, hc, hC₀, hbound⟩ := abs_eval_jacobiPoly_cos_le_of_ge_neg_half hα hβ
  let C₂ : ℝ := C₀ * max 1 (c ^ (α + 1 / 2))
  let C₃ : ℝ := C₂ * (Real.sqrt 2) ^ (-(α + 1 / 2))
  have hC₂ : 0 < C₂ := mul_pos hC₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨c, C₃, hc, by positivity, fun n hn x hx h1x_ge ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1x_pos : 0 < 1 - x := lt_of_lt_of_le (by positivity) h1x_ge
  have hx_lt1 : x < 1 := by linarith
  let θ := Real.arccos x
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hx_lt1
  have hθ_pi2 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx.1
  have hcos_eq : Real.cos θ = x := Real.cos_arccos (by linarith [hx.1]) hx.2
  have h1x_le_sq : 1 - x ≤ θ ^ 2 / 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos_eq] at h1
    have h2 : 1 - x = 2 * Real.sin (θ / 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (half_pos hθ_pos).le
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (half_pos hθ_pos).le
        (by linarith [Real.pi_pos])) hsin 2
    linarith
  have hsqrt_le : Real.sqrt 2 * (1 - x) ^ (1 / 2 : ℝ) ≤ θ := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hθ_pos.le)
  have hcn_le : c / (n : ℝ) ≤ θ := by
    have hsq_le : (c / (n : ℝ)) ^ 2 ≤ θ ^ 2 := by
      rw [div_pow]
      have h2x : c ^ 2 / (n : ℝ) ^ 2 ≤ 2 * (1 - x) := by
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)).mp h1x_ge
        exact (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr (hmul.trans_eq (by ring))
      linarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq' (Real.sqrt_sq (div_pos hc hn_pos).le) |>.trans_eq
      (Real.sqrt_sq hθ_pos.le)
  have hP_θ : |(jacobiPoly ℝ α β n).eval x| ≤
      C₂ * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← hcos_eq]
    rcases lt_or_ge (c / (n : ℝ)) θ with hgt | hle
    · exact (hbound n hn θ ⟨hθ_pos.le, hθ_pi2⟩).2 hgt |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hC₀.le (le_max_left _ _))
          (Real.rpow_nonneg hθ_pos.le _)) (Real.rpow_nonneg hn_pos.le _))
    · have hθ_eq : θ = c / (n : ℝ) := le_antisymm hle hcn_le
      have h1 := (hbound n hn θ ⟨hθ_pos.le, hθ_pi2⟩).1 hle
      have hpow : (n : ℝ) ^ α =
          c ^ (α + 1 / 2) * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hθ_eq, Real.rpow_neg (div_pos hc hn_pos).le, Real.div_rpow hc.le hn_pos.le, inv_div]
        have hcc : c ^ (α + 1 / 2) * (c ^ (α + 1 / 2))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne'
        calc (n : ℝ) ^ α = 1 * (n : ℝ) ^ (α + 1 / 2 + -(1 / 2 : ℝ)) := by
              rw [one_mul]; congr 1; ring
          _ = (c ^ (α + 1 / 2) * (c ^ (α + 1 / 2))⁻¹) *
                ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
              rw [hcc, Real.rpow_add hn_pos]
          _ = _ := by ring
      rw [hpow] at h1
      calc |(jacobiPoly ℝ α β n).eval (Real.cos θ)|
          ≤ C₀ * (c ^ (α + 1 / 2) * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := h1
        _ = (C₀ * c ^ (α + 1 / 2)) * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ C₂ * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              have hC0c : C₀ * c ^ (α + 1 / 2) ≤ C₂ :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) hC₀.le
              gcongr
  have hθ_rpow : θ ^ (-(α + 1 / 2)) ≤
      (Real.sqrt 2) ^ (-(α + 1 / 2)) * (1 - x) ^ (-(α / 2 + 1 / 4)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hsqrt_le
      (by linarith : -(α + 1 / 2) ≤ 0)
    rw [Real.mul_rpow (Real.sqrt_nonneg 2) (Real.rpow_nonneg h1x_pos.le _),
      ← Real.rpow_mul h1x_pos.le] at h1
    have hexp : (1 / 2 : ℝ) * -(α + 1 / 2) = -(α / 2 + 1 / 4) := by ring
    rwa [hexp] at h1
  calc |(jacobiPoly ℝ α β n).eval x|
      ≤ C₂ * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := hP_θ
    _ ≤ C₂ * ((Real.sqrt 2) ^ (-(α + 1 / 2)) * (1 - x) ^ (-(α / 2 + 1 / 4))) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = C₃ * (1 - x) ^ (-(α / 2 + 1 / 4)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp [C₃]; ring

private lemma integral_one_sub_inv_eq {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∫ x in (0 : ℝ)..(1 - h), (1 - x)⁻¹ = -Real.log h := by
  have hle : (0 : ℝ) ≤ 1 - h := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x)⁻¹) (Icc 0 (1 - h)) :=
    continuousOn_inv₀.comp (by fun_prop) fun x hx ↦ (by linarith [hx.2] : 1 - x ≠ 0)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ -Real.log (1 - x)) (f' := fun x : ℝ ↦ (1 - x)⁻¹)
    (fun x hx ↦ by
      rw [uIcc_of_le hle] at hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd := ((Real.hasDerivAt_log h1x).comp x ((hasDerivAt_id x).const_sub 1)).neg
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp [neg_neg]))
    (hcont.intervalIntegrable_of_Icc (μ := volume) hle)
  rw [hftc, show (1 : ℝ) - (1 - h) = h by ring, sub_zero, Real.log_one, neg_zero, sub_zero]

private lemma exists_integral_one_sub_rpow_mul_jacobiPoly_sq_le {α β τ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hτ : -1 < τ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C * jacobiWeightedL2Rate α τ n := by
  rcases lt_or_ge α (-1 / 2) with hα_lt | hα_ge
  · have hregime : α < τ + 1 / 2 := by linarith
    obtain ⟨C₀, hC₀, hbound⟩ := abs_eval_jacobiPoly_le_of_lt_neg_half hα hα_lt hβ
    have hC₀τ : 0 < C₀ ^ 2 / (τ + 1) := div_pos (sq_pos_of_pos hC₀) (by linarith)
    refine ⟨C₀ ^ 2 / (τ + 1), hC₀τ, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [jacobiWeightedL2Rate_of_lt hregime]
    have hint_f := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
    have hint_g := (TauCeti.intervalIntegrable_sub_rpow hτ 0 1).const_mul (C₀ ^ 2 * (n : ℝ)⁻¹)
    have hmono : ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (C₀ ^ 2 * (n : ℝ)⁻¹) * (1 - x) ^ τ := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_f hint_g fun x hx ↦ ?_
      have hP_sq : ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ C₀ ^ 2 * (n : ℝ)⁻¹ := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hbound n hn x hx) 2
        rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast hn_pos.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one] at h1
        exact h1
      calc (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2
          ≤ (1 - x) ^ τ * (C₀ ^ 2 * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hP_sq (Real.rpow_nonneg (by linarith [hx.2]) _)
        _ = (C₀ ^ 2 * (n : ℝ)⁻¹) * (1 - x) ^ τ := by ring
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow hτ 0 1, sub_zero,
      Real.one_rpow] at hmono
    linarith [show (C₀ ^ 2 * (n : ℝ)⁻¹) * (1 / (τ + 1)) =
      (C₀ ^ 2 / (τ + 1)) * (n : ℝ)⁻¹ by ring]
  · obtain ⟨C₁, hC₁, hbound1⟩ := abs_eval_jacobiPoly_le_of_ge_neg_half hα_ge hβ
    obtain ⟨c, C₃, hc, hC₃, hbound3⟩ :=
      abs_eval_jacobiPoly_le_rpow_one_sub_of_ge_neg_half hα_ge hβ
    let C_in : ℝ := C₁ ^ 2 * (c ^ 2 / 2) ^ (τ + 1) / (τ + 1)
    have hC_in : 0 < C_in :=
      div_pos (mul_pos (sq_pos_of_pos hC₁) (Real.rpow_pos_of_pos (by positivity) _)) (by linarith)
    have hinner_piece : ∀ n : ℕ, 1 ≤ n → c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ 1 →
        ∫ x in (1 - c ^ 2 / (2 * (n : ℝ) ^ 2))..(1 : ℝ),
          (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C_in * (n : ℝ) ^ (2 * (α - τ - 1)) := fun n hn hh1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let h_n : ℝ := c ^ 2 / (2 * (n : ℝ) ^ 2)
      have hh0 : 0 < h_n := by dsimp [h_n]; positivity
      have hle1 : 1 - h_n ≤ 1 := by linarith
      have hsub_r : Set.uIcc (1 - h_n) 1 ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hle1]
        exact Icc_subset_Icc_left (by linarith)
      have hint_f :=
        (intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n).mono_set hsub_r
      have hint_g := (TauCeti.intervalIntegrable_sub_rpow hτ (1 - h_n) 1).const_mul
        (C₁ ^ 2 * (n : ℝ) ^ (2 * α))
      have hmono : ∫ x in (1 - h_n)..(1 : ℝ),
            (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
          ∫ x in (1 - h_n)..(1 : ℝ), (C₁ ^ 2 * (n : ℝ) ^ (2 * α)) * (1 - x) ^ τ := by
        refine intervalIntegral.integral_mono_on hle1 hint_f hint_g fun x hx ↦ ?_
        have hP_sq : ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ C₁ ^ 2 * (n : ℝ) ^ (2 * α) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _)
            (hbound1 n hn x ⟨by linarith [hx.1], hx.2⟩) 2
          rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast hn_pos.le,
            mul_comm α ((2 : ℕ) : ℝ)] at h1
          simpa using h1
        calc (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2
            ≤ (1 - x) ^ τ * (C₁ ^ 2 * (n : ℝ) ^ (2 * α)) :=
                mul_le_mul_of_nonneg_left hP_sq (Real.rpow_nonneg (by linarith [hx.2]) _)
          _ = (C₁ ^ 2 * (n : ℝ) ^ (2 * α)) * (1 - x) ^ τ := by ring
      rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow hτ (1 - h_n) 1,
        show (1 : ℝ) - (1 - h_n) = h_n by ring] at hmono
      have hh_eq : h_n ^ (τ + 1) = (c ^ 2 / 2) ^ (τ + 1) * (n : ℝ) ^ (-2 * (τ + 1)) := by
        have h1 : h_n = (c ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ) := by
          dsimp [h_n]; rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]; ring
        rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le]
      have hpow_tot : (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (τ + 1)) =
          (n : ℝ) ^ (2 * (α - τ - 1)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      refine hmono.trans_eq ?_
      rw [hh_eq]; dsimp [C_in]
      calc (C₁ ^ 2 * (n : ℝ) ^ (2 * α)) *
            ((c ^ 2 / 2) ^ (τ + 1) * (n : ℝ) ^ (-2 * (τ + 1)) / (τ + 1))
          = (C₁ ^ 2 * (c ^ 2 / 2) ^ (τ + 1) / (τ + 1)) *
              ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (τ + 1))) := by ring
        _ = _ := by rw [hpow_tot]
    have houter_pt : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) (1 - c ^ 2 / (2 * (n : ℝ) ^ 2)),
        (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
          (C₃ ^ 2 * (n : ℝ)⁻¹) * (1 - x) ^ (τ - α - 1 / 2) := fun n hn x hx ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1x_ge : c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ 1 - x := by linarith [hx.2]
      have h1x_pos : 0 < 1 - x := lt_of_lt_of_le (by positivity) h1x_ge
      have hP_sq : ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
          C₃ ^ 2 * (1 - x) ^ (-(α + 1 / 2)) * (n : ℝ)⁻¹ := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _)
          (hbound3 n hn x ⟨hx.1, by linarith⟩ h1x_ge) 2
        rw [sq_abs, mul_pow, mul_pow, ← Real.rpow_mul_natCast h1x_pos.le,
          ← Real.rpow_mul_natCast hn_pos.le,
          show -(α / 2 + 1 / 4) * (2 : ℕ) = -(α + 1 / 2) by push_cast; ring,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one] at h1
        exact h1
      have h1x_pow : (1 - x) ^ τ * (1 - x) ^ (-(α + 1 / 2)) = (1 - x) ^ (τ - α - 1 / 2) := by
        rw [← Real.rpow_add h1x_pos]; congr 1; ring
      calc (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2
          ≤ (1 - x) ^ τ * (C₃ ^ 2 * (1 - x) ^ (-(α + 1 / 2)) * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hP_sq (Real.rpow_nonneg h1x_pos.le _)
        _ = (C₃ ^ 2 * (n : ℝ)⁻¹) * (1 - x) ^ (τ - α - 1 / 2) := by rw [← h1x_pow]; ring
    have hsplit_setup : ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) →
        let h_n := c ^ 2 / (2 * (n : ℝ) ^ 2)
        0 < h_n ∧ h_n ≤ 1 ∧ 0 ≤ 1 - h_n ∧ 1 - h_n ≤ 1 ∧
        (∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 =
          (∫ x in (0 : ℝ)..(1 - h_n), (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2) +
          ∫ x in (1 - h_n)..(1 : ℝ), (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2) ∧
        (∫ x in (1 - h_n)..(1 : ℝ), (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
          C_in * (n : ℝ) ^ (2 * (α - τ - 1))) := fun n hn hcn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hh0 : 0 < c ^ 2 / (2 * (n : ℝ) ^ 2) := by positivity
      have hh1 : c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ 1 := by
        have hsq : c ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hc.le hcn 2
        rw [div_le_one (by positivity)]; nlinarith
      have h0_le : 0 ≤ 1 - c ^ 2 / (2 * (n : ℝ) ^ 2) := by linarith
      have hle1 : 1 - c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ 1 := by linarith
      have hint_f := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
      have hsub_l : Set.uIcc 0 (1 - c ^ 2 / (2 * (n : ℝ) ^ 2)) ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h0_le]; exact Icc_subset_Icc_right hle1
      have hsub_r : Set.uIcc (1 - c ^ 2 / (2 * (n : ℝ) ^ 2)) 1 ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hle1]; exact Icc_subset_Icc_left h0_le
      exact ⟨hh0, hh1, h0_le, hle1,
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_f.mono_set hsub_l) (hint_f.mono_set hsub_r)).symm,
        hinner_piece n hn hh1⟩
    rcases lt_trichotomy α (τ + 1 / 2) with hlt | heq | hgt
    · let p : ℝ := τ - α - 1 / 2
      have hp : -1 < p := by dsimp [p]; linarith
      refine ⟨C_in + C₃ ^ 2 / (p + 1), add_pos hC_in (div_pos (sq_pos_of_pos hC₃) (by linarith)),
        ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (⌈c⌉₊ + 1))] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hcn : c ≤ n := (Nat.le_ceil c).trans
        (by exact_mod_cast (Nat.le_add_right _ 1).trans (le_trans (le_max_right _ _) hn))
      obtain ⟨_, hh1, h0_le, hle1, hsplit, hinner⟩ := hsplit_setup n hn1 hcn
      let h_n : ℝ := c ^ 2 / (2 * (n : ℝ) ^ 2)
      have hint_f := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
      have hsub_l : Set.uIcc 0 (1 - h_n) ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h0_le]; exact Icc_subset_Icc_right hle1
      have hint_p := TauCeti.intervalIntegrable_sub_rpow hp 0 1
      have houter : ∫ x in (0 : ℝ)..(1 - h_n),
            (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
          (C₃ ^ 2 / (p + 1)) * (n : ℝ)⁻¹ := by
        have h1 := intervalIntegral.integral_mono_on h0_le (hint_f.mono_set hsub_l)
          ((hint_p.mono_set hsub_l).const_mul (C₃ ^ 2 * (n : ℝ)⁻¹)) (houter_pt n hn1)
        rw [intervalIntegral.integral_const_mul] at h1
        have h2 : ∫ x in (0 : ℝ)..(1 - h_n), (1 - x) ^ p ≤ 1 / (p + 1) := by
          refine (intervalIntegral.integral_mono_interval le_rfl h0_le hle1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
              Real.rpow_nonneg (by linarith [hx.2]) _) hint_p).trans_eq ?_
          rw [TauCeti.integral_sub_rpow hp 0 1, sub_zero, Real.one_rpow]
        calc _ ≤ (C₃ ^ 2 * (n : ℝ)⁻¹) * ∫ x in (0 : ℝ)..(1 - h_n), (1 - x) ^ p := h1
          _ ≤ (C₃ ^ 2 * (n : ℝ)⁻¹) * (1 / (p + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (C₃ ^ 2 / (p + 1)) * (n : ℝ)⁻¹ := by ring
      have hinner_le : C_in * (n : ℝ) ^ (2 * (α - τ - 1)) ≤ C_in * (n : ℝ)⁻¹ := by
        have hpow : (n : ℝ) ^ (2 * (α - τ - 1)) ≤ (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        exact mul_le_mul_of_nonneg_left hpow hC_in.le
      rw [jacobiWeightedL2Rate_of_lt hlt]
      linarith
    · let K_log : ℝ := 2 + |Real.log (2 / c ^ 2)| / Real.log 2
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hK_log : 0 < K_log := by dsimp [K_log]; positivity
      refine ⟨C_in / Real.log 2 + C₃ ^ 2 * K_log, by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop (max 2 (⌈c⌉₊ + 1))] with n hn
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn2)
      have hcn : c ≤ n := (Nat.le_ceil c).trans
        (by exact_mod_cast (Nat.le_add_right _ 1).trans (le_trans (le_max_right _ _) hn))
      obtain ⟨hh0, hh1, h0_le, hle1, hsplit, hinner⟩ := hsplit_setup n hn1 hcn
      let h_n : ℝ := c ^ 2 / (2 * (n : ℝ) ^ 2)
      have hint_f := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
      have hsub_l : Set.uIcc 0 (1 - h_n) ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h0_le]; exact Icc_subset_Icc_right hle1
      have hcont_inv : ContinuousOn (fun x : ℝ ↦ (1 - x)⁻¹) (Icc 0 (1 - h_n)) :=
        continuousOn_inv₀.comp (by fun_prop) fun x hx ↦ (by linarith [hx.2] : 1 - x ≠ 0)
      have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (1 - x)⁻¹) volume 0 (1 - h_n) :=
        hcont_inv.intervalIntegrable_of_Icc (μ := volume) h0_le
      have houter : ∫ x in (0 : ℝ)..(1 - h_n),
            (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
          (C₃ ^ 2 * K_log) * ((n : ℝ)⁻¹ * Real.log n) := by
        have h1 := intervalIntegral.integral_mono_on h0_le (hint_f.mono_set hsub_l)
          (hint_inv.const_mul (C₃ ^ 2 * (n : ℝ)⁻¹)) fun x hx ↦ by
            have h2 := houter_pt n hn1 x hx
            rwa [show τ - α - 1 / 2 = -1 by linarith, Real.rpow_neg_one] at h2
        rw [intervalIntegral.integral_const_mul, integral_one_sub_inv_eq hh0 hh1] at h1
        have hlog_eq : -Real.log h_n = 2 * Real.log n + Real.log (2 / c ^ 2) := by
          have hh_eq : h_n = (c ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ) := by
            dsimp [h_n]; rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]; ring
          rw [hh_eq, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn_pos _).ne',
            Real.log_rpow hn_pos, ← inv_div (2 : ℝ) (c ^ 2), Real.log_inv]
          ring
        have hlog_le : -Real.log h_n ≤ K_log * Real.log n := by
          have hconst_le :
              Real.log (2 / c ^ 2) ≤ (|Real.log (2 / c ^ 2)| / Real.log 2) * Real.log n :=
            calc Real.log (2 / c ^ 2) ≤ |Real.log (2 / c ^ 2)| := le_abs_self _
              _ = (|Real.log (2 / c ^ 2)| / Real.log 2) * Real.log 2 := by
                  field_simp [hlog2.ne']
              _ ≤ (|Real.log (2 / c ^ 2)| / Real.log 2) * Real.log n := by gcongr
          rw [hlog_eq]; dsimp [K_log]; linarith
        calc _ ≤ (C₃ ^ 2 * (n : ℝ)⁻¹) * (-Real.log h_n) := h1
          _ ≤ (C₃ ^ 2 * (n : ℝ)⁻¹) * (K_log * Real.log n) := by gcongr
          _ = (C₃ ^ 2 * K_log) * ((n : ℝ)⁻¹ * Real.log n) := by ring
      have hinner_le : C_in * (n : ℝ) ^ (2 * (α - τ - 1)) ≤
          (C_in / Real.log 2) * ((n : ℝ)⁻¹ * Real.log n) := by
        rw [show 2 * (α - τ - 1) = -1 by linarith, Real.rpow_neg_one]
        calc C_in * (n : ℝ)⁻¹ = (C_in / Real.log 2) * ((n : ℝ)⁻¹ * Real.log 2) := by
              field_simp [hlog2.ne']
          _ ≤ (C_in / Real.log 2) * ((n : ℝ)⁻¹ * Real.log n) := by gcongr
      rw [jacobiWeightedL2Rate_of_eq_add_half heq]
      linarith
    · let p : ℝ := τ - α - 1 / 2
      have hp : p < -1 := by dsimp [p]; linarith
      have hp_pos : 0 < -(p + 1) := by dsimp [p]; linarith
      let C_out : ℝ := C₃ ^ 2 * (c ^ 2 / 2) ^ (p + 1) / -(p + 1)
      refine ⟨C_in + C_out, by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (⌈c⌉₊ + 1))] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hcn : c ≤ n := (Nat.le_ceil c).trans
        (by exact_mod_cast (Nat.le_add_right _ 1).trans (le_trans (le_max_right _ _) hn))
      obtain ⟨hh0, hh1, h0_le, hle1, hsplit, hinner⟩ := hsplit_setup n hn1 hcn
      let h_n : ℝ := c ^ 2 / (2 * (n : ℝ) ^ 2)
      have hint_f := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
      have hsub_l : Set.uIcc 0 (1 - h_n) ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h0_le]; exact Icc_subset_Icc_right hle1
      have hcont_p : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ p) (Icc 0 (1 - h_n)) :=
        ContinuousOn.rpow (by fun_prop) continuousOn_const
          fun x hx ↦ Or.inl (by linarith [hx.2] : 1 - x ≠ 0)
      have hint_p : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ p) volume 0 (1 - h_n) :=
        hcont_p.intervalIntegrable_of_Icc (μ := volume) h0_le
      have houter : ∫ x in (0 : ℝ)..(1 - h_n),
            (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
          C_out * (n : ℝ) ^ (2 * (α - τ - 1)) := by
        have h1 := intervalIntegral.integral_mono_on h0_le (hint_f.mono_set hsub_l)
          (hint_p.const_mul (C₃ ^ 2 * (n : ℝ)⁻¹)) (houter_pt n hn1)
        rw [intervalIntegral.integral_const_mul] at h1
        have h2 := TauCeti.integral_sub_rpow_le_of_lt_neg_one (a := (0 : ℝ)) (b := 1) hp hh0
        have hh_eq : h_n ^ (p + 1) = (c ^ 2 / 2) ^ (p + 1) * (n : ℝ) ^ (-2 * (p + 1)) := by
          have h3 : h_n = (c ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ) := by
            dsimp [h_n]; rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]; ring
          rw [h3, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le]
        have hpow_tot : (n : ℝ)⁻¹ * (n : ℝ) ^ (-2 * (p + 1)) = (n : ℝ) ^ (2 * (α - τ - 1)) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; dsimp [p]; ring
        calc _ ≤ (C₃ ^ 2 * (n : ℝ)⁻¹) * ∫ x in (0 : ℝ)..(1 - h_n), (1 - x) ^ p := h1
          _ ≤ (C₃ ^ 2 * (n : ℝ)⁻¹) * (h_n ^ (p + 1) / -(p + 1)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = C_out * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-2 * (p + 1))) := by
              rw [hh_eq]; dsimp [C_out]; ring
          _ = C_out * (n : ℝ) ^ (2 * (α - τ - 1)) := by rw [hpow_tot]
      rw [jacobiWeightedL2Rate_of_lt_add_half hgt]
      linarith

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

/-- Algebraic `1 / n`-block lower bound for the weighted Jacobi squared integral: for `-1 < α`,
`-1 < β`, and `τ ≤ α`, there exist `c₀ > 0`, `c_b > 0`, and `N₀ ≥ 1` such that for all `n ≥ N₀`
and every angular block `[a, b] ⊆ [c₀ / n, π / 2]` of length `1 / n`,
`c_b * n ^ (-2) * b ^ (2 * (τ - α)) ≤ ∫ x in cos b..cos a, (1 - x) ^ τ * P_n^{(α, β)}(x)²`. -/
theorem exists_block_le_integral_one_sub_rpow_mul_jacobiPoly_sq {α β τ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hτα : τ ≤ α) :
    ∃ c₀ c_b : ℝ, 0 < c₀ ∧ 0 < c_b ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ a b : ℝ, c₀ / (n : ℝ) ≤ a → b ≤ Real.pi / 2 → b - a = 1 / (n : ℝ) →
        c_b * (n : ℝ) ^ (-2 : ℝ) * b ^ (2 * (τ - α)) ≤
          ∫ x in (Real.cos b)..(Real.cos a),
            (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
  obtain ⟨c₀, c_u, hc₀, hc_u, N₀, hN₀, hblock⟩ :=
    exists_const_sq_le_integral_liouvilleJacobi_sq hα hβ
  let mcos : ℝ := min (1 : ℝ) ((1 / Real.sqrt 2) ^ (-2 * β))
  have hmcos : 0 < mcos := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  let κ₀ : ℝ := (2 : ℝ) ^ (τ + 1) * mcos
  have hκ₀ : 0 < κ₀ := mul_pos (Real.rpow_pos_of_pos two_pos _) hmcos
  refine ⟨c₀, κ₀ * c_u, hc₀, mul_pos hκ₀ hc_u, N₀, hN₀, fun n hn a b ha hb hba ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hab : a ≤ b := by linarith [one_div_pos.mpr hn_pos]
  have ha0 : 0 < a := lt_of_lt_of_le (div_pos hc₀ hn_pos) ha
  have hbπ : b < Real.pi := hb.trans_lt (by linarith [Real.pi_pos])
  have hsub_oo : Icc a b ⊆ Ioo 0 Real.pi := fun θ hθ ↦ ⟨ha0.trans_le hθ.1, hθ.2.trans_lt hbπ⟩
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
    (a := a) (b := b) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ) (fun θ hθ ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi (ha0.trans hθ.1) (hθ.2.trans hbπ)).le)
  have hneg_sub : ∫ x in Real.cos b..Real.cos a, g x =
      ∫ θ in a..b, Real.sin θ * g (Real.cos θ) := by
    have h1 : ∫ θ in a..b, (-Real.sin θ) • (g ∘ Real.cos) θ =
        -(∫ θ in a..b, Real.sin θ * g (Real.cos θ)) := by
      simp only [Function.comp_def, smul_eq_mul, neg_mul]; exact intervalIntegral.integral_neg
    rw [h1, intervalIntegral.integral_symm (f := g)] at hsubst
    exact (neg_inj.mp hsubst).symm
  have hu_cont : ContinuousOn (liouvilleJacobi α β n) (Icc a b) := fun θ hθ ↦
    (hasDerivAt_liouvilleJacobi α β n (hsub_oo hθ)).continuousAt.continuousWithinAt
  have hsin_cont : ContinuousOn (fun θ ↦ Real.sin θ * g (Real.cos θ)) (Icc a b) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ (by fun_prop))
    refine ContinuousOn.rpow (by fun_prop) continuousOn_const fun θ hθ ↦ ?_
    refine Or.inl (sub_pos.mpr ?_).ne'
    have hθI := hsub_oo hθ
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθI.2.le hθI.1
  have hpt : ∀ θ ∈ Icc a b,
      (κ₀ * b ^ (2 * (τ - α))) * liouvilleJacobi α β n θ ^ 2 ≤ Real.sin θ * g (Real.cos θ) :=
    fun θ hθ ↦ by
      have hθI := hsub_oo hθ
      have hs_pos := sin_half_pos_of_mem_Ioo hθI
      have hc_pos := cos_half_pos_of_mem_Ioo hθI
      have h1cos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [two_mul] using Real.sin_two_mul (θ / 2)
      have hid : Real.sin θ * g (Real.cos θ) =
          (2 : ℝ) ^ (τ + 1) * Real.sin (θ / 2) ^ (2 * (τ - α)) * Real.cos (θ / 2) ^ (-2 * β) *
            liouvilleJacobi α β n θ ^ 2 := by
        dsimp [g]; rw [liouvilleJacobi_def, mul_pow, mul_pow, hsin2, h1cos,
          Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul_natCast hs_pos.le,
          ← Real.rpow_mul_natCast hc_pos.le]
        have h2p : (2 : ℝ) * (2 : ℝ) ^ τ = (2 : ℝ) ^ (τ + 1) := by
          rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
        have hsp : Real.sin (θ / 2) * Real.sin (θ / 2) ^ ((2 : ℕ) * τ) =
            Real.sin (θ / 2) ^ (2 * (τ - α)) * Real.sin (θ / 2) ^ ((α + 1 / 2) * (2 : ℕ)) := by
          calc Real.sin (θ / 2) * Real.sin (θ / 2) ^ ((2 : ℕ) * τ)
              = Real.sin (θ / 2) ^ (1 : ℝ) * Real.sin (θ / 2) ^ ((2 : ℕ) * τ) := by
                  rw [Real.rpow_one]
            _ = Real.sin (θ / 2) ^ (1 + (2 : ℕ) * τ) := (Real.rpow_add hs_pos _ _).symm
            _ = Real.sin (θ / 2) ^ (2 * (τ - α) + (α + 1 / 2) * (2 : ℕ)) := by
                  congr 1; push_cast; ring
            _ = Real.sin (θ / 2) ^ (2 * (τ - α)) * Real.sin (θ / 2) ^ ((α + 1 / 2) * (2 : ℕ)) :=
                  Real.rpow_add hs_pos _ _
        have hcp : Real.cos (θ / 2) =
            Real.cos (θ / 2) ^ (-2 * β) * Real.cos (θ / 2) ^ ((β + 1 / 2) * (2 : ℕ)) := by
          rw [← Real.rpow_add hc_pos]
          have h1 : -2 * β + (β + 1 / 2) * ((2 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [h1, Real.rpow_one]
        calc 2 * Real.sin (θ / 2) * Real.cos (θ / 2) *
              ((2 : ℝ) ^ τ * Real.sin (θ / 2) ^ ((2 : ℕ) * τ) *
                ((jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2)
            = (2 * (2 : ℝ) ^ τ) * (Real.sin (θ / 2) * Real.sin (θ / 2) ^ ((2 : ℕ) * τ)) *
                Real.cos (θ / 2) * ((jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2 := by ring
          _ = (2 : ℝ) ^ (τ + 1) *
                (Real.sin (θ / 2) ^ (2 * (τ - α)) * Real.sin (θ / 2) ^ ((α + 1 / 2) * (2 : ℕ))) *
                (Real.cos (θ / 2) ^ (-2 * β) * Real.cos (θ / 2) ^ ((β + 1 / 2) * (2 : ℕ))) *
                ((jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2 := by
              rw [h2p, hsp]; nth_rw 1 [hcp]
          _ = _ := by ring
      have hsin_le_b : Real.sin (θ / 2) ≤ b :=
        (Real.sin_le (half_pos hθI.1).le).trans (by linarith [hθI.1, hθ.2])
      have hs_rpow : b ^ (2 * (τ - α)) ≤ Real.sin (θ / 2) ^ (2 * (τ - α)) :=
        Real.rpow_le_rpow_of_nonpos hs_pos hsin_le_b (by linarith)
      have hc_lo : 1 / Real.sqrt 2 ≤ Real.cos (θ / 2) := by
        have h1 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
          rw [one_div, eq_div_iff two_ne_zero,
            inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr two_pos).ne',
            Real.mul_self_sqrt zero_le_two]
        rw [h1, ← Real.cos_pi_div_four]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (half_pos hθI.1).le
          (by linarith [Real.pi_pos]) (by linarith [hθ.2, hb])
      have hc_rpow : mcos ≤ Real.cos (θ / 2) ^ (-2 * β) := by
        rcases le_total 0 (-2 * β) with hneg | hpos
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by positivity) hc_lo hneg)
        · exact (min_le_left _ _).trans_eq (Real.one_rpow _).symm |>.trans
            (Real.rpow_le_rpow_of_nonpos hc_pos (Real.cos_le_one _) hpos)
      rw [hid]
      have h2pos : 0 ≤ (2 : ℝ) ^ (τ + 1) := (Real.rpow_pos_of_pos two_pos _).le
      have hpre : κ₀ * b ^ (2 * (τ - α)) ≤
          (2 : ℝ) ^ (τ + 1) * Real.sin (θ / 2) ^ (2 * (τ - α)) * Real.cos (θ / 2) ^ (-2 * β) := by
        dsimp [κ₀]
        calc (2 : ℝ) ^ (τ + 1) * mcos * b ^ (2 * (τ - α))
            = (2 : ℝ) ^ (τ + 1) * b ^ (2 * (τ - α)) * mcos := by ring
          _ ≤ (2 : ℝ) ^ (τ + 1) * Real.sin (θ / 2) ^ (2 * (τ - α)) *
                Real.cos (θ / 2) ^ (-2 * β) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hs_rpow h2pos) hc_rpow hmcos.le
                (mul_nonneg h2pos (Real.rpow_nonneg hs_pos.le _))
      exact mul_le_mul_of_nonneg_right hpre (sq_nonneg _)
  have hint_mono := intervalIntegral.integral_mono_on hab
    ((hu_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hab |>.const_mul _)
    (hsin_cont.intervalIntegrable_of_Icc (μ := volume) hab) hpt
  rw [intervalIntegral.integral_const_mul, ← hneg_sub] at hint_mono
  have hb_blk := hblock n hn a b ha hb hba
  have hb_rpow_nn : 0 ≤ b ^ (2 * (τ - α)) := Real.rpow_nonneg (ha0.trans_le hab).le _
  have h2n_eq : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  calc (κ₀ * c_u) * (n : ℝ) ^ (-2 : ℝ) * b ^ (2 * (τ - α))
      = (κ₀ * b ^ (2 * (τ - α))) * (c_u / (n : ℝ) ^ 2) := by rw [h2n_eq]; ring
    _ ≤ (κ₀ * b ^ (2 * (τ - α))) * ∫ θ in a..b, liouvilleJacobi α β n θ ^ 2 :=
        mul_le_mul_of_nonneg_left hb_blk (mul_nonneg hκ₀.le hb_rpow_nn)
    _ ≤ ∫ x in Real.cos b..Real.cos a, g x := hint_mono

private lemma log_succ_sub_log_le_inv {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    continuousOn_inv₀.mono fun t ht ↦ (hm_pos.trans_le ht.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
    (f' := fun t : ℝ ↦ t⁻¹)
    (fun t ht ↦ by
      rw [uIcc_of_le hm_le] at ht
      exact Real.hasDerivAt_log (hm_pos.trans_le ht.1).ne')
    (hcont.intervalIntegrable_of_Icc (μ := volume) hm_le)
  have hmono := intervalIntegral.integral_mono_on hm_le
    (hcont.intervalIntegrable_of_Icc (μ := volume) hm_le)
    (intervalIntegrable_const (μ := (volume : Measure ℝ)))
    fun t ht ↦ inv_anti₀ hm_pos ht.1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [hftc, show (((m + 1 : ℕ) : ℝ) - (m : ℝ)) = 1 by push_cast; ring, one_mul] at hmono
  exact hmono

private lemma exists_le_integral_one_sub_rpow_mul_jacobiPoly_sq {α β τ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hτ : -1 < τ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * jacobiWeightedL2Rate α τ n ≤
        ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
  rcases lt_trichotomy α (τ + 1 / 2) with hlt | heq | hgt
  · obtain ⟨_, c_I, _, hc_I, _, hI_ev⟩ := integral_jacobiWeight_mul_Icc_isTheta hα hβ
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let m_τ : ℝ := min (1 : ℝ) ((1 / 2 : ℝ) ^ τ)
    let M_α : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ α)
    let M_β : ℝ := max (1 : ℝ) ((3 / 2 : ℝ) ^ β)
    have hm_τ : 0 < m_τ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    have hM_α : 0 < M_α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_β : 0 < M_β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let κ : ℝ := m_τ / (M_α * M_β)
    have hκ : 0 < κ := by dsimp [κ]; positivity
    refine ⟨κ * c_I, mul_pos hκ hc_I, ?_⟩
    filter_upwards [hI_ev] with n hn
    rw [jacobiWeightedL2Rate_of_lt hlt]
    have hint_f := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
    have hsub_w : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)
    have hint_w : IntervalIntegrable
        (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2)
        volume 0 (1 / 2) :=
      ((intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi hα hβ n n).mono_set
        hsub_w).congr_ae (ae_of_all _ fun x ↦ by ring)
    have hpt : ∀ x ∈ Icc (0 : ℝ) (1 / 2),
        κ * ((1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2) ≤
          (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := fun x hx ↦ by
      have h1x_lo : 1 / 2 ≤ 1 - x := by linarith [hx.2]
      have h1x_hi : 1 - x ≤ 1 := by linarith [hx.1]
      have hx1_lo : 1 ≤ 1 + x := by linarith [hx.1]
      have hx1_hi : 1 + x ≤ 3 / 2 := by linarith [hx.2]
      have hm1 : m_τ ≤ (1 - x) ^ τ := by
        rcases le_total 0 τ with h | h
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by positivity) h1x_lo h)
        · exact (min_le_left _ _).trans_eq (Real.one_rpow _).symm |>.trans
            (Real.rpow_le_rpow_of_nonpos (by positivity) h1x_hi h)
      have hM1 : (1 - x) ^ α ≤ M_α := by
        rcases le_total 0 α with h | h
        · exact (Real.rpow_le_rpow (by positivity) h1x_hi h).trans_eq (Real.one_rpow _) |>.trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by positivity) h1x_lo h).trans (le_max_right _ _)
      have hM2 : (1 + x) ^ β ≤ M_β := by
        rcases le_total 0 β with h | h
        · exact (Real.rpow_le_rpow (by positivity) hx1_hi h).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hx1_lo h).trans_eq (Real.one_rpow _)
            |>.trans (le_max_left _ _)
      have hw_le : κ * ((1 - x) ^ α * (1 + x) ^ β) ≤ (1 - x) ^ τ := by
        calc κ * ((1 - x) ^ α * (1 + x) ^ β)
            ≤ κ * (M_α * M_β) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hM1 hM2 (Real.rpow_nonneg (by positivity) _)
                  hM_α.le) hκ.le
          _ = m_τ := by dsimp [κ]; field_simp [hM_α.ne', hM_β.ne']
          _ ≤ (1 - x) ^ τ := hm1
      calc κ * ((1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2)
          = (κ * ((1 - x) ^ α * (1 + x) ^ β)) * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by ring
        _ ≤ (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 :=
            mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
    have hsub_01 : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Icc_subset_Icc_right (by norm_num)
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hint_w.const_mul κ) (hint_f.mono_set hsub_01) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsub := intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _) (sq_nonneg _)) hint_f
    calc (κ * c_I) * (n : ℝ)⁻¹ = κ * (c_I * (n : ℝ)⁻¹) := by ring
      _ ≤ κ * ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
            (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by gcongr; exact hn.1
      _ ≤ ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := hmono
      _ ≤ ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := hsub
  · obtain ⟨c₀, c_b, hc₀, hc_b, N₀, hN₀, hblock⟩ :=
      exists_block_le_integral_one_sub_rpow_mul_jacobiPoly_sq hα hβ (by linarith)
    let m₀ : ℕ := ⌈c₀⌉₊ + 1
    have hm₀_pos : 1 ≤ m₀ := by omega
    refine ⟨c_b / 4, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max N₀ (max (2 * m₀ + 4) ((m₀ + 2) ^ 2)))] with n hn
    have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_2m : 2 * m₀ + 4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_sq : (m₀ + 2) ^ 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hn1 : 1 ≤ n := le_trans hN₀ hn_N₀
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let M : ℕ := Nat.floor (Real.pi / 2 * (n : ℝ)) - m₀
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hpi_ge : (m₀ : ℝ) + 2 ≤ Real.pi / 2 * (n : ℝ) := by
      have hn_r : (2 * (m₀ : ℝ) + 4) ≤ n := by exact_mod_cast hn_2m
      nlinarith
    have hfloor_ge : m₀ + 2 ≤ Nat.floor (Real.pi / 2 * (n : ℝ)) :=
      Nat.le_floor (by exact_mod_cast hpi_ge)
    have hM_eq : m₀ + M = Nat.floor (Real.pi / 2 * (n : ℝ)) := by omega
    have hM_ge2 : 2 ≤ M := by omega
    let f_n : ℝ → ℝ := fun x ↦ (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2
    have hint_f := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
    let a_fn : ℕ → ℝ := fun k ↦ ((m₀ + k : ℕ) : ℝ) / (n : ℝ)
    have ha_pos : ∀ k, 0 < a_fn k := fun k ↦ by dsimp [a_fn]; positivity
    have ha_le_pi2 : ∀ k ≤ M, a_fn k ≤ Real.pi / 2 := fun k hk ↦ by
      dsimp [a_fn]
      have h1 : ((m₀ + k : ℕ) : ℝ) ≤ (Nat.floor (Real.pi / 2 * (n : ℝ)) : ℝ) := by
        exact_mod_cast (by omega : m₀ + k ≤ m₀ + M).trans_eq hM_eq
      exact (div_le_iff₀ hn_pos).mpr (h1.trans (Nat.floor_le (by positivity)))
    have hcos_mem : ∀ k ≤ M, Real.cos (a_fn k) ∈ Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha_pos k, Real.pi_pos], ha_le_pi2 k hk⟩,
        Real.cos_le_one _⟩
    have hcos_anti : ∀ j k, j ≤ k → k ≤ M → Real.cos (a_fn k) ≤ Real.cos (a_fn j) :=
      fun j k hjk hkM ↦ Real.cos_le_cos_of_nonneg_of_le_pi (ha_pos j).le
        ((ha_le_pi2 k hkM).trans (by linarith [Real.pi_pos]))
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₀ + j ≤ m₀ + k)) hn_pos.le)
    have hsum_blk : ∀ K ≤ M,
        ∑ k ∈ range K, ∫ x in Real.cos (a_fn (k + 1))..Real.cos (a_fn k), f_n x =
          ∫ x in Real.cos (a_fn K)..Real.cos (a_fn 0), f_n x := by
      intro K hKM
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hsub1 : Set.uIcc (Real.cos (a_fn (K + 1))) (Real.cos (a_fn K)) ⊆ Set.uIcc 0 1 := by
          rw [Set.uIcc_of_le (hcos_anti K (K + 1) (Nat.le_succ K) hKM),
            Set.uIcc_of_le zero_le_one]
          exact Icc_subset_Icc (hcos_mem (K + 1) hKM).1 (hcos_mem K (by omega)).2
        have hsub2 : Set.uIcc (Real.cos (a_fn K)) (Real.cos (a_fn 0)) ⊆ Set.uIcc 0 1 := by
          rw [Set.uIcc_of_le (hcos_anti 0 K (Nat.zero_le _) (by omega)),
            Set.uIcc_of_le zero_le_one]
          exact Icc_subset_Icc (hcos_mem K (by omega)).1 (hcos_mem 0 (Nat.zero_le _)).2
        rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
          (hint_f.mono_set hsub1) (hint_f.mono_set hsub2)]
    have hterm_ge : ∀ k ∈ range M,
        (c_b * (n : ℝ)⁻¹) * (1 / ((m₀ + k + 1 : ℕ) : ℝ)) ≤
          ∫ x in Real.cos (a_fn (k + 1))..Real.cos (a_fn k), f_n x := fun k hk ↦ by
      have hkM : k < M := Finset.mem_range.mp hk
      have ha_lo : c₀ / (n : ℝ) ≤ a_fn k := by
        dsimp [a_fn]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        exact (Nat.le_ceil c₀).trans (by exact_mod_cast (by omega : ⌈c₀⌉₊ ≤ m₀ + k))
      have hb_hi : a_fn (k + 1) ≤ Real.pi / 2 := ha_le_pi2 (k + 1) (by omega)
      have hba : a_fn (k + 1) - a_fn k = 1 / (n : ℝ) := by dsimp [a_fn]; push_cast; ring
      have hblk := hblock n hn_N₀ (a_fn k) (a_fn (k + 1)) ha_lo hb_hi hba
      have hexp : 2 * (τ - α) = -1 := by linarith
      have hn_rpow : (n : ℝ) ^ (-2 : ℝ) * (a_fn (k + 1)) ^ (-1 : ℝ) =
          (n : ℝ)⁻¹ * (1 / ((m₀ + k + 1 : ℕ) : ℝ)) := by
        dsimp [a_fn]
        rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_neg_one, inv_div,
          show ((m₀ + (k + 1) : ℕ) : ℝ) = ((m₀ + k + 1 : ℕ) : ℝ) by push_cast; ring]
        field_simp [hn_pos.ne', (by positivity : (0 : ℝ) < ((m₀ + k + 1 : ℕ) : ℝ))]
      rw [hexp] at hblk
      refine hblk.trans_eq' ?_
      rw [mul_assoc, hn_rpow]; ring
    have hlog_sub_ge : (1 / 2 : ℝ) * Real.log n ≤
        Real.log ((m₀ + M + 1 : ℕ) : ℝ) - Real.log ((m₀ + 1 : ℕ) : ℝ) := by
      have hpi2_sub : Real.pi / 2 * (n : ℝ) ≤ ((m₀ + M + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.pi / 2 * (n : ℝ))
        have heq_cast :
            ((m₀ + M + 1 : ℕ) : ℝ) = (Nat.floor (Real.pi / 2 * (n : ℝ)) : ℝ) + 1 := by
          exact_mod_cast (by omega : m₀ + M + 1 = Nat.floor (Real.pi / 2 * (n : ℝ)) + 1)
        linarith
      have hm1_sq : ((m₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
        have h1 : ((m₀ + 1 : ℕ) : ℝ) ≤ ((m₀ + 2 : ℕ) : ℝ) :=
          by exact_mod_cast (by omega : m₀ + 1 ≤ m₀ + 2)
        have h2 : ((m₀ + 2 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn_sq
        nlinarith
      have hratio : Real.sqrt (n : ℝ) ≤ ((m₀ + M + 1 : ℕ) : ℝ) / ((m₀ + 1 : ℕ) : ℝ) := by
        have hsqrt_le : ((m₀ + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ))]
          exact Real.sqrt_le_sqrt hm1_sq
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ))]
        calc Real.sqrt (n : ℝ) * ((m₀ + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          _ ≤ Real.pi / 2 * (n : ℝ) := by nlinarith
          _ ≤ ((m₀ + M + 1 : ℕ) : ℝ) := hpi2_sub
      have hlog_r := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hratio
      rw [Real.log_sqrt hn_pos.le, Real.log_div (by positivity) (by positivity)] at hlog_r
      linarith
    have hharm : Real.log ((m₀ + M + 1 : ℕ) : ℝ) - Real.log ((m₀ + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ range M, (1 / ((m₀ + k + 1 : ℕ) : ℝ)) := by
      have htele : ∀ K : ℕ,
          Real.log ((m₀ + K + 1 : ℕ) : ℝ) - Real.log ((m₀ + 1 : ℕ) : ℝ) ≤
            ∑ k ∈ range K, (1 / ((m₀ + k + 1 : ℕ) : ℝ)) := fun K ↦ by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, one_div]
          have hstep := log_succ_sub_log_le_inv (m := m₀ + K + 1) (by omega)
          rw [show m₀ + K + 1 + 1 = m₀ + (K + 1) + 1 by omega] at hstep
          linarith
      exact htele M
    have hsum_ge : (c_b / 2) * ((n : ℝ)⁻¹ * Real.log n) ≤
        ∑ k ∈ range M, ∫ x in Real.cos (a_fn (k + 1))..Real.cos (a_fn k), f_n x :=
      calc (c_b / 2) * ((n : ℝ)⁻¹ * Real.log n)
          = (c_b * (n : ℝ)⁻¹) * ((1 / 2 : ℝ) * Real.log n) := by ring
        _ ≤ (c_b * (n : ℝ)⁻¹) *
              (Real.log ((m₀ + M + 1 : ℕ) : ℝ) - Real.log ((m₀ + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sub_ge (by positivity)
        _ ≤ (c_b * (n : ℝ)⁻¹) * ∑ k ∈ range M, (1 / ((m₀ + k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = ∑ k ∈ range M, (c_b * (n : ℝ)⁻¹) * (1 / ((m₀ + k + 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ range M, ∫ x in Real.cos (a_fn (k + 1))..Real.cos (a_fn k), f_n x :=
            Finset.sum_le_sum hterm_ge
    have hmono_01 :
        ∫ x in Real.cos (a_fn M)..Real.cos (a_fn 0), f_n x ≤ ∫ x in (0 : ℝ)..1, f_n x :=
      intervalIntegral.integral_mono_interval (hcos_mem M le_rfl).1
        (hcos_anti 0 M (Nat.zero_le M) le_rfl) (hcos_mem 0 (Nat.zero_le M)).2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _) (sq_nonneg _)) hint_f
    rw [jacobiWeightedL2Rate_of_eq_add_half heq]
    have hlog_nn : 0 ≤ (n : ℝ)⁻¹ * Real.log n :=
      mul_nonneg (by positivity) (Real.log_natCast_nonneg n)
    exact (by nlinarith : (c_b / 4) * ((n : ℝ)⁻¹ * Real.log n) ≤
      (c_b / 2) * ((n : ℝ)⁻¹ * Real.log n)).trans
        (hsum_ge.trans ((hsum_blk M le_rfl).symm ▸ hmono_01))
  · obtain ⟨c₀, c_b, hc₀, hc_b, N₀, hN₀, hblock⟩ :=
      exists_block_le_integral_one_sub_rpow_mul_jacobiPoly_sq hα hβ (by linarith)
    let m₀ : ℕ := ⌈c₀⌉₊ + 1
    let c_sup : ℝ := c_b * ((m₀ + 1 : ℕ) : ℝ) ^ (2 * (τ - α))
    have hc_sup : 0 < c_sup := by dsimp [c_sup]; positivity
    refine ⟨c_sup, hc_sup, ?_⟩
    filter_upwards [eventually_ge_atTop (max N₀ (2 * m₀ + 4))] with n hn
    have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_2m : 2 * m₀ + 4 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := le_trans hN₀ hn_N₀
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let a : ℝ := (m₀ : ℝ) / (n : ℝ)
    let b : ℝ := ((m₀ + 1 : ℕ) : ℝ) / (n : ℝ)
    have ha_lo : c₀ / (n : ℝ) ≤ a := div_le_div_of_nonneg_right
      ((Nat.le_ceil c₀).trans (by exact_mod_cast (by omega : ⌈c₀⌉₊ ≤ m₀))) hn_pos.le
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hb_hi : b ≤ Real.pi / 2 := by
      have hn_r : (2 * (m₀ : ℝ) + 4) ≤ n := by exact_mod_cast hn_2m
      exact (div_le_iff₀ hn_pos).mpr (by push_cast; nlinarith)
    have hba : b - a = 1 / (n : ℝ) := by dsimp [a, b]; push_cast; ring
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hab : a ≤ b := by linarith [one_div_pos.mpr hn_pos]
    have hmono_01 : ∫ x in Real.cos b..Real.cos a,
          (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 :=
      intervalIntegral.integral_mono_interval
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb_pos, Real.pi_pos], hb_hi⟩)
        (Real.cos_le_cos_of_nonneg_of_le_pi ha_pos.le (hb_hi.trans (by linarith [Real.pi_pos]))
          hab) (Real.cos_le_one a)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _) (sq_nonneg _))
        (intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n)
    have hblk := hblock n hn_N₀ a b ha_lo hb_hi hba
    have hpow : (n : ℝ) ^ (-2 : ℝ) * b ^ (2 * (τ - α)) =
        ((m₀ + 1 : ℕ) : ℝ) ^ (2 * (τ - α)) * (n : ℝ) ^ (2 * (α - τ - 1)) := by
      dsimp [b]
      rw [Real.div_rpow (by positivity) hn_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hn_pos.le, mul_left_comm, ← Real.rpow_add hn_pos]
      congr 2; ring
    rw [jacobiWeightedL2Rate_of_lt_add_half hgt]
    calc c_sup * (n : ℝ) ^ (2 * (α - τ - 1))
        = c_b * ((n : ℝ) ^ (-2 : ℝ) * b ^ (2 * (τ - α))) := by
          rw [hpow]; dsimp [c_sup]; ring
      _ ≤ ∫ x in Real.cos b..Real.cos a,
            (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
          rw [← mul_assoc]; exact hblk
      _ ≤ ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := hmono_01

/-! ### Main two-sided `Θ`-asymptotics on `[0, 1]`, `[-1, 0]`, and `[-1, 1]` -/

/-- One-sided Szegő weighted `L²` asymptotics on `[0, 1]`: for `-1 < α`, `-1 < β`, and `-1 < τ`,
the integral `∫ x in 0..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2` is
`Θ(jacobiWeightedL2Rate α τ n)`. -/
theorem integral_one_sub_rpow_mul_jacobiPoly_sq_isTheta {α β τ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hτ : -1 < τ) :
    ((fun n : ℕ ↦ ∫ x in (0 : ℝ)..1,
        (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2) =Θ[atTop]
      jacobiWeightedL2Rate α τ) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * jacobiWeightedL2Rate α τ n ≤
        ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C * jacobiWeightedL2Rate α τ n := by
  obtain ⟨c, hc, hlo⟩ := exists_le_integral_one_sub_rpow_mul_jacobiPoly_sq hα hβ hτ
  obtain ⟨C, hC, hhi⟩ := exists_integral_one_sub_rpow_mul_jacobiPoly_sq_le hα hβ hτ
  refine isTheta_of_bounds ?_ ⟨c, C, hc, hC, ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact jacobiWeightedL2Rate_pos α τ hn
  · filter_upwards [hlo, hhi] with n hn1 hn2
    exact ⟨hn1, hn2⟩

/-- Left-edge Szegő weighted `L²` asymptotics on `[-1, 0]`: for `-1 < α`, `-1 < β`, and `-1 < ξ`,
`∫ x in (-1)..0, (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2` is
`Θ(jacobiWeightedL2Rate β ξ n)`. -/
theorem integral_one_add_rpow_mul_jacobiPoly_sq_Icc_neg_one_zero_isTheta {α β ξ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hξ : -1 < ξ) :
    ((fun n : ℕ ↦ ∫ x in (-1 : ℝ)..0,
        (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) =Θ[atTop]
      jacobiWeightedL2Rate β ξ) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * jacobiWeightedL2Rate β ξ n ≤
        ∫ x in (-1 : ℝ)..0, (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in (-1 : ℝ)..0, (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C * jacobiWeightedL2Rate β ξ n := by
  have heq : ∀ n : ℕ,
      (∫ x in (-1 : ℝ)..0, (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ ξ * ((jacobiPoly ℝ β α n).eval x) ^ 2 := fun n ↦ by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) (a := 0) (b := 1)
    rw [neg_zero] at hcomp
    refine hcomp.symm.trans (intervalIntegral.integral_congr fun x _ ↦ ?_)
    have hev := jacobiPoly_eval_neg ℝ α β n x
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hev, mul_pow, hsq, one_mul, show 1 + -x = 1 - x by ring]
  simp_rw [heq]
  exact integral_one_sub_rpow_mul_jacobiPoly_sq_isTheta hβ hα hξ

/-- Two-weight Szegő weighted `L²` asymptotics on `[-1, 1]`: for `-1 < α`, `-1 < β`, `-1 < τ`,
and `-1 < ξ`, `∫ x in (-1)..1, (1 - x) ^ τ * (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2` is
`Θ(jacobiWeightedL2Rate α τ n + jacobiWeightedL2Rate β ξ n)`. -/
theorem integral_jacobiWeight_mul_jacobiPoly_sq_isTheta {α β τ ξ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hτ : -1 < τ) (hξ : -1 < ξ) :
    ((fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ τ * (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) =Θ[atTop]
      fun n : ℕ ↦ jacobiWeightedL2Rate α τ n + jacobiWeightedL2Rate β ξ n) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (jacobiWeightedL2Rate α τ n + jacobiWeightedL2Rate β ξ n) ≤
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ τ * (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ τ * (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C * (jacobiWeightedL2Rate α τ n + jacobiWeightedL2Rate β ξ n) := by
  obtain ⟨_, c₁, C₁, hc₁, hC₁, hR⟩ := integral_one_sub_rpow_mul_jacobiPoly_sq_isTheta hα hβ hτ
  obtain ⟨_, c₂, C₂, hc₂, hC₂, hL⟩ :=
    integral_one_add_rpow_mul_jacobiPoly_sq_Icc_neg_one_zero_isTheta hα hβ hξ
  let m_ξ : ℝ := min (1 : ℝ) ((2 : ℝ) ^ ξ)
  let M_ξ : ℝ := max (1 : ℝ) ((2 : ℝ) ^ ξ)
  let m_τ : ℝ := min (1 : ℝ) ((2 : ℝ) ^ τ)
  let M_τ : ℝ := max (1 : ℝ) ((2 : ℝ) ^ τ)
  have hm_ξ : 0 < m_ξ := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  have hM_ξ : 0 < M_ξ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm_τ : 0 < m_τ := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  have hM_τ : 0 < M_τ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := min (m_ξ * c₁) (m_τ * c₂)
  let C : ℝ := max (M_ξ * C₁) (M_τ * C₂)
  have hc : 0 < c := lt_min (mul_pos hm_ξ hc₁) (mul_pos hm_τ hc₂)
  have hC : 0 < C := lt_of_lt_of_le (mul_pos hM_ξ hC₁) (le_max_left _ _)
  refine isTheta_of_bounds ?_ ⟨c, C, hc, hC, ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact add_pos (jacobiWeightedL2Rate_pos α τ hn) (jacobiWeightedL2Rate_pos β ξ hn)
  · filter_upwards [hR, hL] with n hnR hnL
    let F : ℝ → ℝ := fun x ↦ (1 - x) ^ τ * (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2
    have hsq_cont : ContinuousOn (fun x : ℝ ↦ ((jacobiPoly ℝ α β n).eval x) ^ 2)
        (Set.Icc (-1) 1) := by fun_prop
    have hF_int : IntervalIntegrable F volume (-1) 1 :=
      intervalIntegrable_jacobiWeight_mul hτ hξ hsq_cont
    have hsub_L : Set.uIcc (-1 : ℝ) 0 ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right zero_le_one
    have hsub_R : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_left (by norm_num)
    have hF_L : IntervalIntegrable F volume (-1) 0 := hF_int.mono_set hsub_L
    have hF_R : IntervalIntegrable F volume 0 1 := hF_int.mono_set hsub_R
    have hsplit : ∫ x in (-1 : ℝ)..1, F x =
        (∫ x in (-1 : ℝ)..0, F x) + ∫ x in (0 : ℝ)..1, F x :=
      (intervalIntegral.integral_add_adjacent_intervals hF_L hF_R).symm
    have hR_int := intervalIntegrable_one_sub_rpow_mul_jacobiPoly_sq (α := α) (β := β) hτ n
    have hL_int : IntervalIntegrable
        (fun x : ℝ ↦ (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) volume (-1) 0 :=
      ((TauCeti.intervalIntegrable_sub_const_rpow hξ (-1) (-1) 0).congr_ae
        (ae_of_all _ fun x ↦ by simp [sub_neg_eq_add, add_comm])).mul_continuousOn
          ((jacobiPoly ℝ α β n).continuous.pow 2).continuousOn
    have hbound_12 : ∀ r u : ℝ, 1 ≤ u → u ≤ 2 →
        min (1 : ℝ) ((2 : ℝ) ^ r) ≤ u ^ r ∧ u ^ r ≤ max (1 : ℝ) ((2 : ℝ) ^ r) := fun r u h1 h2 ↦
      ⟨by rcases le_total 0 r with hr | hr
          · exact (min_le_left _ _).trans_eq (Real.one_rpow _).symm |>.trans
              (Real.rpow_le_rpow zero_le_one h1 hr)
          · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) h2 hr),
       by rcases le_total 0 r with hr | hr
          · exact (Real.rpow_le_rpow (by linarith) h2 hr).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (by linarith) h1 hr).trans_eq (Real.one_rpow _)
              |>.trans (le_max_left _ _)⟩
    have hR_mono_lo : m_ξ * ∫ x in (0 : ℝ)..1,
          (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, F x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one (hR_int.const_mul m_ξ) hF_R
        fun x hx ↦ ?_
      have hm1 := (hbound_12 ξ (1 + x) (by linarith [hx.1]) (by linarith [hx.2])).1
      have hnn := mul_nonneg (Real.rpow_nonneg (by linarith [hx.2] : 0 ≤ 1 - x) τ)
        (sq_nonneg ((jacobiPoly ℝ α β n).eval x))
      calc m_ξ * ((1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2)
          ≤ (1 + x) ^ ξ * ((1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2) :=
              mul_le_mul_of_nonneg_right hm1 hnn
        _ = F x := by dsimp [F]; ring
    have hR_mono_hi : ∫ x in (0 : ℝ)..1, F x ≤
        M_ξ * ∫ x in (0 : ℝ)..1, (1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one hF_R (hR_int.const_mul M_ξ)
        fun x hx ↦ ?_
      have hM1 := (hbound_12 ξ (1 + x) (by linarith [hx.1]) (by linarith [hx.2])).2
      have hnn := mul_nonneg (Real.rpow_nonneg (by linarith [hx.2] : 0 ≤ 1 - x) τ)
        (sq_nonneg ((jacobiPoly ℝ α β n).eval x))
      calc F x = (1 + x) ^ ξ * ((1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2) := by
              dsimp [F]; ring
        _ ≤ M_ξ * ((1 - x) ^ τ * ((jacobiPoly ℝ α β n).eval x) ^ 2) :=
              mul_le_mul_of_nonneg_right hM1 hnn
    have hL_mono_lo : m_τ * ∫ x in (-1 : ℝ)..0,
          (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ ∫ x in (-1 : ℝ)..0, F x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0) (hL_int.const_mul m_τ)
        hF_L fun x hx ↦ ?_
      have hm1 := (hbound_12 τ (1 - x) (by linarith [hx.2]) (by linarith [hx.1])).1
      have hnn := mul_nonneg (Real.rpow_nonneg (by linarith [hx.1] : 0 ≤ 1 + x) ξ)
        (sq_nonneg ((jacobiPoly ℝ α β n).eval x))
      calc m_τ * ((1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2)
          ≤ (1 - x) ^ τ * ((1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) :=
              mul_le_mul_of_nonneg_right hm1 hnn
        _ = F x := by dsimp [F]; ring
    have hL_mono_hi : ∫ x in (-1 : ℝ)..0, F x ≤
        M_τ * ∫ x in (-1 : ℝ)..0, (1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0) hF_L
        (hL_int.const_mul M_τ) fun x hx ↦ ?_
      have hM1 := (hbound_12 τ (1 - x) (by linarith [hx.2]) (by linarith [hx.1])).2
      have hnn := mul_nonneg (Real.rpow_nonneg (by linarith [hx.1] : 0 ≤ 1 + x) ξ)
        (sq_nonneg ((jacobiPoly ℝ α β n).eval x))
      calc F x = (1 - x) ^ τ * ((1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) := by
              dsimp [F]; ring
        _ ≤ M_τ * ((1 + x) ^ ξ * ((jacobiPoly ℝ α β n).eval x) ^ 2) :=
              mul_le_mul_of_nonneg_right hM1 hnn
    have hrate_nn : ∀ a b : ℝ, 0 ≤ jacobiWeightedL2Rate a b n := fun a b ↦ by
      rcases lt_trichotomy a (b + 1 / 2) with h | h | h
      · rw [jacobiWeightedL2Rate_of_lt h]; positivity
      · rw [jacobiWeightedL2Rate_of_eq_add_half h]
        exact mul_nonneg (by positivity) (Real.log_natCast_nonneg n)
      · rw [jacobiWeightedL2Rate_of_lt_add_half h]; positivity
    have hR_nn := hrate_nn α τ
    have hL_nn := hrate_nn β ξ
    refine ⟨?_, ?_⟩
    · have h1 : c * jacobiWeightedL2Rate α τ n ≤ (m_ξ * c₁) * jacobiWeightedL2Rate α τ n :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hR_nn
      have h2 : c * jacobiWeightedL2Rate β ξ n ≤ (m_τ * c₂) * jacobiWeightedL2Rate β ξ n :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hL_nn
      have h3 : (m_ξ * c₁) * jacobiWeightedL2Rate α τ n ≤ ∫ x in (0 : ℝ)..1, F x := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hnR.1 hm_ξ.le).trans hR_mono_lo
      have h4 : (m_τ * c₂) * jacobiWeightedL2Rate β ξ n ≤ ∫ x in (-1 : ℝ)..0, F x := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hnL.1 hm_τ.le).trans hL_mono_lo
      rw [hsplit, mul_add]; linarith
    · have h1 : (M_ξ * C₁) * jacobiWeightedL2Rate α τ n ≤ C * jacobiWeightedL2Rate α τ n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nn
      have h2 : (M_τ * C₂) * jacobiWeightedL2Rate β ξ n ≤ C * jacobiWeightedL2Rate β ξ n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hL_nn
      have h3 : ∫ x in (0 : ℝ)..1, F x ≤ (M_ξ * C₁) * jacobiWeightedL2Rate α τ n := by
        rw [mul_assoc]; exact hR_mono_hi.trans (mul_le_mul_of_nonneg_left hnR.2 hM_ξ.le)
      have h4 : ∫ x in (-1 : ℝ)..0, F x ≤ (M_τ * C₂) * jacobiWeightedL2Rate β ξ n := by
        rw [mul_assoc]; exact hL_mono_hi.trans (mul_le_mul_of_nonneg_left hnL.2 hM_τ.le)
      rw [hsplit, mul_add]; linarith

/-! ### Critical and supercritical concrete witnesses -/

/-- Critical Legendre witness (`α = 0, β = 0, τ = -1 / 2`): the integral
`∫ x in 0..1, (1 - x) ^ (-1 / 2) * P_n(x)²` is `Θ(n⁻¹ * Real.log n)` and is not `O(n⁻¹)`. -/
theorem integral_one_sub_rpow_mul_legendre_sq_critical :
    ((fun n : ℕ ↦ ∫ x in (0 : ℝ)..1,
        (1 - x) ^ (-(1 / 2 : ℝ)) * ((jacobiPoly ℝ 0 0 n).eval x) ^ 2) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n) ∧
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∫ x in (0 : ℝ)..1, (1 - x) ^ (-(1 / 2 : ℝ)) * ((jacobiPoly ℝ 0 0 n).eval x) ^ 2 ≤
        C * (n : ℝ)⁻¹ := by
  have hth := integral_one_sub_rpow_mul_jacobiPoly_sq_isTheta
    (α := 0) (β := 0) (τ := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : jacobiWeightedL2Rate (0 : ℝ) (-(1 / 2 : ℝ)) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n := by
    funext n; exact jacobiWeightedL2Rate_of_eq_add_half (by norm_num) n
  rw [heq] at hth
  refine ⟨hth.1, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨c, _, hc, _, hbounds⟩ := hth.2
  have hlog : ∀ᶠ n : ℕ in atTop, C < c * Real.log n :=
    (Filter.Tendsto.const_mul_atTop hc
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop C
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (hC.and (hbounds.and hlog))).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hle : (c * Real.log n) * (n : ℝ)⁻¹ ≤ C * (n : ℝ)⁻¹ :=
    calc (c * Real.log n) * (n : ℝ)⁻¹ = c * ((n : ℝ)⁻¹ * Real.log n) := by ring
      _ ≤ ∫ x in (0 : ℝ)..1,
            (1 - x) ^ (-(1 / 2 : ℝ)) * ((jacobiPoly ℝ 0 0 n).eval x) ^ 2 := hn3.1
      _ ≤ C * (n : ℝ)⁻¹ := hn2
  linarith [le_of_mul_le_mul_right hle (inv_pos.mpr hn_pos)]

/-- Supercritical witness (`α = 1, β = 0, τ = 0`): the unweighted `L²([0, 1])` integral of
`P_n^{(1, 0)}(x)²` is `Θ(1)`. -/
theorem integral_one_sub_rpow_mul_jacobiPoly_sq_supercritical :
    (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1,
        (1 - x) ^ (0 : ℝ) * ((jacobiPoly ℝ 1 0 n).eval x) ^ 2) =Θ[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
  have hth := integral_one_sub_rpow_mul_jacobiPoly_sq_isTheta
    (α := 1) (β := 0) (τ := 0) (by norm_num) (by norm_num) (by norm_num)
  have heq : jacobiWeightedL2Rate (1 : ℝ) (0 : ℝ) = fun _ : ℕ ↦ (1 : ℝ) := by
    funext n; rw [jacobiWeightedL2Rate_of_lt_add_half (by norm_num)]; simp
  rw [heq] at hth
  exact hth.1

end Polynomial
