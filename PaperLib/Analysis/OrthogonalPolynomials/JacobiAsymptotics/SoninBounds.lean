module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.LiouvilleEnergy

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Szegő Pointwise Jacobi Bounds and Sharpness Witnesses via Sonin Energy

Proves Szegő's Theorem 7.32.2 pointwise bounds on `[0, 1]` and `[-1, 0]` for classical Jacobi
polynomials `Polynomial.jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) and their derivatives, together
with concrete positive and sharpness witnesses at `x = 1` and `x = 0`, building on the Liouville
energy `O(n⁻¹)` estimate in
`PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.LiouvilleEnergy`.

## Main declarations

* `Polynomial.abs_eval_jacobiPoly_cos_le_of_mem_Icc`, `Polynomial.jacobiSoninEnergy_cos_le_at`.
* `Polynomial.abs_eval_jacobiPoly_le_of_lt_neg_half`,
  `Polynomial.abs_eval_jacobiPoly_cos_le_of_ge_neg_half`,
  `Polynomial.abs_eval_jacobiPoly_le_of_ge_neg_half`,
  `Polynomial.abs_eval_jacobiPoly_le_of_lt_neg_half_left`,
  `Polynomial.abs_eval_jacobiPoly_neg_cos_le_of_ge_neg_half`,
  `Polynomial.abs_eval_jacobiPoly_le_of_ge_neg_half_left`,
  `Polynomial.abs_eval_derivative_jacobiPoly_cos_le`,
  `Polynomial.abs_eval_derivative_jacobiPoly_le`.
* `Polynomial.eval_one_jacobiPoly_zero_zero`, `Polynomial.eval_one_jacobiPoly_one_one`,
  `Polynomial.eval_zero_jacobiPoly_even`,
  `Polynomial.exists_const_mul_rpow_le_abs_eval_zero_jacobiPoly_even`,
  `Polynomial.not_exists_abs_eval_zero_jacobiPoly_le_rpow_of_lt_neg_half`.

## References

* Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette, *Only
  Tails Matter: Average-Case Universality and Robustness in the Convex Regime*, arXiv:2206.09901
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat

namespace Polynomial

/-! ### Exterior-angle pointwise Jacobi bound on `[c / n, π / 2]` -/

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma div_le_of_ceil_add_one_le {c d : ℝ} {n : ℕ} (hd : 0 < d)
    (hn : ⌈c / d⌉₊ + 1 ≤ n) : c / (n : ℝ) ≤ d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : c / d ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.le_add_right _ 1).trans hn)
  exact (div_le_iff₀ hn_pos).mpr ((div_le_iff₀ hd).mp h1 |>.trans_eq (mul_comm _ _))

private lemma sin_half_ge_div_pi {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    θ / Real.pi ≤ Real.sin (θ / 2) := by
  calc θ / Real.pi = 2 / Real.pi * (θ / 2) := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.sin (θ / 2) := Real.mul_le_sin (div_nonneg h0 zero_le_two) (by linarith)

private lemma abs_sin_half_rpow_inv_le {θ : ℝ} (h0 : 0 < θ) (hpi : θ ≤ Real.pi / 2) (p : ℝ) :
    (Real.sin (θ / 2)) ^ (-p) ≤ max (Real.pi ^ p) ((2 : ℝ) ^ p) * θ ^ (-p) := by
  have hs_pos := Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos])
  have hs_lo := sin_half_ge_div_pi h0.le (by linarith [Real.pi_pos])
  rcases le_total 0 p with hp | hp
  · calc _ ≤ (θ / Real.pi) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (div_pos h0 Real.pi_pos) hs_lo (neg_nonpos.mpr hp)
      _ = Real.pi ^ p * θ ^ (-p) := by
          rw [Real.div_rpow h0.le Real.pi_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg Real.pi_pos.le, neg_neg, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h0.le _)
  · calc _ ≤ (θ / 2) ^ (-p) :=
          Real.rpow_le_rpow hs_pos.le (Real.sin_le (half_pos h0).le) (neg_nonneg.mpr hp)
      _ = (2 : ℝ) ^ p * θ ^ (-p) := by
          rw [Real.div_rpow h0.le zero_le_two, div_eq_mul_inv,
            ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h0.le _)

/-- Exterior-angle pointwise Jacobi bound on `[c / n, π / 2]` for `-1 < α` and `-1 < β`. -/
theorem abs_eval_jacobiPoly_cos_le_of_mem_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ θ ∈ Icc (c / (n : ℝ)) (Real.pi / 2),
        |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤
          C * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c₁, _, hc₁, _, Nq, _, hQ_all⟩ := exists_jacobiLiouvilleQ_lower_and_gronwall_bound α β
  obtain ⟨c₂, CE, hc₂, hCE, NE, _, hE_all⟩ := jacobiLiouvilleEnergy_le_of_mem_Icc hα hβ
  let c := max c₁ c₂; let N₀ := max Nq (max NE (⌈c / (Real.pi / 4)⌉₊ + 1))
  let Ccos := max 1 ((Real.sqrt 2) ^ (β + 1 / 2))
  let Csin := max (Real.pi ^ (α + 1 / 2)) ((2 : ℝ) ^ (α + 1 / 2))
  have hCcos : 0 < Ccos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCsin : 0 < Csin := lt_of_lt_of_le (Real.rpow_pos_of_pos Real.pi_pos _) (le_max_left _ _)
  refine ⟨c, Csin * Ccos * Real.sqrt CE, lt_of_lt_of_le hc₁ (le_max_left _ _), by positivity, N₀,
    by omega, fun n hn θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcn_pi : c / (n : ℝ) < Real.pi / 2 :=
    (div_le_of_ceil_add_one_le (by positivity : 0 < Real.pi / 4)
      (le_trans (le_trans (le_max_right NE _) (le_max_right _ _)) hn)).trans_lt
      (by linarith [Real.pi_pos])
  have hθ_c1 : c₁ / (n : ℝ) ≤ θ :=
    (div_le_div_of_nonneg_right (le_max_left c₁ c₂) hn_pos.le).trans hθ.1
  have hθ_c2 : c₂ / (n : ℝ) ≤ θ :=
    (div_le_div_of_nonneg_right (le_max_right c₁ c₂) hn_pos.le).trans hθ.1
  have hθ_pi1 : θ ≤ Real.pi - c₁ / (n : ℝ) := by
    have := (div_le_div_of_nonneg_right (le_max_left c₁ c₂) hn_pos.le).trans_lt hcn_pi
    linarith [hθ.2]
  have hθ_pi2 : θ ≤ Real.pi - c₂ / (n : ℝ) := by
    have := (div_le_div_of_nonneg_right (le_max_right c₁ c₂) hn_pos.le).trans_lt hcn_pi
    linarith [hθ.2]
  have hQ_pos : 0 ≤ jacobiLiouvilleQ α β n θ := by
    obtain ⟨_, hQ_lo, _, _⟩ := hQ_all n (le_trans (le_max_left _ _) hn)
    linarith [hQ_lo θ ⟨hθ_c1, hθ_pi1⟩, sq_pos_of_pos hn_pos]
  have hu_le : |liouvilleJacobi α β n θ| ≤ Real.sqrt CE * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq := Real.sqrt_le_sqrt ((sq_liouvilleJacobi_le_energy hQ_pos).trans
      (hE_all n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) θ ⟨hθ_c2, hθ_pi2⟩))
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div hCE.le, div_eq_mul_inv, Real.sqrt_eq_rpow (n : ℝ),
      ← Real.rpow_neg hn_pos.le] at hsq
    exact hsq
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos (lt_of_lt_of_le hc₁ (le_max_left _ _)) hn_pos) hθ.1
  have hθI : θ ∈ Ioo 0 Real.pi := ⟨hθ_pos, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hs_pos := sin_half_pos_of_mem_Ioo hθI; have hc_pos := cos_half_pos_of_mem_Ioo hθI
  have hc_lo : 1 / Real.sqrt 2 ≤ Real.cos (θ / 2) := by
    have h1 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [one_div, eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr two_pos).ne',
        Real.mul_self_sqrt zero_le_two]
    rw [h1, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (half_pos hθ_pos).le (by linarith [Real.pi_pos])
      (by linarith [hθ.2])
  have hcos_inv_le : Real.cos (θ / 2) ^ (-(β + 1 / 2)) ≤ Ccos := by
    rcases le_total 0 (β + 1 / 2) with hb | hb
    · calc _ ≤ (1 / Real.sqrt 2) ^ (-(β + 1 / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hc_lo (neg_nonpos.mpr hb)
        _ = (Real.sqrt 2) ^ (β + 1 / 2) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (Real.sqrt_nonneg 2)]; ring_nf
        _ ≤ Ccos := le_max_right _ _
    · exact (Real.rpow_le_rpow hc_pos.le (Real.cos_le_one _) (neg_nonneg.mpr hb)).trans_eq
        (Real.one_rpow _) |>.trans (le_max_left _ _)
  have hP_eq : |(jacobiPoly ℝ α β n).eval (Real.cos θ)| =
      Real.sin (θ / 2) ^ (-(α + 1 / 2)) * Real.cos (θ / 2) ^ (-(β + 1 / 2)) *
        |liouvilleJacobi α β n θ| := by
    rw [liouvilleJacobi_def, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hc_pos _), Real.rpow_neg hs_pos.le, Real.rpow_neg hc_pos.le]
    field_simp [(Real.rpow_pos_of_pos hs_pos _).ne', (Real.rpow_pos_of_pos hc_pos _).ne']
  rw [hP_eq]
  calc _ ≤ (Csin * θ ^ (-(α + 1 / 2))) * Ccos * (Real.sqrt CE * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul (mul_le_mul (abs_sin_half_rpow_inv_le hθ_pos hθ.2 (α + 1 / 2)) hcos_inv_le
          (Real.rpow_nonneg hc_pos.le _) (by positivity)) hu_le (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### Szegő Theorem 7.32.2 pointwise bounds, left-half bounds, and derivative bounds -/

private lemma jacobiLiouvilleQ_le_at (α β : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → jacobiLiouvilleQ α β n θ₀ ≤ C * (n : ℝ) ^ 2 := by
  let C := (1 + |α + β + 1| / 2) ^ 2 + |1 / 4 - α ^ 2| / (4 * Real.sin (θ₀ / 2) ^ 2) +
    |1 / 4 - β ^ 2| / (4 * Real.cos (θ₀ / 2) ^ 2) + 1
  have hs := sin_half_pos_of_mem_Ioo hθ₀; have hc := cos_half_pos_of_mem_Ioo hθ₀
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((n : ℝ) + (α + β + 1) / 2) ^ 2 ≤ (1 + |α + β + 1| / 2) ^ 2 * (n : ℝ) ^ 2 := by
    have hle : |(n : ℝ) + (α + β + 1) / 2| ≤ (1 + |α + β + 1| / 2) * (n : ℝ) := by
      calc _ ≤ (n : ℝ) + |(α + β + 1) / 2| := by
            simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)] using
              abs_add_le (n : ℝ) ((α + β + 1) / 2)
        _ = (n : ℝ) + |α + β + 1| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ _ := by nlinarith [abs_nonneg (α + β + 1)]
    calc _ = |(n : ℝ) + (α + β + 1) / 2| ^ 2 := (sq_abs _).symm
      _ ≤ _ := by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hterm : ∀ (γ : ℝ) {s : ℝ}, 0 < s → (1 / 4 - γ ^ 2) / (4 * s ^ 2) ≤
      (|1 / 4 - γ ^ 2| / (4 * s ^ 2)) * (n : ℝ) ^ 2 := fun γ s hs0 ↦ by
    have hle := div_le_div_of_nonneg_right (le_abs_self (1 / 4 - γ ^ 2))
      (by positivity : 0 ≤ 4 * s ^ 2)
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc _ ≤ (|1 / 4 - γ ^ 2| / (4 * s ^ 2)) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hn_sq (by positivity)
  rw [jacobiLiouvilleQ_def]; dsimp [C]
  linarith [hterm α hs, hterm β hc, show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]

/-- Interior-angle `O(n⁻¹)` upper bound on `jacobiSoninEnergy α β n (Real.cos θ₀)` for
`-1 < α`, `-1 < β`, and `θ₀ ∈ (0, π / 2)`. -/
theorem jacobiSoninEnergy_cos_le_at {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2)) :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      jacobiSoninEnergy α β n (Real.cos θ₀) ≤ C / (n : ℝ) := by
  obtain ⟨c, CE, _, hCE, NE, _, hE⟩ := jacobiLiouvilleEnergy_le_of_mem_Icc hα hβ
  obtain ⟨cQ, _, hcQ, _, NQ, _, hQ_all⟩ := exists_jacobiLiouvilleQ_lower_and_gronwall_bound α β
  have hθI : θ₀ ∈ Ioo 0 Real.pi := ⟨hθ₀.1, hθ₀.2.trans (by linarith [Real.pi_pos])⟩
  obtain ⟨CQ, _, hQ_le⟩ := jacobiLiouvilleQ_le_at α β hθI
  have hs_pos := sin_half_pos_of_mem_Ioo hθI; have hc_pos := cos_half_pos_of_mem_Ioo hθI
  set cM := max c cQ
  set N₀ := max (max NE NQ) (max (⌈cM / θ₀⌉₊ + 1) (max (⌈cM / (Real.pi - θ₀)⌉₊ + 1)
    (⌈2 * |α + β + 1|⌉₊ + 2)))
  set w := Real.sin (θ₀ / 2) ^ (α + 1 / 2) * Real.cos (θ₀ / 2) ^ (β + 1 / 2)
  set w' := Real.sin (θ₀ / 2) ^ (α - 1 / 2) * Real.cos (θ₀ / 2) ^ (β - 1 / 2) *
    ((2 * α + 1) / 4 * Real.cos (θ₀ / 2) ^ 2 - (2 * β + 1) / 4 * Real.sin (θ₀ / 2) ^ 2)
  set K₀ := Real.sin (θ₀ / 2) ^ (α - 1 / 2) * Real.cos (θ₀ / 2) ^ (β - 1 / 2) *
    (2 * Real.sin (θ₀ / 2) ^ 2 * Real.cos (θ₀ / 2) ^ 2)
  have hw_pos : 0 < w := by positivity
  have hK₀_pos : 0 < K₀ := by positivity
  set C_P := CE / w ^ 2; set C_d := 2 * (w' ^ 2 * C_P + CE * CQ) / K₀ ^ 2
  set C := C_P + 2 * C_d * (1 - Real.cos θ₀ ^ 2)
  have hC_P_nn : 0 ≤ C_P := by dsimp [C_P]; positivity
  have hC_d_nn : 0 ≤ C_d := by dsimp [C_d]; positivity
  have h1c : 0 ≤ 1 - Real.cos θ₀ ^ 2 := by nlinarith [Real.neg_one_le_cos θ₀, Real.cos_le_one θ₀]
  have hC_nn : 0 ≤ C := add_nonneg hC_P_nn (mul_nonneg (mul_nonneg zero_le_two hC_d_nn) h1c)
  refine ⟨C + 1, by linarith, N₀, by omega, fun n hn ↦ ?_⟩
  have hn1_nat : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_nat
  have hn_pos : (0 : ℝ) < n := by linarith
  have hθ_loM : cM / (n : ℝ) ≤ θ₀ :=
    div_le_of_ceil_add_one_le hθ₀.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hθ_hiM : θ₀ ≤ Real.pi - cM / (n : ℝ) := by
    have := div_le_of_ceil_add_one_le (sub_pos.mpr hθI.2)
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
    linarith
  have hQ_pos : 0 < jacobiLiouvilleQ α β n θ₀ := by
    obtain ⟨_, hQ_lo, _, _⟩ :=
      hQ_all n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have h1 := (div_le_div_of_nonneg_right (le_max_right c cQ) hn_pos.le).trans hθ_loM
    have h2 : θ₀ ≤ Real.pi - cQ / (n : ℝ) := by
      have := div_le_div_of_nonneg_right (le_max_right c cQ) hn_pos.le; linarith [hθ_hiM]
    linarith [hQ_lo θ₀ ⟨h1, h2⟩, sq_pos_of_pos hn_pos]
  have hEn : jacobiLiouvilleEnergy α β n θ₀ ≤ CE / (n : ℝ) :=
    hE n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) θ₀
      ⟨(div_le_div_of_nonneg_right (le_max_left c cQ) hn_pos.le).trans hθ_loM, by
        have := div_le_div_of_nonneg_right (le_max_left c cQ) hn_pos.le; linarith [hθ_hiM]⟩
  have hP2 : ((jacobiPoly ℝ α β n).eval (Real.cos θ₀)) ^ 2 ≤ C_P / (n : ℝ) := by
    have hu2 : w ^ 2 * ((jacobiPoly ℝ α β n).eval (Real.cos θ₀)) ^ 2 ≤ CE / (n : ℝ) := by
      have := (sq_liouvilleJacobi_le_energy hQ_pos.le).trans hEn
      simpa [liouvilleJacobi_def, w, mul_pow] using this
    calc _ = (w ^ 2 * ((jacobiPoly ℝ α β n).eval (Real.cos θ₀)) ^ 2) / w ^ 2 := by
          field_simp [hw_pos.ne']
      _ ≤ (CE / (n : ℝ)) / w ^ 2 := div_le_div_of_nonneg_right hu2 (by positivity)
      _ = C_P / (n : ℝ) := by dsimp [C_P]; ring
  have hu'2 : deriv (liouvilleJacobi α β n) θ₀ ^ 2 ≤ CE * CQ * (n : ℝ) := by
    have hdiv : deriv (liouvilleJacobi α β n) θ₀ ^ 2 / jacobiLiouvilleQ α β n θ₀ ≤
        CE / (n : ℝ) := by
      linarith [sq_nonneg (liouvilleJacobi α β n θ₀), jacobiLiouvilleEnergy_def α β n θ₀ ▸ hEn]
    calc _ ≤ (CE / (n : ℝ)) * jacobiLiouvilleQ α β n θ₀ := (div_le_iff₀ hQ_pos).mp hdiv
      _ ≤ (CE / (n : ℝ)) * (CQ * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hQ_le n hn1_nat) (div_nonneg hCE.le hn_pos.le)
      _ = CE * CQ * (n : ℝ) := by field_simp [hn_pos.ne']
  have hP'2 : ((jacobiPoly ℝ α β n).derivative.eval (Real.cos θ₀)) ^ 2 ≤ C_d * (n : ℝ) := by
    have hder : deriv (liouvilleJacobi α β n) θ₀ =
        w' * (jacobiPoly ℝ α β n).eval (Real.cos θ₀) -
          K₀ * (jacobiPoly ℝ α β n).derivative.eval (Real.cos θ₀) := by
      rw [(hasDerivAt_liouvilleJacobi α β n hθI).deriv]; dsimp [w', K₀]; ring
    have hKeq : K₀ * (jacobiPoly ℝ α β n).derivative.eval (Real.cos θ₀) =
        w' * (jacobiPoly ℝ α β n).eval (Real.cos θ₀) - deriv (liouvilleJacobi α β n) θ₀ := by
      linarith
    have hsq_le : (K₀ * (jacobiPoly ℝ α β n).derivative.eval (Real.cos θ₀)) ^ 2 ≤
        2 * (w' ^ 2 * ((jacobiPoly ℝ α β n).eval (Real.cos θ₀)) ^ 2 +
          deriv (liouvilleJacobi α β n) θ₀ ^ 2) := by
      rw [hKeq]; nlinarith [sq_nonneg (w' * (jacobiPoly ℝ α β n).eval (Real.cos θ₀) +
        deriv (liouvilleJacobi α β n) θ₀)]
    have h1n : C_P / (n : ℝ) ≤ C_P * (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      calc C_P = C_P * 1 := (mul_one _).symm
        _ ≤ C_P * ((n : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left (by nlinarith) hC_P_nn
        _ = (C_P * (n : ℝ)) * (n : ℝ) := by ring
    have hnum : (K₀ * (jacobiPoly ℝ α β n).derivative.eval (Real.cos θ₀)) ^ 2 ≤
        2 * (w' ^ 2 * (C_P * (n : ℝ)) + CE * CQ * (n : ℝ)) :=
      hsq_le.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hP2.trans h1n) (sq_nonneg w')) hu'2) zero_le_two)
    calc _ = (K₀ * (jacobiPoly ℝ α β n).derivative.eval (Real.cos θ₀)) ^ 2 / K₀ ^ 2 := by
          field_simp [hK₀_pos.ne']
      _ ≤ 2 * (w' ^ 2 * (C_P * (n : ℝ)) + CE * CQ * (n : ℝ)) / K₀ ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = C_d * (n : ℝ) := by dsimp [C_d]; ring
  have hlam : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) + α + β + 1) := by
    have hbig : 2 * |α + β + 1| + 2 ≤ (n : ℝ) := by
      have hle : (⌈2 * |α + β + 1|⌉₊ + 2 : ℝ) ≤ n := by
        exact_mod_cast le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      linarith [Nat.le_ceil (2 * |α + β + 1|)]
    have hlo : (n : ℝ) / 2 ≤ (n : ℝ) + α + β + 1 := by
      linarith [(abs_le.mp (le_refl |α + β + 1|)).1]
    exact (mul_le_mul_of_nonneg_left hlo hn_pos.le).trans_eq' (by ring)
  have hterm2 : (1 - Real.cos θ₀ ^ 2) / ((n : ℝ) * ((n : ℝ) + α + β + 1)) *
      ((jacobiPoly ℝ α β n).derivative.eval (Real.cos θ₀)) ^ 2 ≤
      2 * C_d * (1 - Real.cos θ₀ ^ 2) / (n : ℝ) :=
    calc _ ≤ (1 - Real.cos θ₀ ^ 2) / ((n : ℝ) ^ 2 / 2) * (C_d * (n : ℝ)) := by gcongr
      _ = _ := by field_simp [hn_pos.ne']
  rw [jacobiSoninEnergy_def]
  linarith [show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity,
    show C / (n : ℝ) = C_P / (n : ℝ) + 2 * C_d * (1 - Real.cos θ₀ ^ 2) / (n : ℝ) by
      dsimp [C]; ring,
    show (C + 1) / (n : ℝ) = C / (n : ℝ) + 1 / (n : ℝ) by ring]

private lemma exists_uniform_bound_poly_eval_lt (P : ℕ → ℝ[X]) (N₀ : ℕ) {a b : ℝ} (_hab : a ≤ b) :
    ∃ M > 0, ∀ n < N₀, ∀ x ∈ Icc a b, |(P n).eval x| ≤ M := by
  induction N₀ with
  | zero => exact ⟨1, zero_lt_one, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    obtain ⟨M₀, hM₀, hk⟩ := ih
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (P k).continuous.continuousOn
    refine ⟨max M₀ (max M₁ 1), lt_of_lt_of_le hM₀ (le_max_left _ _), fun n hn x hx ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (hk n hlt x hx).trans (le_max_left _ _)
    · exact (by simpa only [Real.norm_eq_abs] using hM₁ x hx : |(P n).eval x| ≤ M₁).trans
        ((le_max_left M₁ 1).trans (le_max_right _ _))

/-- **Szegő Theorem 7.32.2 (Case 1, `α < -1 / 2`)**: if `-1 < α < -1 / 2` and `-1 < β`,
then `|P_n^{(α, β)}(x)| ≤ C * n ^ (-1 / 2)` for all `n ≥ 1` and `x ∈ [0, 1]`. -/
theorem abs_eval_jacobiPoly_le_of_lt_neg_half {α β : ℝ} (hα : -1 < α) (hα2 : α < -1 / 2)
    (hβ : -1 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      |(jacobiPoly ℝ α β n).eval x| ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let x₀ : ℝ := if 0 ≤ α + β + 1 then 1 / 2 else
    max (1 / 2) (1 - (-(2 * α + 1)) / (2 * (-(α + β + 1))))
  have hx₀_ge : 1 / 2 ≤ x₀ := by dsimp [x₀]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have hx₀_lt : x₀ < 1 := by
    dsimp [x₀]; split_ifs with h
    · norm_num
    · have h1 : 0 < -(2 * α + 1) := by linarith
      have h2 : 0 < -(α + β + 1) := by linarith
      exact max_lt (by norm_num) (by linarith [div_pos h1 (mul_pos two_pos h2)])
  have hsign : ∀ x ∈ Ioo x₀ 1, (α - β) + (α + β + 1) * x ≤ 0 := by
    intro x hx; dsimp [x₀] at hx; split_ifs at hx with h
    · calc _ ≤ (α - β) + (α + β + 1) * 1 := by gcongr; exact hx.2.le
        _ = 2 * α + 1 := by ring
        _ ≤ 0 := by linarith
    · have hden : 0 < -(α + β + 1) := by linarith
      have hne : α + β + 1 ≠ 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx.1.le) hden.le
      have hsimp : (-(α + β + 1)) * (1 - (-(2 * α + 1)) / (2 * (-(α + β + 1)))) =
          -(α + β + 1) + (2 * α + 1) / 2 := by field_simp [hne]; ring
      rw [hsimp] at hmul; linarith
  let θ₀ := Real.arccos x₀
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hx₀_lt
  obtain ⟨CF, hCF, NF, _, hF_at⟩ := jacobiSoninEnergy_cos_le_at hα hβ
    ⟨hθ₀_pos, Real.arccos_lt_pi_div_two.mpr (by linarith)⟩
  obtain ⟨cI, CI, _, _, NI, _, hI_all⟩ := abs_eval_jacobiPoly_cos_le_of_mem_Icc hα hβ
  let N₀ := max NF (max NI (⌈cI / θ₀⌉₊ + 1))
  obtain ⟨M, _, hM_lt⟩ := exists_uniform_bound_poly_eval_lt (jacobiPoly ℝ α β) N₀ zero_le_one
  let C := max (max (CI * (Real.pi / 2) ^ (-(α + 1 / 2))) (Real.sqrt CF)) (M * Real.sqrt N₀)
  refine ⟨C, lt_of_lt_of_le (lt_of_lt_of_le (Real.sqrt_pos.mpr hCF) (le_max_right _ _))
    (le_max_left _ _), fun n hn x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_rpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
  by_cases hnN : N₀ ≤ n
  · rcases le_total x x₀ with hxx₀ | hx₀x
    · let θ := Real.arccos x
      have hcI_le := div_le_of_ceil_add_one_le hθ₀_pos
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN)
      have hI := hI_all n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN) θ
        ⟨hcI_le.trans (Real.arccos_le_arccos hxx₀), Real.arccos_le_pi_div_two.mpr hx.1⟩
      rw [Real.cos_arccos (by linarith [hx.1]) hx.2] at hI
      have hθ_pow : θ ^ (-(α + 1 / 2)) ≤ (Real.pi / 2) ^ (-(α + 1 / 2)) :=
        Real.rpow_le_rpow (Real.arccos_nonneg x) (Real.arccos_le_pi_div_two.mpr hx.1) (by linarith)
      calc |(jacobiPoly ℝ α β n).eval x| ≤ CI * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := hI
        _ ≤ CI * (Real.pi / 2) ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
        _ ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
    · have hF_x₀ := hF_at n (le_trans (le_max_left _ _) hnN)
      rw [show Real.cos θ₀ = x₀ from Real.cos_arccos (by linarith) hx₀_lt.le] at hF_x₀
      have hP2 : ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ CF / (n : ℝ) :=
        (sq_eval_jacobiPoly_le_jacobiSoninEnergy hα hβ hn ⟨by linarith [hx.1], hx.2⟩).trans
          ((antitoneOn_jacobiSoninEnergy_of_nonpos hα hβ hn hsign ⟨le_rfl, hx₀_lt.le⟩
            ⟨hx₀x, hx.2⟩ hx₀x).trans hF_x₀)
      have hP_le := Real.sqrt_le_sqrt hP2
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_div hCF.le, div_eq_mul_inv, Real.sqrt_eq_rpow (n : ℝ),
        ← Real.rpow_neg hn_pos.le] at hP_le
      exact hP_le.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
        hn_rpow_nn)
  · have hn_lt : n < N₀ := not_le.mp hnN
    have hN0_pos : 0 < Real.sqrt N₀ :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_le_of_lt (by omega : 0 ≤ n) hn_lt))
    have hsqrt_le : 1 / Real.sqrt N₀ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_le_sqrt (by exact_mod_cast hn_lt.le))
    calc |(jacobiPoly ℝ α β n).eval x| ≤ M := hM_lt n hn_lt x hx
      _ = (M * Real.sqrt N₀) * (1 / Real.sqrt N₀) := by field_simp [hN0_pos.ne']
      _ ≤ (M * Real.sqrt N₀) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr; exact le_max_right _ _

private lemma jacobiPoly_inner_bound_of_ge_neg_half {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 < β)
    {c : ℝ} : ∃ C₁ > 0, ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), θ ≤ c / (n : ℝ) →
        |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤ C₁ * (n : ℝ) ^ α := by
  have hα1 : -1 < α := by linarith
  obtain ⟨_, Cch, _, hCch, hchoose⟩ := isTheta_ringChoose_add_nat_of_one_le hα1
  by_cases hα_eq : α = -1 / 2 ∧ -1 / 2 ≤ β
  · rcases hα_eq with ⟨rfl, hβ_ge⟩
    obtain ⟨CF, hCF, NF, _, hF_at⟩ := jacobiSoninEnergy_cos_le_at hα1 hβ (θ₀ := Real.pi / 4)
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    refine ⟨Real.sqrt CF, Real.sqrt_pos.mpr hCF, max (max NF 1) (⌈c / (Real.pi / 4)⌉₊ + 1),
      by omega, fun n hn θ hθ hθc ↦ ?_⟩
    have hn_ge1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge1
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos])
        (hθc.trans (div_le_of_ceil_add_one_le (by positivity) (le_trans (le_max_right _ _) hn)))
    have hanti := antitoneOn_jacobiSoninEnergy_of_nonpos hα1 hβ (n := n) hn_ge1
      (x₀ := Real.cos (Real.pi / 4)) fun x hx ↦ by
        rw [show (-1 / 2 - β) + (-1 / 2 + β + 1) * x = (β + 1 / 2) * (x - 1) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hx.2])
    have hP2 : ((jacobiPoly ℝ (-1 / 2) β n).eval (Real.cos θ)) ^ 2 ≤ CF / (n : ℝ) :=
      (sq_eval_jacobiPoly_le_jacobiSoninEnergy hα1 hβ hn_ge1
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans
        ((hanti ⟨le_rfl, Real.cos_le_one _⟩ ⟨hcos_ge, Real.cos_le_one θ⟩ hcos_ge).trans
          (hF_at n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)))
    have hP_le := Real.sqrt_le_sqrt hP2
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div hCF.le, Real.sqrt_eq_rpow (n : ℝ)] at hP_le
    simpa [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
      show -(1 / 2 : ℝ) = -1 / 2 by norm_num] using hP_le
  · have hsign_case : ∃ x₀ < (1 : ℝ), ∀ x ∈ Ioo x₀ 1, 0 ≤ (α - β) + (α + β + 1) * x := by
      rcases hα.eq_or_lt with hαeq | hαgt
      · refine ⟨0, zero_lt_one, fun x hx ↦ ?_⟩
        have hβlt : β < -1 / 2 := by by_contra hge; exact hα_eq ⟨hαeq.symm, not_lt.mp hge⟩
        rw [show (α - β) + (α + β + 1) * x = (-(β + 1 / 2)) * (1 - x) by rw [← hαeq]; ring]
        exact mul_nonneg (by linarith) (by linarith [hx.2])
      · by_cases hsum : 0 ≤ α + β + 1
        · have hpos : 0 < (2 * α + 1) / (2 * (α + β + 1 + 1)) := div_pos (by linarith) (by linarith)
          refine ⟨max 0 (1 - (2 * α + 1) / (2 * (α + β + 1 + 1))), max_lt zero_lt_one (by linarith),
            fun x hx ↦ ?_⟩
          have hden : 0 < α + β + 2 := by linarith
          have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx.1.le) hden.le
          have hsimp : (α + β + 2) * (1 - (2 * α + 1) / (2 * (α + β + 1 + 1))) =
              (α + β + 2) - (2 * α + 1) / 2 := by field_simp [hden.ne']; ring
          rw [hsimp] at hmul; nlinarith [hx.2]
        · exact ⟨0, zero_lt_one, fun x hx ↦ by
            have h1 : (α - β) + (α + β + 1) * 1 ≤ (α - β) + (α + β + 1) * x :=
              add_le_add_right (mul_le_mul_of_nonpos_left hx.2.le (by linarith)) _
            linarith⟩
    obtain ⟨x₀, hx₀_lt, hsign⟩ := hsign_case
    let θ₀ := Real.arccos (max x₀ 0)
    have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr (max_lt hx₀_lt zero_lt_one)
    refine ⟨Cch, hCch, ⌈c / θ₀⌉₊ + 1, by omega, fun n hn θ hθ hθc ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcos_ge : max x₀ 0 ≤ Real.cos θ := by
      have hle_θ₀ := div_le_of_ceil_add_one_le hθ₀_pos hn
      have h := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (Real.arccos_le_pi _) (hθc.trans hle_θ₀)
      rwa [show Real.cos θ₀ = max x₀ 0 from
        Real.cos_arccos (by linarith [le_max_right x₀ 0]) (max_lt hx₀_lt zero_lt_one).le] at h
    have hP2 : ((jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2 ≤ (Ring.choose (α + n) n) ^ 2 :=
      (sq_eval_jacobiPoly_le_jacobiSoninEnergy hα1 hβ (by omega)
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans
        (((monotoneOn_jacobiSoninEnergy_of_nonneg hα1 hβ (by omega) hsign
          ⟨(le_max_left x₀ 0).trans hcos_ge, Real.cos_le_one θ⟩ ⟨hx₀_lt.le, le_rfl⟩
          (Real.cos_le_one θ)).trans_eq (jacobiSoninEnergy_one α β n)).trans_eq
          (by rw [eval_one_jacobiPoly, add_comm]))
    have hch_pos : 0 ≤ Ring.choose (α + n) n := by
      rw [add_comm]
      exact (mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)).trans
        (hchoose n (by omega)).1
    have hP_le : |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤ Ring.choose (α + n) n :=
      abs_le.mpr (abs_le_of_sq_le_sq' hP2 hch_pos)
    rw [add_comm] at hP_le; exact hP_le.trans (hchoose n (by omega)).2

/-- **Szegő Theorem 7.32.2 (Case 2, `-1 / 2 ≤ α`)**: if `-1 / 2 ≤ α` and `-1 < β`, then there
exist `c, C > 0` such that for all `n ≥ 1` and `θ ∈ [0, π / 2]`:
- `θ ≤ c / n → |P_n^{(α, β)}(cos θ)| ≤ C * n ^ α`, and
- `c / n < θ → |P_n^{(α, β)}(cos θ)| ≤ C * θ ^ (-(α + 1 / 2)) * n ^ (-1 / 2)`. -/
theorem abs_eval_jacobiPoly_cos_le_of_ge_neg_half {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (θ ≤ c / (n : ℝ) → |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤ C * (n : ℝ) ^ α) ∧
      (c / (n : ℝ) < θ →
        |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤
          C * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hα1 : -1 < α := by linarith
  obtain ⟨c, CI, hc, hCI, NI, hNI, hI_all⟩ := abs_eval_jacobiPoly_cos_le_of_mem_Icc hα1 hβ
  obtain ⟨C₁, hC₁, N₁, _, hinner_all⟩ := jacobiPoly_inner_bound_of_ge_neg_half hα hβ (c := c)
  let N₀ := max NI N₁
  obtain ⟨M, _, hM_lt⟩ := exists_uniform_bound_poly_eval_lt (jacobiPoly ℝ α β) N₀ zero_le_one
  let min_nα := min 1 ((N₀ : ℝ) ^ α)
  let min_tail := (Real.pi / 2) ^ (-(α + 1 / 2)) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ))
  have hmin_nα : 0 < min_nα := lt_min zero_lt_one (Real.rpow_pos_of_pos (by
    exact_mod_cast le_trans hNI (le_max_left _ _)) _)
  have hmin_tail : 0 < min_tail := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by exact_mod_cast le_trans hNI (le_max_left _ _)) _)
  let C := max (max C₁ CI) (max (M / min_nα) (M / min_tail))
  refine ⟨c, C, hc, lt_of_lt_of_le (lt_max_iff.mpr (Or.inl hC₁)) (le_max_left _ _),
    fun n hn θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcos_mem : Real.cos θ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩, Real.cos_le_one θ⟩
  by_cases hnN : N₀ ≤ n
  · refine ⟨fun hθc ↦ (hinner_all n (le_trans (le_max_right NI N₁) hnN) θ hθ hθc).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C₁ CI).trans (le_max_left _ _))
          (Real.rpow_nonneg hn_pos.le _)),
      fun hcθ ↦ (hI_all n (le_trans (le_max_left NI N₁) hnN) θ ⟨hcθ.le, hθ.2⟩).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right C₁ CI).trans (le_max_left _ _))
          (Real.rpow_nonneg (lt_of_le_of_lt (div_pos hc hn_pos).le hcθ).le _))
          (Real.rpow_nonneg hn_pos.le _))⟩
  · have hn_lt : n < N₀ := not_le.mp hnN
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_le : (n : ℝ) ≤ N₀ := by exact_mod_cast hn_lt.le
    refine ⟨fun _ ↦ ?_, fun hcθ ↦ ?_⟩
    · have hnα_ge : min_nα ≤ (n : ℝ) ^ α := by
        rcases le_total 0 α with hα0 | hα0
        · exact (min_le_left _ _).trans (Real.one_le_rpow hn1 hα0)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hn_pos hn_le hα0)
      calc |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤ M := hM_lt n hn_lt _ hcos_mem
        _ = (M / min_nα) * min_nα := (div_mul_cancel₀ M hmin_nα.ne').symm
        _ ≤ C * (n : ℝ) ^ α := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            hnα_ge hmin_nα.le (by positivity)
    · have hθ_pos : 0 < θ := lt_of_le_of_lt (div_pos hc hn_pos).le hcθ
      have htail_le : min_tail ≤ θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hθ_pos hθ.2 (by linarith))
          (Real.rpow_le_rpow_of_nonpos hn_pos hn_le (by norm_num))
          (Real.rpow_nonneg (Nat.cast_nonneg N₀) _) (Real.rpow_nonneg hθ_pos.le _)
      calc |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤ M := hM_lt n hn_lt _ hcos_mem
        _ = (M / min_tail) * min_tail := (div_mul_cancel₀ M hmin_tail.ne').symm
        _ ≤ C * (θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
              htail_le hmin_tail.le (by positivity)
        _ = C * θ ^ (-(α + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

private lemma abs_eval_le_of_cos_bounds {f : ℕ → ℝ → ℝ} {p q r : ℝ} (hq : 0 ≤ q) (hpr : r + q = p)
    (h : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (θ ≤ c / (n : ℝ) → |f n (Real.cos θ)| ≤ C * (n : ℝ) ^ p) ∧
      (c / (n : ℝ) < θ → |f n (Real.cos θ)| ≤ C * θ ^ (-q) * (n : ℝ) ^ r)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1, |f n x| ≤ C * (n : ℝ) ^ p := by
  obtain ⟨c, C₀, hc, hC₀, hbound⟩ := h
  refine ⟨C₀ * max 1 (c ^ (-q)), by positivity, fun n hn x hx ↦ ?_⟩
  let θ := Real.arccos x
  have hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_nonneg x, Real.arccos_le_pi_div_two.mpr hx.1⟩
  have hcos : Real.cos θ = x := Real.cos_arccos (by linarith [hx.1]) hx.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt θ (c / (n : ℝ)) with hle | hgt
  · have hb := (hbound n hn θ hθ).1 hle; rw [hcos] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC₀.le (le_max_left _ _)) (Real.rpow_nonneg hn_pos.le _))
  · have hb := (hbound n hn θ hθ).2 hgt; rw [hcos] at hb
    have hθ_pow := Real.rpow_le_rpow_of_nonpos (div_pos hc hn_pos) hgt.le (neg_nonpos.mpr hq)
    have hpow_eq : (c / (n : ℝ)) ^ (-q) * (n : ℝ) ^ r = c ^ (-q) * (n : ℝ) ^ p := by
      rw [Real.div_rpow hc.le hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg,
        mul_assoc, ← Real.rpow_add hn_pos, add_comm q r, hpr]
    calc |f n x| ≤ C₀ * θ ^ (-q) * (n : ℝ) ^ r := hb
      _ ≤ C₀ * (c / (n : ℝ)) ^ (-q) * (n : ℝ) ^ r := by gcongr
      _ = (C₀ * c ^ (-q)) * (n : ℝ) ^ p := by rw [mul_assoc, hpow_eq]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Uniform `[0, 1]` corollary of Szegő Theorem 7.32.2 for `-1 / 2 ≤ α` and `-1 < β`. -/
theorem abs_eval_jacobiPoly_le_of_ge_neg_half {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      |(jacobiPoly ℝ α β n).eval x| ≤ C * (n : ℝ) ^ α :=
  abs_eval_le_of_cos_bounds (by linarith) (by ring)
    (abs_eval_jacobiPoly_cos_le_of_ge_neg_half hα hβ)

/-- Left-half Szegő bound on `[-1, 0]` for `-1 < β < -1 / 2` and `-1 < α`. -/
theorem abs_eval_jacobiPoly_le_of_lt_neg_half_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβ2 : β < -1 / 2) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 0,
      |(jacobiPoly ℝ α β n).eval x| ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := abs_eval_jacobiPoly_le_of_lt_neg_half hβ hβ2 hα
  refine ⟨C, hC, fun n hn x hx ↦ ?_⟩
  have hev := jacobiPoly_eval_neg ℝ α β n (-x); rw [neg_neg] at hev
  rw [hev, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hbound n hn (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Left-half Szegő angle bound for `-1 < α` and `-1 / 2 ≤ β` at `x = -cos θ`. -/
theorem abs_eval_jacobiPoly_neg_cos_le_of_ge_neg_half {α β : ℝ} (hα : -1 < α)
    (hβ : -1 / 2 ≤ β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (θ ≤ c / (n : ℝ) → |(jacobiPoly ℝ α β n).eval (-Real.cos θ)| ≤ C * (n : ℝ) ^ β) ∧
      (c / (n : ℝ) < θ →
        |(jacobiPoly ℝ α β n).eval (-Real.cos θ)| ≤
          C * θ ^ (-(β + 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := abs_eval_jacobiPoly_cos_le_of_ge_neg_half hβ hα
  refine ⟨c, C, hc, hC, fun n hn θ hθ ↦ ?_⟩
  rw [jacobiPoly_eval_neg ℝ α β n (Real.cos θ), abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact hbound n hn θ hθ

/-- Uniform left-half Szegő bound on `[-1, 0]` for `-1 < α` and `-1 / 2 ≤ β`. -/
theorem abs_eval_jacobiPoly_le_of_ge_neg_half_left {α β : ℝ} (hα : -1 < α) (hβ : -1 / 2 ≤ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 0,
      |(jacobiPoly ℝ α β n).eval x| ≤ C * (n : ℝ) ^ β := by
  obtain ⟨C, hC, hbound⟩ := abs_eval_jacobiPoly_le_of_ge_neg_half hβ hα
  refine ⟨C, hC, fun n hn x hx ↦ ?_⟩
  have hev := jacobiPoly_eval_neg ℝ α β n (-x); rw [neg_neg] at hev
  rw [hev, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hbound n hn (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Derivative Szegő bound near `x = 1` via `derivative_jacobiPoly_succ` for `-1 < α`, `-1 < β`.
-/
theorem abs_eval_derivative_jacobiPoly_cos_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (θ ≤ c / (n : ℝ) →
        |(jacobiPoly ℝ α β n).derivative.eval (Real.cos θ)| ≤ C * (n : ℝ) ^ (α + 2)) ∧
      (c / (n : ℝ) < θ →
        |(jacobiPoly ℝ α β n).derivative.eval (Real.cos θ)| ≤
          C * θ ^ (-(α + 3 / 2)) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbound⟩ :=
    abs_eval_jacobiPoly_cos_le_of_ge_neg_half (α := α + 1) (β := β + 1) (by linarith) (by linarith)
  let K₁ := 1 + |α + β + 1| / 2; let M₀ := max 1 (c₀ ^ (α + 3 / 2))
  let C_hi := 2 * K₁ * C₀ * M₀
  let C_1 := |α + β + 2| / 2 * max 1 ((Real.pi / 2) ^ (α + 3 / 2))
  let C := max C_hi C_1 + 1
  have hC1_le : C_1 ≤ C := (le_max_right C_hi C_1).trans (by linarith)
  have hChi_le : C_hi ≤ C := (le_max_left C_hi C_1).trans (by linarith)
  refine ⟨c₀, C, hc₀, by positivity, fun n hn θ hθ ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [derivative_jacobiPoly_succ ℝ α β m, eval_mul, eval_C]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_add, jacobiPoly_zero, eval_one, mul_one, Nat.cast_one]
    refine ⟨fun _ ↦ by simpa [abs_div] using ((le_mul_of_one_le_right (by positivity)
        (le_max_left _ _)) : |α + β + 2| / 2 ≤ C_1).trans hC1_le,
      fun hθc ↦ ?_⟩
    have hθ_pos : 0 < θ := lt_of_le_of_lt (div_pos hc₀ one_pos).le hθc
    have h1_le : 1 ≤ (Real.pi / 2) ^ (α + 3 / 2) * θ ^ (-(α + 3 / 2)) := by
      rw [Real.rpow_neg hθ_pos.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hθ_pos.le]
      exact Real.one_le_rpow ((one_le_div hθ_pos).mpr hθ.2) (by linarith)
    have hC1_ge : |α + β + 2| / 2 * (Real.pi / 2) ^ (α + 3 / 2) ≤ C_1 :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hC1 : |α + β + 2| / 2 ≤ C_1 * θ ^ (-(α + 3 / 2)) := by
      calc |α + β + 2| / 2 = |α + β + 2| / 2 * 1 := (mul_one _).symm
        _ ≤ |α + β + 2| / 2 * ((Real.pi / 2) ^ (α + 3 / 2) * θ ^ (-(α + 3 / 2))) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (|α + β + 2| / 2 * (Real.pi / 2) ^ (α + 3 / 2)) * θ ^ (-(α + 3 / 2)) := by ring
        _ ≤ C_1 * θ ^ (-(α + 3 / 2)) :=
            mul_le_mul_of_nonneg_right hC1_ge (Real.rpow_nonneg hθ_pos.le _)
    simpa [abs_div] using hC1.trans (mul_le_mul_of_nonneg_right hC1_le
      (Real.rpow_nonneg hθ_pos.le _))
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hm_le_m1 : (m : ℝ) ≤ (m + 1 : ℕ) := by push_cast; linarith
    have hm_le_2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast; linarith
    have hcoeff_le : |((m : ℝ) + α + β + 2) / 2| ≤ K₁ * ((m + 1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have htri : |(m : ℝ) + α + β + 2| ≤ (m : ℝ) + 1 + |α + β + 1| := by
        rw [show (m : ℝ) + α + β + 2 = ((m : ℝ) + 1) + (α + β + 1) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity)])
      have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by push_cast; linarith
      exact (div_le_div_of_nonneg_right htri two_pos.le).trans
        (by dsimp [K₁]; push_cast; nlinarith [abs_nonneg (α + β + 1)])
    have hbm := hbound m hm1 θ hθ
    rw [abs_mul]
    refine ⟨fun hθc ↦ ?_, fun hcθ ↦ ?_⟩
    · have hPm := hbm.1 (hθc.trans (div_le_div_of_nonneg_left hc₀.le hm_pos hm_le_m1))
      have hpow_tot : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (α + 1) =
          ((m + 1 : ℕ) : ℝ) ^ (α + 2) := by
        rw [mul_comm, ← Real.rpow_add_one hm1_pos.ne']; congr 1; ring
      have hC_ge : K₁ * C₀ ≤ C := by
        have h1 : K₁ * C₀ ≤ C_hi := by
          dsimp [C_hi]; calc K₁ * C₀ = 1 * (K₁ * C₀) * 1 := by ring
            _ ≤ 2 * (K₁ * C₀) * M₀ := by
                gcongr
                · norm_num
                · exact le_max_left _ _
            _ = _ := by ring
        exact h1.trans hChi_le
      calc _ ≤ (K₁ * ((m + 1 : ℕ) : ℝ)) * (C₀ * ((m + 1 : ℕ) : ℝ) ^ (α + 1)) :=
            mul_le_mul hcoeff_le (hPm.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hm_pos.le hm_le_m1 (by linarith)) hC₀.le))
              (abs_nonneg _) (by positivity)
        _ = (K₁ * C₀) * ((m + 1 : ℕ) : ℝ) ^ (α + 2) := by rw [← hpow_tot]; ring
        _ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (α + 2) :=
            mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hm1_pos.le _)
    · have hθ_pos : 0 < θ := lt_of_le_of_lt (div_pos hc₀ hm1_pos).le hcθ
      have hPm_tail : |(jacobiPoly ℝ (α + 1) (β + 1) m).eval (Real.cos θ)| ≤
          (C₀ * M₀) * θ ^ (-(α + 3 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rcases le_or_gt θ (c₀ / (m : ℝ)) with hmid | houter
        · have hθ_pow :
              1 ≤ c₀ ^ (α + 3 / 2) * (m : ℝ) ^ (-(α + 3 / 2)) * θ ^ (-(α + 3 / 2)) := by
            have hmθ : (m : ℝ) * θ ≤ c₀ := by linarith [(le_div_iff₀ hm_pos).mp hmid]
            have h2 :=
              Real.rpow_le_rpow (mul_pos hm_pos hθ_pos).le hmθ (by linarith : 0 ≤ α + 3 / 2)
            rw [Real.mul_rpow hm_pos.le hθ_pos.le] at h2
            calc 1 = ((m : ℝ) ^ (α + 3 / 2) * θ ^ (-(α + 3 / 2) + (α + 3 / 2))) *
                    (m : ℝ) ^ (-(α + 3 / 2)) := by
                  rw [neg_add_cancel, Real.rpow_zero, mul_one, ← Real.rpow_add hm_pos,
                    add_neg_cancel, Real.rpow_zero]
              _ = ((m : ℝ) ^ (α + 3 / 2) * θ ^ (α + 3 / 2)) *
                    (m : ℝ) ^ (-(α + 3 / 2)) * θ ^ (-(α + 3 / 2)) := by
                  rw [Real.rpow_add hθ_pos]; ring
              _ ≤ _ := by gcongr
          have hm_pow : (m : ℝ) ^ (α + 1) * (m : ℝ) ^ (-(α + 3 / 2)) =
              (m : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
          have hcM : c₀ ^ (α + 3 / 2) ≤ M₀ := le_max_right _ _
          calc _ ≤ (C₀ * (m : ℝ) ^ (α + 1)) * 1 := by rw [mul_one]; exact hbm.1 hmid
            _ ≤ (C₀ * (m : ℝ) ^ (α + 1)) *
                  (c₀ ^ (α + 3 / 2) * (m : ℝ) ^ (-(α + 3 / 2)) * θ ^ (-(α + 3 / 2))) :=
                mul_le_mul_of_nonneg_left hθ_pow (by positivity)
            _ = (C₀ * c₀ ^ (α + 3 / 2)) * θ ^ (-(α + 3 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← hm_pow]; ring
            _ ≤ (C₀ * M₀) * θ ^ (-(α + 3 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
        · have h2 := hbm.2 houter
          rw [show -((α + 1) + 1 / 2) = -(α + 3 / 2) by ring] at h2
          refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hC₀.le (le_max_left _ _))
            (Real.rpow_nonneg hθ_pos.le _)) (Real.rpow_nonneg hm_pos.le _))
      have hm_half : ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          2 * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        have hm_sq : (m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one (m : ℝ)]; rw [← Real.rpow_add hm_pos]; norm_num
        calc _ ≤ (2 * (m : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hm_le_2m (Real.rpow_nonneg hm_pos.le _)
          _ = 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_assoc, hm_sq]
          _ ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hm_le_m1 (by norm_num))
                zero_le_two
      calc _ ≤ (K₁ * ((m + 1 : ℕ) : ℝ)) *
              ((C₀ * M₀) * θ ^ (-(α + 3 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hcoeff_le hPm_tail (abs_nonneg _) (by positivity)
        _ = (K₁ * (C₀ * M₀)) * θ ^ (-(α + 3 / 2)) *
              (((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (K₁ * (C₀ * M₀)) * θ ^ (-(α + 3 / 2)) * (2 * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_half (by positivity)
        _ = C_hi * θ ^ (-(α + 3 / 2)) * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by dsimp [C_hi]; ring
        _ ≤ C * θ ^ (-(α + 3 / 2)) * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChi_le
              (Real.rpow_nonneg hθ_pos.le _)) (Real.rpow_nonneg hm1_pos.le _)

/-- Uniform `[0, 1]` derivative bound `|(P_n^{(α, β)})'(x)| ≤ C * n ^ (α + 2)` for `-1 < α` and
`-1 < β`. -/
theorem abs_eval_derivative_jacobiPoly_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      |(jacobiPoly ℝ α β n).derivative.eval x| ≤ C * (n : ℝ) ^ (α + 2) :=
  abs_eval_le_of_cos_bounds (by linarith) (by ring)
    (abs_eval_derivative_jacobiPoly_cos_le hα hβ)

/-! ### Concrete positive and sharpness witnesses -/

/-- Positive witness at `α = β = 0` (Legendre): `P_n^{(0, 0)}(1) = 1`. -/
theorem eval_one_jacobiPoly_zero_zero (n : ℕ) : (jacobiPoly ℝ 0 0 n).eval 1 = 1 := by
  rw [eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- Positive witness at `α = β = 1`: `P_n^{(1, 1)}(1) = n + 1`. -/
theorem eval_one_jacobiPoly_one_one (n : ℕ) : (jacobiPoly ℝ 1 1 n).eval 1 = (n : ℝ) + 1 := by
  rw [eval_one_jacobiPoly, show (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Ring.choose_natCast, Nat.choose_succ_self_right]
  push_cast; ring

private lemma eval_ringChoose_poly (r : ℝ) (k : ℕ) :
    (evalRingHom r) (Ring.choose (X : ℝ[X]) k) = Ring.choose r k := by
  simpa using Ring.map_choose (evalRingHom r) X k

private lemma coeff_one_add_C_mul_X_pow (c : ℝ) (n k : ℕ) :
    ((1 + C c * X : ℝ[X]) ^ n).coeff k = c ^ k * (n.choose k : ℝ) := by
  rw [add_comm 1 (C c * X), add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, ← C_eq_natCast, mul_assoc, coeff_C_mul]
  rw [sum_eq_single k (fun j _ hj ↦ by simp [coeff_X_pow, Ne.symm hj]) (fun hk' ↦ by
    by_cases hkn : k ≤ n
    · exact absurd (mem_range.mpr (Nat.lt_succ_of_le hkn)) hk'
    · simp [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hkn)])]
  simp [coeff_X_pow, mul_comm]

private lemma sum_neg_one_pow_choose_mul_choose_even (r : ℝ) (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ (2 * m - k) * Ring.choose r k *
      Ring.choose r (2 * m - k) = (-1 : ℝ) ^ m * Ring.choose r m := by
  let Q : ℝ[X] := ∑ k ∈ range (2 * m + 1),
    C ((-1 : ℝ) ^ (2 * m - k)) * Ring.choose X k * Ring.choose X (2 * m - k) -
    C ((-1 : ℝ) ^ m) * Ring.choose X m
  have hQev : ∀ t : ℝ, Q.eval t =
      ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ (2 * m - k) * Ring.choose t k *
        Ring.choose t (2 * m - k) - (-1 : ℝ) ^ m * Ring.choose t m := fun t ↦ by
    dsimp [Q]; simp only [eval_sub, eval_finsetSum, eval_mul, eval_C]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_
      change _ * (evalRingHom t) (Ring.choose X k) *
        (evalRingHom t) (Ring.choose X (2 * m - k)) = _
      rw [eval_ringChoose_poly, eval_ringChoose_poly]
    · change _ * (evalRingHom t) (Ring.choose X m) = _; rw [eval_ringChoose_poly]
  have hQ_nat : ∀ n : ℕ, Q.eval (n : ℝ) = 0 := fun n ↦ by
    have hcoeff : (((1 + C 1 * X : ℝ[X]) ^ n) * ((1 + C (-1) * X : ℝ[X]) ^ n)).coeff (2 * m) =
        ((1 - X ^ 2 : ℝ[X]) ^ n).coeff (2 * m) := by
      rw [← mul_pow]; congr 2
      rw [show (C 1 : ℝ[X]) = 1 from map_one C, one_mul,
        show (C (-1 : ℝ) : ℝ[X]) = -1 by rw [map_neg, map_one], neg_one_mul]
      ring
    have hL : (((1 + C 1 * X : ℝ[X]) ^ n) * ((1 + C (-1) * X : ℝ[X]) ^ n)).coeff (2 * m) =
        ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ (2 * m - k) * (n.choose k : ℝ) *
          (n.choose (2 * m - k) : ℝ) := by
      rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        ((1 + C 1 * X : ℝ[X]) ^ n).coeff a * ((1 + C (-1) * X : ℝ[X]) ^ n).coeff b)]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow, one_pow, one_mul]; ring
    have hR : ((1 - X ^ 2 : ℝ[X]) ^ n).coeff (2 * m) = (-1 : ℝ) ^ m * (n.choose m : ℝ) := by
      rw [sub_eq_add_neg, add_comm 1 (-(X ^ 2)), add_pow, finsetSum_coeff]
      have hterm : ∀ j ∈ range (n + 1),
          ((-(X ^ 2) : ℝ[X]) ^ j * (1 : ℝ[X]) ^ (n - j) * ((n.choose j : ℕ) : ℝ[X])).coeff
            (2 * m) = if j = m then (-1 : ℝ) ^ m * (n.choose m : ℝ) else 0 := fun j _ ↦ by
        rw [one_pow, mul_one, show (-(X ^ 2) : ℝ[X]) = C (-1) * X ^ 2 by
          rw [map_neg, map_one, neg_one_mul], mul_pow, ← map_pow]
        have hrew : C ((-1 : ℝ) ^ j) * (X ^ 2) ^ j * ((n.choose j : ℕ) : ℝ[X]) =
            C ((-1 : ℝ) ^ j * (n.choose j : ℝ)) * X ^ (2 * j) := by
          rw [← C_eq_natCast, ← pow_mul, mul_right_comm, ← map_mul]
        rw [hrew, coeff_C_mul, coeff_X_pow]
        by_cases hjm : j = m
        · subst hjm; simp
        · simp [hjm, show 2 * m ≠ 2 * j by omega]
      rw [sum_congr rfl hterm, sum_ite_eq']
      by_cases hmn : m ≤ n
      · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)]
      · have hnot : m ∉ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
        simp [hnot, Nat.choose_eq_zero_of_lt (Nat.not_le.mp hmn)]
    rw [hL, hR] at hcoeff; rw [hQev]; simp only [Ring.choose_natCast]; linarith
  have hQ0 : Q = 0 := by
    by_contra hne
    have hsub : (range (Q.natDegree + 1)).image (Nat.cast : ℕ → ℝ) ⊆ Q.roots.toFinset := by
      intro y hy; rcases mem_image.mp hy with ⟨n, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hQ_nat n))
    have h1 := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Q))
    rw [Finset.card_image_of_injective _ Nat.cast_injective, card_range] at h1; omega
  have hQr := congrArg (eval r) hQ0
  rw [eval_zero, hQev, sub_eq_zero] at hQr; exact hQr

/-- Exact evaluation at `x = 0` for even-degree ultraspherical Jacobi polynomials:
`P_{2m}^{(α, α)}(0) = (-1)^m * (1 / 4)^m * Ring.choose (α + 2m) m`. -/
theorem eval_zero_jacobiPoly_even (α : ℝ) (m : ℕ) :
    (jacobiPoly ℝ α α (2 * m)).eval 0 =
      (-1 : ℝ) ^ m * (1 / 4 : ℝ) ^ m * Ring.choose (α + ((2 * m : ℕ) : ℝ)) m := by
  rw [jacobiPoly_def, eval_finsetSum]
  have hterm : ∀ k ∈ range (2 * m + 1),
      (C (Ring.choose (α + ((2 * m : ℕ) : ℝ)) k *
          Ring.choose (α + ((2 * m : ℕ) : ℝ)) (2 * m - k)) *
        (C (2 : ℝ)⁻¹ * (X - 1)) ^ (2 * m - k) * (C (2 : ℝ)⁻¹ * (X + 1)) ^ k).eval 0 =
      (1 / 4 : ℝ) ^ m * ((-1 : ℝ) ^ (2 * m - k) * Ring.choose (α + ((2 * m : ℕ) : ℝ)) k *
        Ring.choose (α + ((2 * m : ℕ) : ℝ)) (2 * m - k)) := by
    intro k hk; have hk2m : k ≤ 2 * m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
    rw [show (2 : ℝ)⁻¹ * (0 - 1) = -(1 / 2 : ℝ) by norm_num,
      show (2 : ℝ)⁻¹ * (0 + 1) = (1 / 2 : ℝ) by norm_num, neg_pow,
      show Ring.choose (α + ↑(2 * m)) k * Ring.choose (α + ↑(2 * m)) (2 * m - k) *
          ((-1 : ℝ) ^ (2 * m - k) * (1 / 2 : ℝ) ^ (2 * m - k)) * (1 / 2 : ℝ) ^ k =
        ((1 / 2 : ℝ) ^ (2 * m - k) * (1 / 2 : ℝ) ^ k) *
          ((-1 : ℝ) ^ (2 * m - k) * Ring.choose (α + ↑(2 * m)) k *
            Ring.choose (α + ↑(2 * m)) (2 * m - k)) by ring,
      ← pow_add, Nat.sub_add_cancel hk2m, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  rw [sum_congr rfl hterm, ← mul_sum, sum_neg_one_pow_choose_mul_choose_even]; ring

private lemma exists_const_lower_nat_of_eventually {f g : ℕ → ℝ}
    (hf : ∀ n, 1 ≤ n → 0 < f n) (hg : ∀ n, 1 ≤ n → 0 < g n)
    (hev : ∃ c, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * g n ≤ f n) :
    ∃ c, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * g n ≤ f n := by
  obtain ⟨c₀, hc₀, hbound⟩ := hev; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbound
  let S : Finset ℕ := Ico 1 (max N₀ 2)
  have hSne : S.Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let c₁ := S.inf' hSne (fun n ↦ f n / g n)
  have hc₁ : 0 < c₁ := (lt_inf'_iff hSne).mpr fun n hn ↦
    div_pos (hf n (mem_Ico.mp hn).1) (hg n (mem_Ico.mp hn).1)
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, fun n hn ↦ ?_⟩
  by_cases hnN : max N₀ 2 ≤ n
  · exact (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) (hg n hn).le).trans
      (hN₀ n ((le_max_left N₀ 2).trans hnN))
  · exact (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (hg n hn).le).trans
      ((le_div_iff₀ (hg n hn)).mp (inf'_le _ (mem_Ico.mpr ⟨hn, not_le.mp hnN⟩)))

/-- Sharpness lower bound at `x = 0` for even-degree ultraspherical Jacobi polynomials (`-1 < α`):
`c * (2m) ^ (-1 / 2) ≤ |P_{2m}^{(α, α)}(0)|` for all `m ≥ 1`. -/
theorem exists_const_mul_rpow_le_abs_eval_zero_jacobiPoly_even {α : ℝ} (hα : -1 < α) :
    ∃ c > 0, ∀ m : ℕ, 1 ≤ m →
      c * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |(jacobiPoly ℝ α α (2 * m)).eval 0| := by
  obtain ⟨c₁, _, hc₁, _, h1⟩ := Real.isTheta_Gamma_two_mul_add_div_Gamma_two_mul_add (α + 1) 1
  obtain ⟨c₂, _, hc₂, _, h2⟩ := Real.isTheta_Gamma_add_div_Gamma_add 1 (α + 1)
  refine exists_const_lower_nat_of_eventually (fun m hm ↦ ?_)
    (fun m hm ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) ?_
  · rw [eval_zero_jacobiPoly_even, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos := ring_choose_add_sub_one_pos (r := α + (m : ℝ) + 1) (by linarith) m
    rw [show (m : ℝ) + (α + (m : ℝ) + 1) - 1 = α + ((2 * m : ℕ) : ℝ) by push_cast; ring] at hpos
    exact mul_pos (by positivity) (lt_of_lt_of_le hpos (le_abs_self _))
  · refine ⟨c₁ * c₂ / Real.sqrt Real.pi, by positivity, ?_⟩
    filter_upwards [h1, h2, eventually_ge_atTop 1] with m hm1 hm2 hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG2 : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hch_eq : Ring.choose (α + ((2 * m : ℕ) : ℝ)) m =
        ((2 * m).choose m : ℝ) *
          (Real.Gamma (2 * (m : ℝ) + (α + 1)) / Real.Gamma (2 * (m : ℝ) + 1)) *
          (Real.Gamma ((m : ℝ) + 1) / Real.Gamma ((m : ℝ) + (α + 1))) := by
      have hid := Gamma_add_nat_add_one_div_factorial (α := α + (m : ℝ)) (by linarith) m
      rw [show α + (m : ℝ) + (m : ℝ) + 1 = 2 * (m : ℝ) + α + 1 by ring,
        show α + (m : ℝ) + 1 = (m : ℝ) + (α + 1) by ring] at hid
      have hcho : ((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2 * m)! : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m zero_lt_two)
          rwa [show 2 * m - m = m by omega] at h : (2 * m).choose m * m ! * m ! = (2 * m)!)
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hLHS : Ring.choose (α + ((2 * m : ℕ) : ℝ)) m =
          Real.Gamma (2 * (m : ℝ) + α + 1) / ((m ! : ℝ) * Real.Gamma ((m : ℝ) + (α + 1))) := by
        rw [show α + ((2 * m : ℕ) : ℝ) = (α + (m : ℝ)) + (m : ℝ) by push_cast; ring]
        rw [eq_div_iff (mul_ne_zero hmf (by simpa [add_assoc] using hG2))]
        have := congrArg (· * (m ! : ℝ)) hid
        rw [div_mul_cancel₀ _ hmf] at this; linarith
      have h2m_gam : ((2 * m)! : ℝ) = Real.Gamma (2 * (m : ℝ) + 1) := by
        rw [← Real.Gamma_nat_eq_factorial (2 * m)]; push_cast; rfl
      rw [hLHS, show ((2 * m).choose m : ℝ) = ((2 * m)! : ℝ) / ((m ! : ℝ) * (m ! : ℝ)) by
        rw [← hcho]; field_simp [hmf], h2m_gam, ← Real.Gamma_nat_eq_factorial m]
      field_simp [hmf, hG2, (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (m : ℝ) + 1)).ne']
      ring_nf
    have hch_nn : 0 ≤ Ring.choose (α + ((2 * m : ℕ) : ℝ)) m := by
      have h := ring_choose_add_sub_one_pos (r := α + (m : ℝ) + 1) (by linarith) m
      rw [show (m : ℝ) + (α + (m : ℝ) + 1) - 1 = α + ((2 * m : ℕ) : ℝ) by push_cast; ring] at h
      exact h.le
    have hwal' : 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) <
        (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ) := by
      have hsqp : 0 < Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := Real.sqrt_pos.mpr (by positivity)
      have hwal := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose m
      rw [div_lt_iff₀ hsqp] at hwal
      calc 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))
          = (4 : ℝ) ^ m / ((4 : ℝ) ^ m * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) := by
            field_simp [hsqp.ne']
        _ < (((2 * m).choose m : ℝ) * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) /
              ((4 : ℝ) ^ m * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) := by gcongr
        _ = (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ) := by
            rw [one_div_pow]; field_simp [hsqp.ne']
    have hsqrt_le : (Real.sqrt Real.pi)⁻¹ * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
      rw [Real.rpow_neg h2m_pos.le, ← Real.sqrt_eq_rpow ((2 * m : ℕ) : ℝ), ← mul_inv,
        ← Real.sqrt_mul Real.pi_pos.le, ← one_div]
      refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt ?_)
      have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast; nlinarith [Real.pi_pos]
    have hcancel : (m : ℝ) ^ α * (m : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
    simp only [show (α + 1) - 1 = α by ring, show 1 - (α + 1) = -α by ring] at hm1 hm2
    have h1_nn : 0 ≤ c₁ * (m : ℝ) ^ α := mul_nonneg hc₁.le (Real.rpow_nonneg hm_pos.le _)
    have h2_nn : 0 ≤ c₂ * (m : ℝ) ^ (-α) := mul_nonneg hc₂.le (Real.rpow_nonneg hm_pos.le _)
    have hG2_nn : 0 ≤ Real.Gamma ((m : ℝ) + 1) / Real.Gamma ((m : ℝ) + (α + 1)) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
    have hG1_nn : 0 ≤ Real.Gamma (2 * (m : ℝ) + (α + 1)) / Real.Gamma (2 * (m : ℝ) + 1) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
    rw [eval_zero_jacobiPoly_even, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg hch_nn, hch_eq]
    calc _ = (c₁ * (m : ℝ) ^ α * (c₂ * (m : ℝ) ^ (-α))) *
            ((Real.sqrt Real.pi)⁻¹ * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [show c₁ * (m : ℝ) ^ α * (c₂ * (m : ℝ) ^ (-α)) =
              c₁ * c₂ * ((m : ℝ) ^ α * (m : ℝ) ^ (-α)) by ring, hcancel, mul_one]; ring
      _ ≤ _ := (mul_le_mul (mul_le_mul hm1.1 hm2.1 h2_nn hG1_nn)
          (hsqrt_le.trans hwal'.le) (by positivity) (mul_nonneg hG1_nn hG2_nn)).trans_eq (by ring)

/-- Sharpness witness for `α < -1 / 2`: for `-1 < α < -1 / 2`, `|P_n^{(α, α)}(0)|` is NOT
`O(n ^ α)`. -/
theorem not_exists_abs_eval_zero_jacobiPoly_le_rpow_of_lt_neg_half {α : ℝ} (hα : -1 < α)
    (hα2 : α < -1 / 2) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(jacobiPoly ℝ α α n).eval 0| ≤ C * (n : ℝ) ^ α := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc, hlo⟩ := exists_const_mul_rpow_le_abs_eval_zero_jacobiPoly_even hα
  have htend : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < -(1 / 2 : ℝ) - α)).comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m zero_lt_two) tendsto_id))
  obtain ⟨m, hmgt, hm1⟩ := ((tendsto_atTop.mp htend (max C 0 / c + 1)).and
    (eventually_ge_atTop 1)).exists
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle := mul_le_mul_of_nonneg_right ((hlo m hm1).trans (hC (2 * m) (by omega)))
    (Real.rpow_pos_of_pos h2m_pos (-α)).le
  rw [mul_assoc, ← Real.rpow_add h2m_pos, mul_assoc, ← Real.rpow_add h2m_pos,
    add_neg_cancel, Real.rpow_zero, mul_one, show -(1 / 2 : ℝ) + -α = -(1 / 2 : ℝ) - α by ring]
    at hle
  have hlt : max C 0 < c * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - α) := by
    have := (div_lt_iff₀ hc).mp (lt_of_lt_of_le (lt_add_one (max C 0 / c)) hmgt); linarith
  linarith [le_max_left C 0]

end Polynomial

