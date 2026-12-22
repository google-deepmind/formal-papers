module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PaperLib.NumberTheory.LFunctions.PostnikovLargeN

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.LFunctions.PostnikovCharSum
import PaperLib.NumberTheory.LSeries.PostnikovRegimeA

/-!
# Unified Prime-Power Postnikov–Korobov Twisted Character Sum Bounds

Combines the Regime A Postnikov–Korobov bound (`PostnikovRegimeA`), the Regime B and
small-conductor Taylor–Korobov bounds, and the large-`N` Abel summation / residue-class Weyl
bounds (`PostnikovLargeN`) to prove the complete unconditional twisted character sum bound for
primitive Dirichlet characters of prime-power conductor `q = p ^ γ` (including `γ = 0`,
corresponding to `riemannZeta`).

## Main declarations

* `DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_postnikov_regimeB`: Regime B bound
  for `(p ^ γ) ^ 15 < |t|` and `exp (C₁ * (log |t|)^(2/3)) ≤ N ≤ |t| ^ (7 / 10)`.
* `DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_large_t`: general modulus `q ≥ 1`
  Vinogradov–Korobov twisted character sum bound for large `|t| ≥ T₀` and `q ≤ N ^ (1 / 2)`.
* `DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_postnikov`: unified Postnikov–Korobov
  bound for `γ ≥ γ₀(p)` and `exp (C₁ * (log H)^(2/3)) ≤ N ≤ H ^ (3 / 5)`.
* `DirichletCharacter.exists_norm_sum_primePow_cpow_neg_I_le`: complete unified bound for all
  `γ : ℕ` (including `γ = 0`), primitive `χ : DirichletCharacter ℂ (p ^ γ)`, `H₀ ≤ H`, and
  `exp ((log H)^(2/3)) ≤ N ≤ 4 * H ^ 3` with `N < M ≤ 2 * N`.
-/

@[expose] public section

open Complex Real Finset Filter

namespace DirichletCharacter

/-! ### Section 1: Elementary Helpers -/

private lemma log_le_self_of_pos_B {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

private lemma two_le_exp_one_B : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]

private lemma two_pow_le_exp_nat_B (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one_B n
  rwa [← Real.exp_natCast_mul, mul_one] at h

private lemma log_two_le_one_B : Real.log 2 ≤ 1 := by
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) two_le_exp_one_B
    _ = 1 := Real.log_exp 1

private lemma half_le_log_two_B : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_floor_exp_bounds_B {u : ℝ} (hu : 2 ≤ u) :
    let X := Nat.floor (Real.exp u)
    1 ≤ X ∧ u - 1 ≤ Real.log (X : ℝ) ∧ Real.log (X : ℝ) ≤ u := by
  intro X
  have hexp_ge : (4 : ℝ) ≤ Real.exp u := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ Real.exp ((2 : ℕ) : ℝ) := two_pow_le_exp_nat_B 2
      _ ≤ Real.exp u := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : Real.exp u < (X : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
    rw [h0, Nat.cast_zero] at hlt; linarith)
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX1
  have hX_le : (X : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hX_ge : Real.exp u / 2 ≤ (X : ℝ) := by
    have : Real.exp u < (X : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u); linarith
  refine ⟨hX1, ?_, ?_⟩
  · calc u - 1 ≤ u - Real.log 2 := by linarith [log_two_le_one_B]
      _ = Real.log (Real.exp u / 2) := by
          rw [Real.log_div (Real.exp_pos u).ne' (by norm_num), Real.log_exp]
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (by positivity) hX_ge
  · calc Real.log (X : ℝ) ≤ Real.log (Real.exp u) := Real.log_le_log hX_pos hX_le
      _ = u := Real.log_exp u

private lemma primePow_log_lower_bounds_B {p γ : ℕ} (hp : p.Prime)
    (hγ : 4 * p ^ 2 + 10 ^ 17 ≤ γ) :
    let logq : ℝ := Real.log ((p ^ γ : ℕ) : ℝ)
    (6 * 10 ^ 16 : ℝ) ≤ logq ∧
      (10 ^ 5 : ℝ) * max 1 (Real.log (p : ℝ)) ≤ (10 ^ 5 : ℝ) * logq ^ (2 / 3 : ℝ) := by
  intro logq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  have hlogp_ge : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) :=
    half_le_log_two_B.trans (Real.log_le_log (by norm_num) hp2)
  have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) := log_le_self_of_pos_B hp_pos
  have hlogq_eq : logq = (γ : ℝ) * Real.log (p : ℝ) := by
    change Real.log ((p ^ γ : ℕ) : ℝ) = _; rw [Nat.cast_pow, Real.log_pow]
  have hγ_r : (4 * (p : ℝ) ^ 2 + 10 ^ 17 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hlogq_ge : (6 * 10 ^ 16 : ℝ) ≤ logq := by
    rw [hlogq_eq]
    have h1 : (10 ^ 17 : ℝ) ≤ (γ : ℝ) := by nlinarith
    have h2 : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hlog2_06 : (0.6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hlogq_pos : 0 < logq := by linarith
  have hmax_le : max 1 (Real.log (p : ℝ)) ≤ logq ^ (2 / 3 : ℝ) := by
    have hmax_nn : 0 ≤ max 1 (Real.log (p : ℝ)) := by positivity
    have hmax_le_p : max 1 (Real.log (p : ℝ)) ≤ (p : ℝ) := max_le (by linarith) hlogp_le
    have hlogq_p2 : (2 : ℝ) * (p : ℝ) ^ 2 ≤ logq := by
      rw [hlogq_eq]
      have : (4 * (p : ℝ) ^ 2 : ℝ) ≤ (γ : ℝ) := by linarith
      nlinarith
    have hcube : (max 1 (Real.log (p : ℝ))) ^ 3 ≤ (logq ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast (logq ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hlogq_pos.le]
      norm_num
      have h1 : (max 1 (Real.log (p : ℝ))) ^ 3 ≤ (p : ℝ) ^ 3 :=
        pow_le_pow_left₀ hmax_nn hmax_le_p 3
      have h2 : (p : ℝ) ^ 3 ≤ 4 * (p : ℝ) ^ 4 := by
        have hp3_nn : (0 : ℝ) ≤ (p : ℝ) ^ 3 := pow_nonneg hp_pos.le 3
        calc (p : ℝ) ^ 3 = (p : ℝ) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (p : ℝ) ^ 3 * (4 * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) hp3_nn
          _ = 4 * (p : ℝ) ^ 4 := by ring
      have h3 : 4 * (p : ℝ) ^ 4 ≤ logq ^ 2 := by nlinarith
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
  exact ⟨hlogq_ge, mul_le_mul_of_nonneg_left hmax_le (by positivity)⟩

/-- Trivial bound `‖∑_{N < n ≤ M} χ(n) n^{-it}‖ ≤ N` for `M ≤ 2 * N` and `1 ≤ q`. -/
private lemma norm_sum_cpow_neg_I_le_triv {q N M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hM2N : M ≤ 2 * N) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤ (N : ℝ) := by
  have hle := norm_sum_le (Finset.Icc (N + 1) M) fun n ↦ χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
  refine hle.trans ?_
  have hterm : ∀ n ∈ Finset.Icc (N + 1) M,
      ‖χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤ (1 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [norm_mul]
    have hχ : ‖χ n‖ ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod q)
      · rcases hu with ⟨u, hu⟩
        have hpow : χ n ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
            Units.val_one, map_one]
        have hn1 : ‖χ n‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← norm_pow, hpow, norm_one]
        have hne : Fintype.card (ZMod q)ˣ ≠ 0 := Fintype.card_pos.ne'
        exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hne).mp hn1)
      · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
    have hcp : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp [Complex.mul_re, Real.rpow_zero]
    rw [hcp, mul_one]; exact hχ
  calc ∑ n ∈ Finset.Icc (N + 1) M, ‖χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖
      ≤ ∑ _n ∈ Finset.Icc (N + 1) M, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc (N + 1) M).card : ℝ) := by simp
    _ ≤ (N : ℝ) := by
        exact_mod_cast (show (Finset.Icc (N + 1) M).card ≤ N by rw [Nat.card_Icc]; omega)

/-- Any power saving `H ^ (-δ)` dominates `exp (-c₀ * (log N)^3 / (log H)^2)` whenever
`4 ≤ H`, `1 ≤ N ≤ 4 * H ^ 3`, and `64 * c₀ ≤ δ`. -/
private lemma rpow_neg_le_exp_saving {H N δ c₀ : ℝ} (hH : 4 ≤ H) (hN1 : 1 ≤ N)
    (hN_hi : N ≤ 4 * H ^ 3) (hδ : 0 < δ) (hc : 64 * c₀ ≤ δ) :
    H ^ (-δ) ≤ Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) := by
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogN_le : Real.log N ≤ 4 * Real.log H := by
    have h1 : N ≤ H ^ 4 := by
      have h4 : 4 * H ^ 3 ≤ H * H ^ 3 := mul_le_mul_of_nonneg_right hH (pow_nonneg hH_pos.le 3)
      linarith [show H * H ^ 3 = H ^ 4 by ring]
    calc Real.log N ≤ Real.log (H ^ 4) := Real.log_le_log (by linarith) h1
      _ = 4 * Real.log H := by rw [Real.log_pow]; norm_num
  have hcube : (Real.log N) ^ 3 ≤ 64 * (Real.log H) ^ 3 := by
    have h1 := pow_le_pow_left₀ hlogN_nn hlogN_le 3
    linarith [show (4 * Real.log H) ^ 3 = 64 * (Real.log H) ^ 3 by ring]
  have hdiv : (Real.log N) ^ 3 / (Real.log H) ^ 2 ≤ 64 * Real.log H := by
    rw [div_le_iff₀ (pow_pos hlogH_pos 2)]
    linarith [show 64 * Real.log H * (Real.log H) ^ 2 = 64 * (Real.log H) ^ 3 by ring]
  rw [Real.rpow_def_of_pos hH_pos]
  apply Real.exp_le_exp.mpr
  have hmul : c₀ * ((Real.log N) ^ 3 / (Real.log H) ^ 2) ≤ δ * Real.log H := by
    by_cases hc0 : 0 ≤ c₀
    · calc c₀ * ((Real.log N) ^ 3 / (Real.log H) ^ 2)
          ≤ c₀ * (64 * Real.log H) := mul_le_mul_of_nonneg_left hdiv hc0
        _ = (64 * c₀) * Real.log H := by ring
        _ ≤ δ * Real.log H := mul_le_mul_of_nonneg_right hc hlogH_pos.le
    · have h1 : c₀ * ((Real.log N) ^ 3 / (Real.log H) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc0) (by positivity)
      have h2 : 0 ≤ δ * Real.log H := by positivity
      linarith
  have hL : Real.log H * (-δ) = -(δ * Real.log H) := by ring
  have hR : -c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2 =
      -(c₀ * ((Real.log N) ^ 3 / (Real.log H) ^ 2)) := by ring
  rw [hL, hR]; linarith

/-- For `x ≥ Real.exp 2000`, `1 + Real.log x ≤ x ^ (1 / 20 : ℝ)`. -/
private lemma one_add_log_le_rpow_inv20 {x : ℝ} (hx : Real.exp 2000 ≤ x) :
    1 + Real.log x ≤ x ^ (1 / 20 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : 2000 ≤ Real.log x := by
    calc (2000 : ℝ) = Real.log (Real.exp 2000) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.rpow_def_of_pos hx_pos]
  have h1 : (Real.log x / 20) ^ 2 / 4 ≤ Real.exp (Real.log x / 20) := by
    have ha : Real.log x / 40 ≤ Real.exp (Real.log x / 40) :=
      (Real.add_one_le_exp _).trans' (by linarith)
    have hsq := pow_le_pow_left₀ (by linarith) ha 2
    rw [← Real.exp_natCast_mul] at hsq
    have heq : (2 : ℕ) * (Real.log x / 40) = Real.log x / 20 := by push_cast; ring
    rw [heq] at hsq; linarith
  have h2 : 1 + Real.log x ≤ (Real.log x / 20) ^ 2 / 4 := by nlinarith only [hlogx]
  have h3 : Real.log x * (1 / 20 : ℝ) = Real.log x / 20 := by ring
  rw [h3]; exact h2.trans h1

/-- Residue-class Weyl conversion to `100 * N * exp (-c₀ * (log N)^3 / (log H)^2)` when
`1000 ≤ log |t|`, `2 * q * |t|^(3/5) ≤ N ≤ 4 * H^3`, `q ≤ N * H^(-1/200)`,
`H ^ (1 / 20 : ℝ) ≤ |t| ^ (1 / 20 : ℝ) * 2` (specifically `H ≤ 2 * |t| ^ 2` so
`|t| ^ (-1/20) ≤ 2 * H ^ (-1/40)`), and `64 * c₀ ≤ 1 / 200`. -/
private lemma norm_sum_le_of_residue_weyl_saving {q N M : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {t H c₀ : ℝ}
    (hH4 : 4 ≤ H) (hN1 : (1 : ℝ) ≤ (N : ℝ)) (hN_hi : (N : ℝ) ≤ 4 * H ^ 3)
    (ht_ge : Real.exp 2000 ≤ |t|)
    (hNlo : 2 * (q : ℝ) * |t| ^ (3 / 5 : ℝ) ≤ (N : ℝ))
    (hq_small : (q : ℝ) ≤ (N : ℝ) * H ^ (-(1 / 200 : ℝ)))
    (ht_H : H ≤ 2 * |t| ^ (2 : ℝ))
    (hc : 64 * c₀ ≤ 1 / 200) (hNM : N < M) (hM2N : M ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      100 * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.exp_pos _) ht_ge
  have hH_pos : 0 < H := by linarith
  have ht32 : 32 ≤ |t| := by
    have h1 : (32 : ℝ) ≤ Real.exp 2000 := by
      have := Real.add_one_le_exp (2000 : ℝ); linarith
    exact h1.trans ht_ge
  have hweyl := norm_sum_mul_cpow_neg_I_le_residue_weyl χ ht32 hNlo hNM hM2N
  have hlog_le : 1 + Real.log |t| ≤ |t| ^ (1 / 20 : ℝ) := one_add_log_le_rpow_inv20 ht_ge
  have ht_pow_le : |t| ^ (-(1 / 10 : ℝ)) * (1 + Real.log |t|) ≤ |t| ^ (-(1 / 20 : ℝ)) := by
    calc |t| ^ (-(1 / 10 : ℝ)) * (1 + Real.log |t|)
        ≤ |t| ^ (-(1 / 10 : ℝ)) * |t| ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos ht_pos _).le
      _ = |t| ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add ht_pos]; norm_num
  have ht_to_H : |t| ^ (-(1 / 20 : ℝ)) ≤ 2 * H ^ (-(1 / 200 : ℝ)) := by
    have h1 : (H / 2) ^ (1 / 2 : ℝ) ≤ |t| := by
      have hdiv : H / 2 ≤ |t| ^ (2 : ℝ) := by linarith
      calc (H / 2) ^ (1 / 2 : ℝ) ≤ (|t| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
        _ = |t| := by rw [← Real.rpow_mul ht_pos.le]; norm_num
    have h2 : H ^ (1 / 200 : ℝ) ≤ 2 * |t| ^ (1 / 20 : ℝ) := by
      have hH2_ge : H ^ (1 / 40 : ℝ) ≤ 2 * (H / 2) ^ (1 / 40 : ℝ) := by
        rw [Real.div_rpow hH_pos.le (by norm_num)]
        have h2p : (2 : ℝ) ^ (1 / 40 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 40 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        calc H ^ (1 / 40 : ℝ) * (2 : ℝ) ^ (1 / 40 : ℝ)
            ≤ H ^ (1 / 40 : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left h2p (Real.rpow_pos_of_pos hH_pos _).le
          _ = 2 * H ^ (1 / 40 : ℝ) := by ring
      have hH_mono : H ^ (1 / 200 : ℝ) ≤ H ^ (1 / 40 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : (H / 2) ^ (1 / 40 : ℝ) ≤ |t| ^ (1 / 20 : ℝ) := by
        calc (H / 2) ^ (1 / 40 : ℝ) = ((H / 2) ^ (1 / 2 : ℝ)) ^ (1 / 20 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ |t| ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      linarith
    rw [Real.rpow_neg ht_pos.le, Real.rpow_neg hH_pos.le, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_pos_of_pos hH_pos _)]
    linarith
  have hsave := rpow_neg_le_exp_saving hH4 hN1 hN_hi (by norm_num : (0 : ℝ) < 1 / 200) hc
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by linarith
  calc ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖
      ≤ 6 * (q : ℝ) + 34 * (N : ℝ) * |t| ^ (-(1 / 10 : ℝ)) * (1 + Real.log |t|) := hweyl
    _ = 6 * (q : ℝ) + 34 * (N : ℝ) * (|t| ^ (-(1 / 10 : ℝ)) * (1 + Real.log |t|)) := by ring
    _ ≤ 6 * ((N : ℝ) * H ^ (-(1 / 200 : ℝ))) + 34 * (N : ℝ) * (2 * H ^ (-(1 / 200 : ℝ))) := by
        have h1 : 6 * (q : ℝ) ≤ 6 * ((N : ℝ) * H ^ (-(1 / 200 : ℝ))) := by gcongr
        have h2 : 34 * (N : ℝ) * (|t| ^ (-(1 / 10 : ℝ)) * (1 + Real.log |t|)) ≤
            34 * (N : ℝ) * (2 * H ^ (-(1 / 200 : ℝ))) :=
          mul_le_mul_of_nonneg_left (ht_pow_le.trans ht_to_H) (by positivity)
        linarith
    _ = 74 * (N : ℝ) * H ^ (-(1 / 200 : ℝ)) := by ring
    _ ≤ 100 * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by
        have h74 : 74 * (N : ℝ) * H ^ (-(1 / 200 : ℝ)) ≤ 100 * (N : ℝ) * H ^ (-(1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hH_pos _).le
        exact h74.trans (mul_le_mul_of_nonneg_left hsave (by positivity))

private lemma combine_bilinear_errors_B {S : Finset ℕ} {K X Y D N : ℕ} {t E_save : ℝ}
    {val : ℝ} {θ : ℕ → Fin K → ℝ}
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hY_pos : (0 : ℝ) < (Y : ℝ))
    (hcard : (S.card : ℝ) ≤ (N : ℝ))
    (hbilin : val ≤ 2 * ((D * X * Y : ℕ) : ℝ) +
      |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
      (1 / ((X : ℝ) * (Y : ℝ))) * ∑ n ∈ S, ‖bilinearWeylSum K X Y (θ n)‖)
    (hbd : 2 * ((D * X * Y : ℕ) : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-E_save))
    (htay : |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
      (N : ℝ) * Real.exp (-E_save))
    (hweyl : ∀ n ∈ S, ‖bilinearWeylSum K X Y (θ n)‖ ≤ ((X : ℝ) * (Y : ℝ)) * Real.exp (-E_save)) :
    val ≤ 4 * (N : ℝ) * Real.exp (-E_save) := by
  have hXY_pos : (0 : ℝ) < (X : ℝ) * (Y : ℝ) := mul_pos hX_pos hY_pos
  have hsum : (1 / ((X : ℝ) * (Y : ℝ))) * ∑ n ∈ S, ‖bilinearWeylSum K X Y (θ n)‖ ≤
      (N : ℝ) * Real.exp (-E_save) := by
    calc _ ≤ (1 / ((X : ℝ) * (Y : ℝ))) *
            ∑ _n ∈ S, (((X : ℝ) * (Y : ℝ)) * Real.exp (-E_save)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hweyl) (by positivity)
      _ = (S.card : ℝ) * Real.exp (-E_save) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hXY_pos.ne']
      _ ≤ (N : ℝ) * Real.exp (-E_save) := by gcongr
  linarith

private lemma taylor_regime_bd_tay_errors_B
    {D K X Y N : ℕ} {t : ℝ}
    (hN : 1 ≤ N) (ht_pos : 0 < |t|) (hD_pos : 1 ≤ D)
    (hlogN_pos : 0 < Real.log (N : ℝ))
    (hlogN_hi : Real.log (N : ℝ) ≤ (7 / 10 : ℝ) * Real.log |t|)
    (hD_hi : Real.log (D : ℝ) ≤ (7 / 10 : ℝ) * Real.log (N : ℝ))
    (hK_ge : 20 * (Real.log |t| / Real.log (N : ℝ)) ≤ (K : ℝ))
    (hX_le : (X : ℝ) ≤ Real.exp ((18 / 100 : ℝ) * Real.log (N : ℝ)))
    (hY_le : (Y : ℝ) ≤ Real.exp ((5 / 100 : ℝ) * Real.log (N : ℝ))) :
    let E_save : ℝ := (10 ^ (-17 : ℤ) : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2
    2 * ((D * X * Y : ℕ) : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-E_save) ∧
      |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
        (N : ℝ) * Real.exp (-E_save) :=
  PaperLib.DirichletCharacter.taylor_shift_and_remainder_le
    (β := 7 / 10) (δ₁ := 7 / 10) (b_X := 18 / 100) (b_Y := 5 / 100)
    (k_lo := 20) (c₀ := (10 ^ (-17 : ℤ) : ℝ))
    hN ht_pos hD_pos hlogN_pos (by norm_num) (by norm_num) (by norm_num)
    hlogN_hi hD_hi hK_ge hX_le hY_le (by norm_num) (by norm_num)

private lemma norm_bilinearWeylSum_le_of_taylor_window_B
    {D K X Y N M n : ℕ} {t : ℝ} {θ : Fin K → ℝ}
    (hN : 1 ≤ N) (hM2N : M ≤ 2 * N) (hn_lo : N < n) (hn_hi : n ≤ M)
    (ht_pos : 0 < |t|) (hD_pos : 1 ≤ D)
    (hlogN_lo : (10 ^ 5 : ℝ) * (Real.log |t|) ^ (2 / 3 : ℝ) ≤ Real.log (N : ℝ))
    (hlogN_1e5 : (10 ^ 5 : ℝ) ≤ Real.log (N : ℝ))
    (hlogN_hi : Real.log (N : ℝ) ≤ (7 / 10 : ℝ) * Real.log |t|)
    (hD_lo : (699 / 1000 : ℝ) * Real.log (N : ℝ) ≤ Real.log (D : ℝ))
    (hD_hi : Real.log (D : ℝ) ≤ (7 / 10 : ℝ) * Real.log (N : ℝ))
    (hK_def : K = Nat.ceil (20 * (Real.log |t| / Real.log (N : ℝ))))
    (hX_def : X = Nat.floor (Real.exp ((18 / 100 : ℝ) * Real.log (N : ℝ))))
    (hY_def : Y = Nat.floor (Real.exp ((5 / 100 : ℝ) * Real.log (N : ℝ))))
    (hθ_good : ∀ j : Fin K,
      5 * (Real.log |t| / Real.log (N : ℝ)) ≤ ((j : ℕ) + 1 : ℝ) →
      ((j : ℕ) + 1 : ℝ) ≤ 10 * (Real.log |t| / Real.log (N : ℝ)) →
        θ j = -((-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
          ((D : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1))) :
    ‖bilinearWeylSum K X Y θ‖ ≤
      ((X : ℝ) * (Y : ℝ)) *
        Real.exp (-(10 ^ (-17 : ℤ) : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by
  let logN : ℝ := Real.log (N : ℝ)
  let logt : ℝ := Real.log |t|
  let L : ℝ := logt / logN
  have hlogN_pos : 0 < logN := by linarith only [hlogN_1e5]
  have hlogt_pos : 0 < logt := by linarith only [hlogN_1e5, hlogN_hi]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge : (10 / 7 : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlogN_pos]; linarith only [hlogN_hi]
  have hn_log : Real.log (n : ℝ) ≤ (1 + 1 / 1000 : ℝ) * logN := by
    have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn_hi.trans hM2N
    calc Real.log (n : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hn_pos hn_le
      _ = Real.log 2 + logN := by rw [Real.log_mul (by norm_num) hN_pos.ne']
      _ ≤ (1 + 1 / 1000 : ℝ) * logN := by linarith only [log_two_le_one_B, hlogN_1e5]
  have hw₂K : 10 * L ≤ (K : ℝ) := by
    have hK_ge : 20 * L ≤ (K : ℝ) := by rw [hK_def]; exact Nat.le_ceil _
    linarith only [hK_ge, hL_ge]
  have hK_le : (K : ℝ) ≤ 21 * L := by
    rw [hK_def]
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * L)
    linarith only [h1, hL_ge]
  obtain ⟨hX1, hlogX_lo_raw, hlogX_hi⟩ :=
    log_floor_exp_bounds_B (u := (18 / 100 : ℝ) * logN) (by linarith only [hlogN_1e5])
  obtain ⟨hY1, hlogY_lo_raw, hlogY_hi⟩ :=
    log_floor_exp_bounds_B (u := (5 / 100 : ℝ) * logN) (by linarith only [hlogN_1e5])
  rw [← hX_def] at hX1 hlogX_lo_raw hlogX_hi
  rw [← hY_def] at hY1 hlogY_lo_raw hlogY_hi
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hX_lo : (179 / 1000 : ℝ) * logN ≤ Real.log (X : ℝ) := by
    linarith only [hlogX_lo_raw, hlogN_1e5]
  have hY_lo : (49 / 1000 : ℝ) * logN ≤ Real.log (Y : ℝ) := by
    linarith only [hlogY_lo_raw, hlogN_1e5]
  have hY_le : (Y : ℝ) ≤ Real.exp ((5 / 100 : ℝ) * logN) := by
    rw [hY_def]; exact Nat.floor_le (Real.exp_pos _).le
  have hXY_hi : Real.log ((X : ℝ) * (Y : ℝ)) ≤ (23 / 100 : ℝ) * logN := by
    rw [Real.log_mul hX_pos.ne' hY_pos.ne']; linarith only [hlogX_hi, hlogY_hi]
  have hCr : Real.exp (-((7 : ℕ) : ℝ)) ≤ (1 / 6 : ℝ) * (1 / 50 : ℝ) / 2 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp7 : (2.7 : ℝ) ^ 7 ≤ Real.exp ((7 : ℕ) : ℝ) := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 7
      rwa [← Real.exp_natCast_mul, mul_one] at h1
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) ((by norm_num : (600 : ℝ) ≤ (2.7 : ℝ) ^ 7).trans hp7)).trans
      (by norm_num)
  have hbase := PaperLib.DirichletCharacter.norm_bilinearWeylSum_le_of_taylor_window
    (C_r := 7) (β := 7 / 10) (δ₀ := 699 / 1000) (δ₁ := 7 / 10) (a_X := 179 / 1000)
    (a_Y := 49 / 1000) (b_Y := 5 / 100) (b_XY := 23 / 100) (w₁ := 5) (w₂ := 10) (k_hi := 21)
    (c₁ := 1 / 6) (α := 1 / 50) (ε_n := 1 / 1000) (η_q := 1 / 50) (M₀ := 10 ^ 5)
    (logN_min := 10 ^ 5)
    hN hn_lo ht_pos hD_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hn_log hlogN_lo hlogN_1e5 hlogN_hi hD_lo hD_hi hw₂K hK_le hX_lo hY_lo
    hY_le hXY_hi hCr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ_good
  refine hbase.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hc : (10 ^ (-17 : ℤ) : ℝ) ≤
      (1 / 6 : ℝ) * (1 / 50 : ℝ) * (179 / 1000 + 49 / 1000) /
        (16 * ((2 + 7 : ℕ) : ℝ) ^ 2 * 21 ^ 2) := by norm_num
  have h1 : (10 ^ (-17 : ℤ) : ℝ) * (logN ^ 3 / logt ^ 2) ≤
      ((1 / 6 : ℝ) * (1 / 50 : ℝ) * (179 / 1000 + 49 / 1000) /
        (16 * ((2 + 7 : ℕ) : ℝ) ^ 2 * 21 ^ 2)) * (logN ^ 3 / logt ^ 2) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  dsimp only [logN, logt] at h1
  rw [show -((1 / 6 : ℝ) * (1 / 50 : ℝ) * (179 / 1000 + 49 / 1000) /
        (16 * ((2 + 7 : ℕ) : ℝ) ^ 2 * 21 ^ 2)) *
      Real.log (N : ℝ) ^ 3 / Real.log |t| ^ 2 =
      -(((1 / 6 : ℝ) * (1 / 50 : ℝ) * (179 / 1000 + 49 / 1000) /
        (16 * ((2 + 7 : ℕ) : ℝ) ^ 2 * 21 ^ 2)) *
        (Real.log (N : ℝ) ^ 3 / Real.log |t| ^ 2)) by ring,
    show -(10 ^ (-17 : ℤ) : ℝ) * Real.log (N : ℝ) ^ 3 / Real.log |t| ^ 2 =
      -((10 ^ (-17 : ℤ) : ℝ) * (Real.log (N : ℝ) ^ 3 / Real.log |t| ^ 2)) by ring]
  exact neg_le_neg h1

/-! ### Section 2: Regime B and Small-Conductor Large-`|t|` Bounds -/

/-- **Regime B Taylor–Korobov twisted character sum bound** for prime-power moduli:
for any prime `p`, there exist `γ₀ ≥ 2` and positive constants `C₁, C₂, c₀` such that for all
`γ ≥ γ₀`, any `χ : DirichletCharacter ℂ (p ^ γ)`, `(p ^ γ) ^ 15 < |t|`, and
`exp (C₁ * (log |t|)^(2/3)) ≤ N ≤ |t| ^ (7 / 10)` with `N < M ≤ 2 * N`,
`‖∑ n ∈ Icc (N + 1) M, χ n * n^(-I * t)‖ ≤ C₂ * N * exp (-c₀ * (log N)^3 / (log |t|)^2)`. -/
theorem exists_norm_sum_mul_cpow_neg_I_le_postnikov_regimeB {p : ℕ} (hp : p.Prime) :
    ∃ γ₀ : ℕ, 2 ≤ γ₀ ∧ ∃ C₁ C₂ c₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₀ ∧
      ∀ (γ : ℕ), γ₀ ≤ γ →
        ∀ (χ : DirichletCharacter ℂ (p ^ γ)),
          ∀ (t : ℝ) (N M : ℕ),
            ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) < |t| →
            Real.exp (C₁ * (Real.log |t|) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
            (N : ℝ) ≤ |t| ^ (7 / 10 : ℝ) →
            N < M → M ≤ 2 * N →
              ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
                C₂ * (N : ℝ) *
                  Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by
  refine ⟨4 * p ^ 2 + 10 ^ 17, by omega, 10 ^ 5, 4, 10 ^ (-17 : ℤ),
    by positivity, by positivity, by positivity, ?_⟩
  intro γ hγ χ t N M ht hN_lo hN_hi _hNM hM2N
  have hq_pos : (0 : ℝ) < ((p ^ γ : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos γ)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  let logq : ℝ := Real.log ((p ^ γ : ℕ) : ℝ)
  have hlogq_eq : logq = (γ : ℝ) * Real.log (p : ℝ) := by
    dsimp only [logq]; rw [Nat.cast_pow, Real.log_pow]
  obtain ⟨hlogq_ge, hC1_ge_max⟩ := primePow_log_lower_bounds_B hp hγ
  have ht_pos : 0 < |t| := lt_trans (Real.rpow_pos_of_pos hq_pos 15) ht
  let logt : ℝ := Real.log |t|
  have hlogt_gt : 15 * logq < logt := by
    calc 15 * logq = Real.log (((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ)) := (Real.log_rpow hq_pos 15).symm
      _ < logt := Real.log_lt_log (Real.rpow_pos_of_pos hq_pos 15) ht
  have hlogq_pos : 0 < logq := by linarith
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_lo
  have hN_pos : 1 ≤ N := Nat.cast_pos.mp hN_pos_r
  let logN : ℝ := Real.log (N : ℝ)
  have hlogN_lo : (10 ^ 5 : ℝ) * logt ^ (2 / 3 : ℝ) ≤ logN := by
    calc (10 ^ 5 : ℝ) * logt ^ (2 / 3 : ℝ)
        = Real.log (Real.exp ((10 ^ 5 : ℝ) * logt ^ (2 / 3 : ℝ))) := (Real.log_exp _).symm
      _ ≤ logN := Real.log_le_log (Real.exp_pos _) hN_lo
  have hlogN_hi : logN ≤ (7 / 10 : ℝ) * logt := by
    calc logN ≤ Real.log (|t| ^ (7 / 10 : ℝ)) := Real.log_le_log hN_pos_r hN_hi
      _ = (7 / 10 : ℝ) * logt := Real.log_rpow ht_pos (7 / 10 : ℝ)
  have hlogN_ge_max : (10 ^ 5 : ℝ) * max 1 (Real.log (p : ℝ)) ≤ logN := by
    have hrpow : logq ^ (2 / 3 : ℝ) ≤ logt ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hlogq_pos.le (by linarith) (by norm_num)
    exact hC1_ge_max.trans ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans hlogN_lo)
  have hlogN_ge_p : (10 ^ 5 : ℝ) * Real.log (p : ℝ) ≤ logN :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hlogN_ge_max
  have hlogN_ge_1e5 : (10 ^ 5 : ℝ) ≤ logN := by
    have := (mul_le_mul_of_nonneg_left (le_max_left 1 (Real.log (p : ℝ)))
      (by positivity : (0 : ℝ) ≤ 10 ^ 5)).trans hlogN_ge_max
    linarith
  have hlogN_pos : 0 < logN := by linarith
  let L : ℝ := logt / logN
  have hL_ge : (10 / 7 : ℝ) ≤ L := by dsimp only [L]; rw [le_div_iff₀ hlogN_pos]; linarith
  have hL_logN : L * logN = logt := div_mul_cancel₀ logt hlogN_pos.ne'
  let κ : ℕ := Nat.floor ((7 / 10 : ℝ) * logN / Real.log (p : ℝ))
  have hκ_ge2 : 2 ≤ κ := by
    have h1 : (70000 : ℝ) ≤ (7 / 10 : ℝ) * logN / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlogp_pos]; linarith
    have : 70000 ≤ κ := Nat.le_floor h1; omega
  have hκ_logp_le : (κ : ℝ) * Real.log (p : ℝ) ≤ (7 / 10 : ℝ) * logN :=
    (le_div_iff₀ hlogp_pos).mp (Nat.floor_le (by positivity))
  have hκ_logp_ge : (699 / 1000 : ℝ) * logN ≤ (κ : ℝ) * Real.log (p : ℝ) := by
    have h1 : (7 / 10 : ℝ) * logN / Real.log (p : ℝ) - 1 < (κ : ℝ) := by
      have := Nat.lt_floor_add_one ((7 / 10 : ℝ) * logN / Real.log (p : ℝ)); linarith
    have h2 := mul_lt_mul_of_pos_right h1 hlogp_pos
    have h3 : ((7 / 10 : ℝ) * logN / Real.log (p : ℝ) - 1) * Real.log (p : ℝ) =
        (7 / 10 : ℝ) * logN - Real.log (p : ℝ) := by field_simp [hlogp_pos.ne']
    rw [h3] at h2; linarith
  have hD_pos : 1 ≤ p ^ κ := Nat.one_le_pow κ p hp.pos
  have hD_lo : (699 / 1000 : ℝ) * logN ≤ Real.log ((p ^ κ : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; exact hκ_logp_ge
  have hD_hi : Real.log ((p ^ κ : ℕ) : ℝ) ≤ (7 / 10 : ℝ) * logN := by
    rw [Nat.cast_pow, Real.log_pow]; exact hκ_logp_le
  let K : ℕ := Nat.ceil (20 * L)
  have hK_ge_L : 20 * L ≤ (K : ℝ) := Nat.le_ceil (20 * L)
  have hK_ge1 : 1 ≤ K := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  let X : ℕ := Nat.floor (Real.exp ((18 / 100 : ℝ) * logN))
  let Y : ℕ := Nat.floor (Real.exp ((5 / 100 : ℝ) * logN))
  obtain ⟨hX1, _, _⟩ := log_floor_exp_bounds_B (u := (18 / 100 : ℝ) * logN) (by linarith)
  obtain ⟨hY1, _, _⟩ := log_floor_exp_bounds_B (u := (5 / 100 : ℝ) * logN) (by linarith)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  let E_save : ℝ := (10 ^ (-17 : ℤ) : ℝ) * logN ^ 3 / logt ^ 2
  obtain ⟨hbd_err, htay_err⟩ := taylor_regime_bd_tay_errors_B (K := K) (X := X) (Y := Y)
    hN_pos ht_pos hD_pos hlogN_pos hlogN_hi hD_hi hK_ge_L
    (Nat.floor_le (Real.exp_pos _).le) (Nat.floor_le (Real.exp_pos _).le)
  have hcard_filt : (((Finset.Icc (N + 1) M).filter (fun n ↦ ¬ (p ∣ n))).card : ℝ) ≤ (N : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Icc (N + 1) M) (fun n ↦ ¬ (p ∣ n))
    have h2 : (Finset.Icc (N + 1) M).card ≤ N := by rw [Nat.card_Icc]; omega
    exact Nat.cast_le.mpr (h1.trans h2)
  have hE_eq : -E_save = -(10 ^ (-17 : ℤ) : ℝ) * logN ^ 3 / logt ^ 2 := by
    dsimp only [E_save]; ring
  by_cases hκγ : κ < γ
  · have hγK : γ + (postnikovLcm K).factorization p ≤ κ * (K + 1) := by
      have hfac : (postnikovLcm K).factorization p ≤ K - 1 :=
        factorization_postnikovLcm_le hp hK_ge1
      have hκK : 200 * (γ : ℝ) ≤ (κ : ℝ) * (K : ℝ) := by
        have h1 : ((699 / 1000 : ℝ) * logN) * (20 * L) ≤ ((κ : ℝ) * Real.log (p : ℝ)) * (K : ℝ) :=
          mul_le_mul hκ_logp_ge hK_ge_L (by positivity) (by positivity)
        have h2 : ((699 / 1000 : ℝ) * logN) * (20 * L) = (699 / 50 : ℝ) * logt := by
          calc ((699 / 1000 : ℝ) * logN) * (20 * L)
              = (699 / 50 : ℝ) * (L * logN) := by ring
            _ = (699 / 50 : ℝ) * logt := by rw [hL_logN]
        rw [h2] at h1
        have h3 : 200 * ((γ : ℝ) * Real.log (p : ℝ)) ≤ (699 / 50 : ℝ) * logt := by
          rw [← hlogq_eq]; linarith only [hlogt_gt, hlogq_pos]
        exact le_of_mul_le_mul_right (by linarith only [h1, h3]) hlogp_pos
      have hκK_nat : 200 * γ ≤ κ * K := by exact_mod_cast hκK
      have h2K : 2 * K ≤ κ * K := Nat.mul_le_mul_right K hκ_ge2
      have hmul : κ * K ≤ κ * (K + 1) := Nat.mul_le_mul_left κ (Nat.le_succ K)
      omega
    obtain ⟨A, _hAlt, _hprimA, hbilin⟩ := norm_sum_mul_cpow_neg_I_le_bilinear_postnikov
      hp hκ_ge2 hκγ hK_ge1 hγK hX1 hY1 hN_pos hM2N χ t
    let θ : ℕ → Fin K → ℝ := fun n j ↦
      postnikovPhaseCoeff p κ γ A (n : ℤ) (j : ℕ) -
        (-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
          (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1)
    have hweyl_n : ∀ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ ¬ (p ∣ n)),
        ‖bilinearWeylSum K X Y (θ n)‖ ≤ ((X : ℝ) * (Y : ℝ)) * Real.exp (-E_save) := by
      intro n hn
      have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      rw [hE_eq]
      refine norm_bilinearWeylSum_le_of_taylor_window_B hN_pos hM2N (by omega) hn_icc.2
        ht_pos hD_pos hlogN_lo hlogN_ge_1e5 hlogN_hi hD_lo hD_hi rfl rfl rfl
        fun j hj_lo _hj_hi ↦ ?_
      have hdeg0 : γ - κ ≤ κ * (j : ℕ) - ((j : ℕ) + 1).factorization p := by
        have hj_ge : 4 * L ≤ ((j : ℕ) : ℝ) := by
          change 5 * L ≤ ((j : ℕ) : ℝ) + 1 at hj_lo; linarith only [hj_lo, hL_ge]
        have hκj : 40 * (γ : ℝ) ≤ (κ : ℝ) * ((j : ℕ) : ℝ) := by
          have h1 : ((699 / 1000 : ℝ) * logN) * (4 * L) ≤
              ((κ : ℝ) * Real.log (p : ℝ)) * ((j : ℕ) : ℝ) :=
            mul_le_mul hκ_logp_ge hj_ge (by positivity) (by positivity)
          have h2 : ((699 / 1000 : ℝ) * logN) * (4 * L) = (699 / 250 : ℝ) * logt := by
            calc ((699 / 1000 : ℝ) * logN) * (4 * L)
                = (699 / 250 : ℝ) * (L * logN) := by ring
              _ = (699 / 250 : ℝ) * logt := by rw [hL_logN]
          rw [h2] at h1
          have h3 : 40 * ((γ : ℝ) * Real.log (p : ℝ)) ≤ (699 / 250 : ℝ) * logt := by
            rw [← hlogq_eq]; linarith only [hlogt_gt, hlogq_pos]
          exact le_of_mul_le_mul_right (by linarith only [h1, h3]) hlogp_pos
        have hκj_nat : 40 * γ ≤ κ * (j : ℕ) := by exact_mod_cast hκj
        have hfac := factorization_add_one_le (p := p) (n := (j : ℕ) + 1) hp (Nat.succ_pos _)
        have h2j : 2 * (j : ℕ) ≤ κ * (j : ℕ) := Nat.mul_le_mul_right (j : ℕ) hκ_ge2
        omega
      dsimp only [θ]; rw [postnikovPhaseCoeff_eq_zero hdeg0, zero_sub]
    have htot := combine_bilinear_errors_B hX_pos hY_pos hcard_filt hbilin hbd_err htay_err hweyl_n
    rwa [hE_eq] at htot
  · have hγ_le_κ : γ ≤ κ := le_of_not_gt hκγ
    have hbilin := norm_sum_mul_cpow_neg_I_le_bilinear_periodic (K := K)
      hp (by omega) hγ_le_κ hX1 hY1 hN_pos hM2N χ t
    let θ : ℕ → Fin K → ℝ := fun n j ↦
      -((-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
        (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1))
    have hweyl_n : ∀ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ ¬ (p ∣ n)),
        ‖bilinearWeylSum K X Y (θ n)‖ ≤ ((X : ℝ) * (Y : ℝ)) * Real.exp (-E_save) := by
      intro n hn
      have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      rw [hE_eq]
      exact norm_bilinearWeylSum_le_of_taylor_window_B hN_pos hM2N (by omega) hn_icc.2 ht_pos hD_pos
        hlogN_lo hlogN_ge_1e5 hlogN_hi hD_lo hD_hi rfl rfl rfl fun _ _ _ ↦ rfl
    have htot := combine_bilinear_errors_B hX_pos hY_pos hcard_filt hbilin hbd_err htay_err hweyl_n
    rwa [hE_eq] at htot

/-- **Small-conductor, large-`|t|` Vinogradov–Korobov twisted character sum bound** for any
modulus `q ≥ 1` and any Dirichlet character `χ : DirichletCharacter ℂ q`:
there exist universal positive constants `T₀, C₁, C₂, c₀` such that whenever
`T₀ ≤ |t|`, `exp (C₁ * (log |t|)^(2/3)) ≤ N ≤ |t| ^ (7 / 10)`, `(q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)`,
and `N < M ≤ 2 * N`,
`‖∑ n ∈ Icc (N + 1) M, χ n * n^(-I * t)‖ ≤ C₂ * N * exp (-c₀ * (log N)^3 / (log |t|)^2)`. -/
theorem exists_norm_sum_mul_cpow_neg_I_le_large_t :
    ∃ T₀ C₁ C₂ c₀ : ℝ, 0 < T₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₀ ∧
      ∀ (q : ℕ), 1 ≤ q →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ) (N M : ℕ),
          T₀ ≤ |t| →
          Real.exp (C₁ * (Real.log |t|) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
          (N : ℝ) ≤ |t| ^ (7 / 10 : ℝ) →
          (q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) →
          N < M → M ≤ 2 * N →
            ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
              C₂ * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by
  refine ⟨Real.exp (10 ^ 17 : ℝ), 10 ^ 5, 4, 10 ^ (-17 : ℤ),
    Real.exp_pos _, by positivity, by positivity, by positivity, ?_⟩
  intro q hq χ t N M ht hN_lo hN_hi hqN _hNM hM2N
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.exp_pos _) ht
  let logt : ℝ := Real.log |t|
  have hlogt_ge : (10 ^ 17 : ℝ) ≤ logt := by
    calc (10 ^ 17 : ℝ) = Real.log (Real.exp (10 ^ 17 : ℝ)) := (Real.log_exp _).symm
      _ ≤ logt := Real.log_le_log (Real.exp_pos _) ht
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_lo
  have hN_pos : 1 ≤ N := Nat.cast_pos.mp hN_pos_r
  let logN : ℝ := Real.log (N : ℝ)
  have hlogN_lo : (10 ^ 5 : ℝ) * logt ^ (2 / 3 : ℝ) ≤ logN := by
    calc (10 ^ 5 : ℝ) * logt ^ (2 / 3 : ℝ)
        = Real.log (Real.exp ((10 ^ 5 : ℝ) * logt ^ (2 / 3 : ℝ))) := (Real.log_exp _).symm
      _ ≤ logN := Real.log_le_log (Real.exp_pos _) hN_lo
  have hlogN_hi : logN ≤ (7 / 10 : ℝ) * logt := by
    calc logN ≤ Real.log (|t| ^ (7 / 10 : ℝ)) := Real.log_le_log hN_pos_r hN_hi
      _ = (7 / 10 : ℝ) * logt := Real.log_rpow ht_pos (7 / 10 : ℝ)
  have hlogN_1e5 : (10 ^ 5 : ℝ) ≤ logN := by
    have h1 : (1 : ℝ) ≤ logt ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hlogN_pos : 0 < logN := by linarith
  have hlogq_le : Real.log (q : ℝ) ≤ (1 / 2 : ℝ) * logN := by
    calc Real.log (q : ℝ) ≤ Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := Real.log_le_log hq_pos hqN
      _ = (1 / 2 : ℝ) * logN := Real.log_rpow hN_pos_r (1 / 2 : ℝ)
  let L : ℝ := logt / logN
  let d : ℕ := Nat.floor (Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ))
  have hratio_ge : Real.exp ((1 / 5 : ℝ) * logN) ≤ Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ) := by
    have hq_eq : (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hq_pos).symm
    rw [hq_eq, ← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith)
  have hratio_ge4 : (4 : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ Real.exp ((2 : ℕ) : ℝ) := two_pow_le_exp_nat_B 2
      _ ≤ Real.exp ((1 / 5 : ℝ) * logN) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ ≤ Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ) := hratio_ge
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h0, Nat.cast_zero] at hlt; linarith)
  let D : ℕ := q * d
  have hD_pos : 1 ≤ D := Nat.mul_pos hq hd1
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hD_le_exp : (D : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * logN) := by
    dsimp only [D]; push_cast
    have hd_le : (d : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ) := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hd_le hq_pos.le).trans_eq (mul_div_cancel₀ _ hq_pos.ne')
  have hD_ge_half : Real.exp ((7 / 10 : ℝ) * logN) / 2 ≤ (D : ℝ) := by
    dsimp only [D]; push_cast
    have hd_ge : (Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ)) / 2 ≤ (d : ℝ) := by
      have : Real.exp ((7 / 10 : ℝ) * logN) / (q : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    exact (mul_le_mul_of_nonneg_left hd_ge hq_pos.le).trans' (le_of_eq (by field_simp [hq_pos.ne']))
  have hD_hi : Real.log (D : ℝ) ≤ (7 / 10 : ℝ) * logN := by
    calc Real.log (D : ℝ) ≤ Real.log (Real.exp ((7 / 10 : ℝ) * logN)) :=
          Real.log_le_log hD_pos_r hD_le_exp
      _ = (7 / 10 : ℝ) * logN := Real.log_exp _
  have hD_lo : (699 / 1000 : ℝ) * logN ≤ Real.log (D : ℝ) := by
    calc (699 / 1000 : ℝ) * logN ≤ (7 / 10 : ℝ) * logN - Real.log 2 := by
          linarith [log_two_le_one_B]
      _ = Real.log (Real.exp ((7 / 10 : ℝ) * logN) / 2) := by
          rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (by positivity) hD_ge_half
  let K : ℕ := Nat.ceil (20 * L)
  have hK_ge_L : 20 * L ≤ (K : ℝ) := Nat.le_ceil (20 * L)
  let X : ℕ := Nat.floor (Real.exp ((18 / 100 : ℝ) * logN))
  let Y : ℕ := Nat.floor (Real.exp ((5 / 100 : ℝ) * logN))
  obtain ⟨hX1, _, _⟩ := log_floor_exp_bounds_B (u := (18 / 100 : ℝ) * logN) (by linarith)
  obtain ⟨hY1, _, _⟩ := log_floor_exp_bounds_B (u := (5 / 100 : ℝ) * logN) (by linarith)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hbilin := norm_sum_mul_cpow_neg_I_le_bilinear_mul_period (K := K)
    hq (dvd_mul_right q d) hX1 hY1 hN_pos hM2N χ t
  let θ : ℕ → Fin K → ℝ := fun n j ↦
    -((-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
      ((D : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1))
  let E_save : ℝ := (10 ^ (-17 : ℤ) : ℝ) * logN ^ 3 / logt ^ 2
  obtain ⟨hbd_err, htay_err⟩ := taylor_regime_bd_tay_errors_B (K := K) (X := X) (Y := Y)
    hN_pos ht_pos hD_pos hlogN_pos hlogN_hi hD_hi hK_ge_L
    (Nat.floor_le (Real.exp_pos _).le) (Nat.floor_le (Real.exp_pos _).le)
  have hE_eq : -E_save = -(10 ^ (-17 : ℤ) : ℝ) * logN ^ 3 / logt ^ 2 := by
    dsimp only [E_save]; ring
  have hweyl_n : ∀ n ∈ Finset.Icc (N + 1) M,
      ‖bilinearWeylSum K X Y (θ n)‖ ≤ ((X : ℝ) * (Y : ℝ)) * Real.exp (-E_save) := by
    intro n hn
    have hn_icc := Finset.mem_Icc.mp hn
    rw [hE_eq]
    exact norm_bilinearWeylSum_le_of_taylor_window_B hN_pos hM2N (by omega) hn_icc.2 ht_pos hD_pos
      hlogN_lo hlogN_1e5 hlogN_hi hD_lo hD_hi rfl rfl rfl fun _ _ _ ↦ rfl
  have hcard_Icc : ((Finset.Icc (N + 1) M).card : ℝ) ≤ (N : ℝ) := by
    have : (Finset.Icc (N + 1) M).card ≤ N := by rw [Nat.card_Icc]; omega
    exact Nat.cast_le.mpr this
  have htot := combine_bilinear_errors_B hX_pos hY_pos hcard_Icc hbilin hbd_err htay_err hweyl_n
  rwa [hE_eq] at htot

/-! ### Section 3: Unified Postnikov–Korobov Bounds Across All Regimes -/

/-- **Unified Postnikov–Korobov twisted character sum bound** for primitive Dirichlet characters
modulo prime powers `q = p ^ γ`: for any prime `p`, there exist `γ₀ ≥ 2` and positive constants
`C₁, C₂, c₀` such that for all `γ ≥ γ₀`, primitive `χ : DirichletCharacter ℂ (p ^ γ)`, any `t : ℝ`,
and `N < M ≤ 2 * N` with `exp (C₁ * (log H)^(2/3)) ≤ N ≤ H^(3/5)` where
`H = max (p ^ γ) (|t| + 3)`,
`‖∑ n ∈ Icc (N + 1) M, χ n * n^(-I * t)‖ ≤ C₂ * N * exp (-c₀ * (log N)^3 / (log H)^2)`. -/
theorem exists_norm_sum_mul_cpow_neg_I_le_postnikov {p : ℕ} (hp : p.Prime) :
    ∃ γ₀ : ℕ, 2 ≤ γ₀ ∧ ∃ C₁ C₂ c₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₀ ∧
      ∀ (γ : ℕ), γ₀ ≤ γ →
        ∀ (χ : DirichletCharacter ℂ (p ^ γ)), χ.IsPrimitive →
          ∀ (t : ℝ) (N M : ℕ),
            let H : ℝ := max ((p ^ γ : ℕ) : ℝ) (|t| + 3)
            Real.exp (C₁ * (Real.log H) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
            (N : ℝ) ≤ H ^ (3 / 5 : ℝ) →
            N < M → M ≤ 2 * N →
              ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
                C₂ * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by
  obtain ⟨γA, hγA2, CA1, CA2, cA, hCA1, hCA2, hcA, hA⟩ :=
    PaperLib.DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_postnikov_primePow hp
      (by norm_num : (0 : ℝ) ≤ 15) (by norm_num : (0 : ℝ) < 11)
  obtain ⟨γB, hγB2, CB1, CB2, cB, hCB1, hCB2, hcB, hB⟩ :=
    exists_norm_sum_mul_cpow_neg_I_le_postnikov_regimeB hp
  refine ⟨max (max γA γB) 10, by omega, max CA1 CB1, max CA2 CB2, min cA cB,
    by positivity, by positivity, lt_min hcA hcB, ?_⟩
  intro γ hγ χ hprim t N M H hN_lo hN_hi hNM hM2N
  have hγA : γA ≤ γ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hγ
  have hγB : γB ≤ γ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hγ
  have hγ10 : 10 ≤ γ := le_trans (le_max_right _ _) hγ
  have hq_ge : (1024 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := by
    have h1 : 2 ^ 10 ≤ p ^ γ :=
      (Nat.pow_le_pow_left hp.two_le 10).trans (Nat.pow_le_pow_right hp.pos hγ10)
    have : (1024 : ℕ) ≤ p ^ γ := by simpa using h1
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < ((p ^ γ : ℕ) : ℝ) := by linarith
  have hH_ge_q : ((p ^ γ : ℕ) : ℝ) ≤ H := le_max_left _ _
  have hH_pos : 0 < H := lt_of_lt_of_le hq_pos hH_ge_q
  have hlogq_pos : 0 < Real.log ((p ^ γ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hlogq_le_H : Real.log ((p ^ γ : ℕ) : ℝ) ≤ Real.log H := Real.log_le_log hq_pos hH_ge_q
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) :=
    (Real.one_le_exp (by positivity : 0 ≤ max CA1 CB1 * (Real.log H) ^ (2 / 3 : ℝ))).trans hN_lo
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hq15_ge : (1024 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) := by
    calc (1024 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hq_ge
      _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  by_cases ht_le : |t| ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ)
  · have hH_le : H ≤ ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) := by
      have hq16 : ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) * ((p ^ γ : ℕ) : ℝ) =
          ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) := by rw [← Real.rpow_add_one hq_pos.ne']; norm_num
      refine max_le ?_ ?_
      · calc ((p ^ γ : ℕ) : ℝ) = ((p ^ γ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      · have h1 : |t| + 3 ≤ 2 * ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) := by linarith
        have h2 : 2 * ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) ≤
            ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) * ((p ^ γ : ℕ) : ℝ) := by
          rw [mul_comm _ ((p ^ γ : ℕ) : ℝ)]
          exact mul_le_mul_of_nonneg_right (by linarith only [hq_ge]) (by positivity)
        exact h1.trans (h2.trans hq16.le)
    have hN_hi_A : (N : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) := by
      calc (N : ℝ) ≤ H ^ (3 / 5 : ℝ) := hN_hi
        _ ≤ (((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ)) ^ (3 / 5 : ℝ) :=
            Real.rpow_le_rpow hH_pos.le hH_le (by norm_num)
        _ = ((p ^ γ : ℕ) : ℝ) ^ (48 / 5 : ℝ) := by rw [← Real.rpow_mul hq_pos.le]; norm_num
        _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hN_lo_A : Real.exp (CA1 * (Real.log ((p ^ γ : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hN_lo
      exact mul_le_mul (le_max_left CA1 CB1)
        (Real.rpow_le_rpow hlogq_pos.le hlogq_le_H (by norm_num)) (by positivity) (by positivity)
    refine (hA γ hγA χ hprim t N M ht_le hN_lo_A hN_hi_A hNM hM2N).trans ?_
    have hexp_le : -cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 ≤
        -(min cA cB) * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 := by
      have h1 : min cA cB * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 ≤
          cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 := by
        have hnum : min cA cB * (Real.log (N : ℝ)) ^ 3 ≤ cA * (Real.log (N : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right (min_le_left cA cB) (pow_nonneg hlogN_nn 3)
        have hden : (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 ≤ (Real.log H) ^ 2 :=
          pow_le_pow_left₀ hlogq_pos.le hlogq_le_H 2
        exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogq_pos 2) hden)
      have hL : -cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 =
          -(cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2) := by ring
      have hR : -(min cA cB) * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 =
          -(min cA cB * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by ring
      rw [hL, hR]; linarith
    have hC2 : CA2 ≤ max CA2 CB2 := le_max_left CA2 CB2
    gcongr
  · have ht_gt : ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) < |t| := lt_of_not_ge ht_le
    have ht_ge : (1024 : ℝ) ≤ |t| := by linarith
    have ht_pos : 0 < |t| := by linarith
    have hH_eq : H = |t| + 3 := max_eq_right (by
      have : ((p ^ γ : ℕ) : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) := by
        calc ((p ^ γ : ℕ) : ℝ) = ((p ^ γ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith)
    have hlogt_pos : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hlogt_le_H : Real.log |t| ≤ Real.log H :=
      Real.log_le_log ht_pos (by rw [hH_eq]; linarith)
    have hN_lo_B : Real.exp (CB1 * (Real.log |t|) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hN_lo
      exact mul_le_mul (le_max_right CA1 CB1)
        (Real.rpow_le_rpow hlogt_pos.le hlogt_le_H (by norm_num)) (by positivity) (by positivity)
    have hN_hi_B : (N : ℝ) ≤ |t| ^ (7 / 10 : ℝ) := by
      have hH_le_2t : H ≤ 2 * |t| := by rw [hH_eq]; linarith
      have h2t_pow : (2 * |t|) ^ (3 / 5 : ℝ) ≤ |t| ^ (7 / 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le]
        have h2_le : (2 : ℝ) ^ (3 / 5 : ℝ) ≤ |t| ^ (1 / 15 : ℝ) := by
          have h1 : (2 : ℝ) ^ (9 : ℝ) ≤ |t| := by norm_num; linarith
          calc (2 : ℝ) ^ (3 / 5 : ℝ) = ((2 : ℝ) ^ (9 : ℝ)) ^ (1 / 15 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ |t| ^ (1 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        calc (2 : ℝ) ^ (3 / 5 : ℝ) * |t| ^ (3 / 5 : ℝ)
            ≤ |t| ^ (1 / 15 : ℝ) * |t| ^ (3 / 5 : ℝ) := by gcongr
          _ = |t| ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
          _ ≤ |t| ^ (7 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact hN_hi.trans ((Real.rpow_le_rpow hH_pos.le hH_le_2t (by norm_num)).trans h2t_pow)
    refine (hB γ hγB χ t N M ht_gt hN_lo_B hN_hi_B hNM hM2N).trans ?_
    have hexp_le : -cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 ≤
        -(min cA cB) * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 := by
      have h1 : min cA cB * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 ≤
          cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 := by
        have hnum : min cA cB * (Real.log (N : ℝ)) ^ 3 ≤ cB * (Real.log (N : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right (min_le_right cA cB) (pow_nonneg hlogN_nn 3)
        have hden : (Real.log |t|) ^ 2 ≤ (Real.log H) ^ 2 :=
          pow_le_pow_left₀ hlogt_pos.le hlogt_le_H 2
        exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogt_pos 2) hden)
      have hL : -cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 =
          -(cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by ring
      have hR : -(min cA cB) * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 =
          -(min cA cB * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by ring
      rw [hL, hR]; linarith
    have hC2 : CB2 ≤ max CA2 CB2 := le_max_right CA2 CB2
    gcongr

/-- Large-`N` subcases (`q ^ 11 < N ≤ 4 * H ^ 3` with `|t| ≤ q ^ 15`) via Abel summation and
residue-class Weyl differencing. -/
private lemma primePow_case_large_q_large_N {p γ N M : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ γ)) (hprim : χ.IsPrimitive)
    {t H C₀ c₀ : ℝ}
    (hH_ge_4 : 4 ≤ H) (hlogH_ge : (2 * 10 ^ 6 : ℝ) ≤ Real.log H)
    (hN_pos : 1 ≤ N) (hN_hi : (N : ℝ) ≤ 4 * H ^ 3)
    (hNM : N < M) (hM2N : M ≤ 2 * N)
    (hq_ge_1024 : (1024 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ))
    (hH_le_q16 : H ≤ ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ))
    (ht_le : |t| ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ))
    (hN_gt_q11 : ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) < (N : ℝ))
    (hC0_ge_100 : (100 : ℝ) ≤ C₀) (hc0_le_pow : 64 * c₀ ≤ 1 / 200) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by
  have hq_pos_n : 1 ≤ p ^ γ := Nat.one_le_pow γ p hp.pos
  have : NeZero (p ^ γ) := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < ((p ^ γ : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos_n
  have hq_ge1 : (1 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := Nat.one_le_cast.mpr hq_pos_n
  have hH_pos : 0 < H := by linarith only [hH_ge_4]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  have hq_gt_e : Real.exp (10 ^ 5 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := by
    have h1 : Real.log H ≤ 16 * Real.log ((p ^ γ : ℕ) : ℝ) := by
      calc Real.log H ≤ Real.log (((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ)) :=
            Real.log_le_log hH_pos hH_le_q16
        _ = 16 * Real.log ((p ^ γ : ℕ) : ℝ) := Real.log_rpow hq_pos 16
    have h2 : (10 ^ 5 : ℝ) ≤ Real.log ((p ^ γ : ℕ) : ℝ) := by linarith only [hlogH_ge, h1]
    rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr h2
  by_cases ht_small : |t| ≤ ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ)
  · have hχ_ne : χ ≠ 1 := by
      intro h1
      have hcond : χ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
      have hprim_eq : χ.conductor = p ^ γ := hprim
      have hq2 : 2 ≤ p ^ γ := by
        have : (2 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := by linarith only [hq_ge_1024]
        exact_mod_cast this
      omega
    have habel := norm_sum_mul_cpow_neg_I_le_abel χ hχ_ne hN_pos hNM hM2N t
    have hq10 : 2 * ((p ^ γ : ℕ) : ℝ) * (1 + |t|) ≤ 4 * ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) := by
      have hq9_ge1 : (1 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) :=
        Real.one_le_rpow hq_ge1 (by norm_num)
      have hmul : ((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) =
          ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one hq_pos.ne']; norm_num
      have h1t : 1 + |t| ≤ 2 * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) := by linarith only [hq9_ge1, ht_small]
      calc 2 * ((p ^ γ : ℕ) : ℝ) * (1 + |t|)
          ≤ 2 * ((p ^ γ : ℕ) : ℝ) * (2 * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1t (by positivity)
        _ = 4 * (((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ)) := by ring
        _ = 4 * ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) := by rw [hmul]
    have hq10_N : ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) ≤
        (N : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
      have h1 : ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) =
          ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hq_pos]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right hN_gt_q11.le (Real.rpow_pos_of_pos hq_pos _).le
    have hq_to_H : ((p ^ γ : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ H ^ (-(1 / 16 : ℝ)) := by
      have hH16 : H ^ (1 / 16 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := by
        calc H ^ (1 / 16 : ℝ) ≤ (((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) :=
              Real.rpow_le_rpow hH_pos.le hH_le_q16 (by norm_num)
          _ = ((p ^ γ : ℕ) : ℝ) := by rw [← Real.rpow_mul hq_pos.le]; norm_num
      rw [Real.rpow_neg hq_pos.le, Real.rpow_one, Real.rpow_neg hH_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hH_pos _) hH16
    have hsave := rpow_neg_le_exp_saving (c₀ := c₀) hH_ge_4 hN_ge1 hN_hi
      (by norm_num : (0 : ℝ) < 1 / 16) (by linarith only [hc0_le_pow])
    refine habel.trans (hq10.trans ?_)
    calc 4 * ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ)
        ≤ 4 * ((N : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (-(1 : ℝ))) := by gcongr
      _ ≤ 4 * ((N : ℝ) * H ^ (-(1 / 16 : ℝ))) := by gcongr
      _ ≤ 4 * ((N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2)) := by gcongr
      _ = 4 * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by ring
      _ ≤ C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by
          have h4C : (4 : ℝ) ≤ C₀ := by linarith only [hC0_ge_100]
          gcongr
  · push Not at ht_small
    have ht_ge_e : Real.exp 2000 ≤ |t| := by
      have h1 : Real.exp 2000 ≤ ((p ^ γ : ℕ) : ℝ) :=
        (Real.exp_le_exp.mpr (by norm_num)).trans hq_gt_e
      have h2 : ((p ^ γ : ℕ) : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) := by
        calc ((p ^ γ : ℕ) : ℝ) = ((p ^ γ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
      exact h1.trans (h2.trans ht_small.le)
    have hNlo : 2 * ((p ^ γ : ℕ) : ℝ) * |t| ^ (3 / 5 : ℝ) ≤ (N : ℝ) := by
      have ht35 : |t| ^ (3 / 5 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) := by
        calc |t| ^ (3 / 5 : ℝ) ≤ (((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ)) ^ (3 / 5 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg t) ht_le (by norm_num)
          _ = ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) := by rw [← Real.rpow_mul hq_pos.le]; norm_num
      have h1 : 2 * ((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) ≤
          ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) := by
        have hq10 : ((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) =
            ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) := by
          rw [mul_comm, ← Real.rpow_add_one hq_pos.ne']; norm_num
        have hq11 : ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) * ((p ^ γ : ℕ) : ℝ) =
            ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) := by
          rw [← Real.rpow_add_one hq_pos.ne']; norm_num
        calc 2 * ((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ)
            = 2 * (((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ)) := by ring
          _ = 2 * ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) := by rw [hq10]
          _ ≤ ((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hq_ge_1024]) (by positivity)
          _ = ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) * ((p ^ γ : ℕ) : ℝ) := mul_comm _ _
          _ = ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) := hq11
      calc 2 * ((p ^ γ : ℕ) : ℝ) * |t| ^ (3 / 5 : ℝ)
          ≤ 2 * ((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ) := by gcongr
        _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) := h1
        _ ≤ (N : ℝ) := hN_gt_q11.le
    have hq_small : ((p ^ γ : ℕ) : ℝ) ≤ (N : ℝ) * H ^ (-(1 / 200 : ℝ)) := by
      have hH_le_q : H ^ (1 / 200 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) := by
        calc H ^ (1 / 200 : ℝ) ≤ (((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ)) ^ (1 / 200 : ℝ) :=
              Real.rpow_le_rpow hH_pos.le hH_le_q16 (by norm_num)
          _ = ((p ^ γ : ℕ) : ℝ) ^ (16 / 200 : ℝ) := by
              rw [← Real.rpow_mul hq_pos.le]; norm_num
          _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
      rw [Real.rpow_neg hH_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hH_pos _)]
      calc ((p ^ γ : ℕ) : ℝ) * H ^ (1 / 200 : ℝ)
          ≤ ((p ^ γ : ℕ) : ℝ) * ((p ^ γ : ℕ) : ℝ) ^ (10 : ℝ) := by gcongr
        _ = ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ) := by
            rw [mul_comm, ← Real.rpow_add_one hq_pos.ne']; norm_num
        _ ≤ (N : ℝ) := hN_gt_q11.le
    have ht_H : H ≤ 2 * |t| ^ (2 : ℝ) := by
      have hq16_le : ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) ≤ |t| ^ (2 : ℝ) := by
        calc ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (18 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
          _ = (((p ^ γ : ℕ) : ℝ) ^ (9 : ℝ)) ^ (2 : ℝ) := by
              rw [← Real.rpow_mul hq_pos.le]; norm_num
          _ ≤ |t| ^ (2 : ℝ) := Real.rpow_le_rpow (by positivity) ht_small.le (by norm_num)
      have ht2_nn : 0 ≤ |t| ^ (2 : ℝ) := Real.rpow_nonneg (abs_nonneg t) _
      linarith only [hH_le_q16, hq16_le, ht2_nn]
    refine (norm_sum_le_of_residue_weyl_saving χ hH_ge_4 hN_ge1 hN_hi ht_ge_e hNlo hq_small
      ht_H hc0_le_pow hNM hM2N).trans ?_
    gcongr

/-- Large-`|t|` subcase (`(p ^ γ) ^ 15 < |t|`, `|t| ^ (7 / 10) < N ≤ 4 * H ^ 3`) via residue-class
Weyl differencing. -/
private lemma primePow_case_large_t_large_N {p γ N M : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ γ))
    {t H C₀ c₀ : ℝ}
    (hH_ge_4 : 4 ≤ H) (hH_eq : H = |t| + 3)
    (ht_ge_e5 : Real.exp (10 ^ 5 : ℝ) ≤ |t|)
    (hN_ge1 : (1 : ℝ) ≤ (N : ℝ)) (hN_hi : (N : ℝ) ≤ 4 * H ^ 3)
    (hNM : N < M) (hM2N : M ≤ 2 * N)
    (ht_gt : ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) < |t|)
    (hN_gt_t : |t| ^ (7 / 10 : ℝ) < (N : ℝ))
    (hC0_ge_100 : (100 : ℝ) ≤ C₀) (hc0_le_pow : 64 * c₀ ≤ 1 / 200) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by
  have hq_pos_n : 1 ≤ p ^ γ := Nat.one_le_pow γ p hp.pos
  have : NeZero (p ^ γ) := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < ((p ^ γ : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos_n
  have hH_pos : 0 < H := by linarith only [hH_ge_4]
  have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.exp_pos _) ht_ge_e5
  have ht_ge1 : (1 : ℝ) ≤ |t| :=
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10 ^ 5)).trans ht_ge_e5
  have ht_ge_e : Real.exp 2000 ≤ |t| :=
    (Real.exp_le_exp.mpr (by norm_num)).trans ht_ge_e5
  have hq_le_t15 : ((p ^ γ : ℕ) : ℝ) ≤ |t| ^ (1 / 15 : ℝ) := by
    calc ((p ^ γ : ℕ) : ℝ) = (((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ)) ^ (1 / 15 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]; norm_num
      _ ≤ |t| ^ (1 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) ht_gt.le (by norm_num)
  have hNlo : 2 * ((p ^ γ : ℕ) : ℝ) * |t| ^ (3 / 5 : ℝ) ≤ (N : ℝ) := by
    have h2_le : (2 : ℝ) ≤ |t| ^ (1 / 30 : ℝ) := by
      have h1 : (2 : ℝ) ^ (30 : ℕ) ≤ |t| := by
        calc (2 : ℝ) ^ (30 : ℕ) ≤ Real.exp ((30 : ℕ) : ℝ) := two_pow_le_exp_nat_B 30
          _ ≤ Real.exp (10 ^ 5 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ |t| := ht_ge_e5
      calc (2 : ℝ) = ((2 : ℝ) ^ (30 : ℕ)) ^ (1 / 30 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ |t| ^ (1 / 30 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    calc 2 * ((p ^ γ : ℕ) : ℝ) * |t| ^ (3 / 5 : ℝ)
        ≤ |t| ^ (1 / 30 : ℝ) * |t| ^ (1 / 15 : ℝ) * |t| ^ (3 / 5 : ℝ) := by gcongr
      _ = |t| ^ (7 / 10 : ℝ) := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
      _ ≤ (N : ℝ) := hN_gt_t.le
  have hq_small : ((p ^ γ : ℕ) : ℝ) ≤ (N : ℝ) * H ^ (-(1 / 200 : ℝ)) := by
    have h3_t : (3 : ℝ) ≤ |t| := by
      have hex := Real.add_one_le_exp (10 ^ 5 : ℝ); linarith only [hex, ht_ge_e5]
    have hH_le_2t : H ≤ 2 * |t| := by linarith only [hH_eq, h3_t]
    have hH_pow : H ^ (1 / 200 : ℝ) ≤ |t| ^ (1 / 100 : ℝ) := by
      have h2t_le : 2 * |t| ≤ |t| ^ (2 : ℝ) := by
        have hsq : |t| * |t| = |t| ^ (2 : ℝ) := by
          rw [← Real.rpow_one |t|, ← Real.rpow_add ht_pos]; norm_num
        rw [← hsq]
        exact mul_le_mul_of_nonneg_right (by linarith only [h3_t]) ht_pos.le
      calc H ^ (1 / 200 : ℝ) ≤ (|t| ^ (2 : ℝ)) ^ (1 / 200 : ℝ) :=
            Real.rpow_le_rpow hH_pos.le (hH_le_2t.trans h2t_le) (by norm_num)
        _ = |t| ^ (1 / 100 : ℝ) := by rw [← Real.rpow_mul ht_pos.le]; norm_num
    rw [Real.rpow_neg hH_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hH_pos _)]
    calc ((p ^ γ : ℕ) : ℝ) * H ^ (1 / 200 : ℝ)
        ≤ |t| ^ (1 / 15 : ℝ) * |t| ^ (1 / 100 : ℝ) := by gcongr
      _ = |t| ^ (23 / 300 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
      _ ≤ |t| ^ (7 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
      _ ≤ (N : ℝ) := hN_gt_t.le
  have ht_H : H ≤ 2 * |t| ^ (2 : ℝ) := by
    have ht_le_sq : |t| ≤ |t| ^ (2 : ℝ) := by
      calc |t| = |t| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |t| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
    have h3_t : (3 : ℝ) ≤ |t| := by
      have hex := Real.add_one_le_exp (10 ^ 5 : ℝ); linarith only [hex, ht_ge_e5]
    linarith only [hH_eq, h3_t, ht_le_sq]
  refine (norm_sum_le_of_residue_weyl_saving χ hH_ge_4 hN_ge1 hN_hi ht_ge_e hNlo hq_small
    ht_H hc0_le_pow hNM hM2N).trans ?_
  gcongr

/-- **Complete unified Postnikov–Korobov prime-power twisted character sum bound**:
for every prime `p`, there exist positive constants `c₀, C₀ > 0` and `H₀ ≥ 4` such that for EVERY
`γ : ℕ` (including `γ = 0`, where `χ = 1` mod `1` corresponds to `riemannZeta`), every primitive
Dirichlet character `χ : DirichletCharacter ℂ (p ^ γ)`, every `t : ℝ` with
`H := max (p ^ γ) (|t| + 3) ≥ H₀`, and all `N, M : ℕ` with `exp ((log H)^(2/3)) ≤ N ≤ 4 * H^3`
and `N < M ≤ 2 * N`,
`‖∑ n ∈ Icc (N + 1) M, χ n * n^(-I * t)‖ ≤ C₀ * N * exp (-c₀ * (log N)^3 / (log H)^2)`. -/
theorem exists_norm_sum_primePow_cpow_neg_I_le (p : ℕ) (hp : p.Prime) :
    ∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ H₀ : ℝ, 4 ≤ H₀ ∧
      ∀ (γ : ℕ) (χ : DirichletCharacter ℂ (p ^ γ)),
        χ.IsPrimitive →
        ∀ (t : ℝ), let H : ℝ := max ((p ^ γ : ℕ) : ℝ) (|t| + 3)
        H₀ ≤ H →
        ∀ (N M : ℕ),
          Real.exp ((Real.log H) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
          (N : ℝ) ≤ 4 * H ^ 3 →
          N < M → M ≤ 2 * N →
          ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
            C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) := by
  obtain ⟨γA, _hγA2, CA1, CA2, cA, hCA1, _hCA2, hcA, hA⟩ :=
    PaperLib.DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_postnikov_primePow hp
      (by norm_num : (0 : ℝ) ≤ 15) (by norm_num : (0 : ℝ) < 11)
  obtain ⟨γB, _hγB2, CB1, CB2, cB, _hCB1, _hCB2, hcB, hB⟩ :=
    exists_norm_sum_mul_cpow_neg_I_le_postnikov_regimeB hp
  obtain ⟨T₀, CT1, CT2, cT, hT0, _hCT1, _hCT2, hcT, hT⟩ :=
    exists_norm_sum_mul_cpow_neg_I_le_large_t
  let γ₀ : ℕ := max (max γA γB) 10
  let C₁ : ℝ := max (max CA1 CB1) CT1
  let c₀ : ℝ := min (min (min cA cB) cT) (1 / 12800 : ℝ)
  let C₀ : ℝ := max (max (max CA2 CB2) (max CT2 100)) (Real.exp (c₀ * C₁ ^ 3))
  have hc0_pos : 0 < c₀ := lt_min (lt_min (lt_min hcA hcB) hcT) (by norm_num)
  have hC0_pos : 0 < C₀ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hq0_ge1 : (1 : ℝ) ≤ ((p ^ γ₀ : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_pow γ₀ p hp.pos)
  let H₀ : ℝ := max (max (max (2 * T₀ + 10) (Real.exp (2 * 10 ^ 6 : ℝ)))
      (2 * ((p ^ γ₀ : ℕ) : ℝ) ^ (15 : ℝ) + 10))
      (Real.exp ((2 * Real.log ((p ^ γ₀ : ℕ) : ℝ)) ^ (3 / 2 : ℝ) + 10))
  have hH0_ge4 : 4 ≤ H₀ := by
    have h1 : (4 : ℝ) ≤ 2 * T₀ + 10 := by linarith only [hT0]
    exact h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨c₀, hc0_pos, C₀, hC0_pos, H₀, hH0_ge4, ?_⟩
  intro γ χ hprim t H hH_ge N M hN_lo hN_hi hNM hM2N
  have hH_ge_4 : 4 ≤ H := hH0_ge4.trans hH_ge
  have hH_pos : 0 < H := by linarith only [hH_ge_4]
  have hH_ge_e6 : Real.exp (2 * 10 ^ 6 : ℝ) ≤ H :=
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hH_ge
  have hlogH_ge : (2 * 10 ^ 6 : ℝ) ≤ Real.log H := by
    calc (2 * 10 ^ 6 : ℝ) = Real.log (Real.exp (2 * 10 ^ 6 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos _) hH_ge_e6
  have hlogH_pos : 0 < Real.log H := by linarith only [hlogH_ge]
  have hH_ge_2T0 : 2 * T₀ + 10 ≤ H :=
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hH_ge
  have hH_ge_q0 : 2 * ((p ^ γ₀ : ℕ) : ℝ) ^ (15 : ℝ) + 10 ≤ H :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hH_ge
  have hH_ge_logq0 : Real.exp ((2 * Real.log ((p ^ γ₀ : ℕ) : ℝ)) ^ (3 / 2 : ℝ) + 10) ≤ H :=
    (le_max_right _ _).trans hH_ge
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) :=
    (Real.one_le_exp (by positivity : 0 ≤ (Real.log H) ^ (2 / 3 : ℝ))).trans hN_lo
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hN_pos : 1 ≤ N := Nat.cast_pos.mp hN_pos_r
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hq_pos_n : 1 ≤ p ^ γ := Nat.one_le_pow γ p hp.pos
  have : NeZero (p ^ γ) := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < ((p ^ γ : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos_n
  have hq_ge1 : (1 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := Nat.one_le_cast.mpr hq_pos_n
  by_cases hN_small : (N : ℝ) < Real.exp (C₁ * (Real.log H) ^ (2 / 3 : ℝ))
  · have hlogN_le : Real.log (N : ℝ) ≤ C₁ * (Real.log H) ^ (2 / 3 : ℝ) := by
      calc Real.log (N : ℝ) ≤ Real.log (Real.exp (C₁ * (Real.log H) ^ (2 / 3 : ℝ))) :=
            Real.log_le_log hN_pos_r hN_small.le
        _ = C₁ * (Real.log H) ^ (2 / 3 : ℝ) := Real.log_exp _
    have hcube : (Real.log (N : ℝ)) ^ 3 ≤ C₁ ^ 3 * (Real.log H) ^ 2 := by
      have h1 := pow_le_pow_left₀ hlogN_nn hlogN_le 3
      have h2 : ((Real.log H) ^ (2 / 3 : ℝ)) ^ 3 = (Real.log H) ^ 2 := by
        rw [← Real.rpow_natCast ((Real.log H) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hlogH_pos.le]
        norm_num
      rwa [mul_pow, h2] at h1
    have hdiv : (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 ≤ C₁ ^ 3 := by
      rw [div_le_iff₀ (pow_pos hlogH_pos 2)]; exact hcube
    have hC0_ge_exp : Real.exp (c₀ * C₁ ^ 3) ≤ C₀ := le_max_right _ _
    have hexp_ge1 : (1 : ℝ) ≤
        Real.exp (c₀ * C₁ ^ 3) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h1 : c₀ * ((Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) ≤ c₀ * C₁ ^ 3 :=
        mul_le_mul_of_nonneg_left hdiv hc0_pos.le
      have h2 : -c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 =
          -(c₀ * ((Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2)) := by ring
      rw [h2]; linarith only [h1]
    refine (norm_sum_cpow_neg_I_le_triv χ hM2N t).trans ?_
    calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (Real.exp (c₀ * C₁ ^ 3) *
            Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hN_pos_r.le
      _ = Real.exp (c₀ * C₁ ^ 3) * (N : ℝ) *
            Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by ring
      _ ≤ C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by gcongr
  push Not at hN_small
  have hC0_ge_100 : (100 : ℝ) ≤ C₀ :=
    le_trans (le_max_right CT2 100) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc0_le_A : c₀ ≤ cA :=
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _)
  have hc0_le_B : c₀ ≤ cB :=
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
  have hc0_le_T : c₀ ≤ cT := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc0_le_pow : 64 * c₀ ≤ 1 / 200 := by
    have h := min_le_right (min (min cA cB) cT) (1 / 12800 : ℝ)
    linarith only [h]
  by_cases ht_le : |t| ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ)
  · have hq_gt_q0 : ((p ^ γ₀ : ℕ) : ℝ) < ((p ^ γ : ℕ) : ℝ) := by
      by_contra hle; push Not at hle
      have hq15 : ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) ≤ ((p ^ γ₀ : ℕ) : ℝ) ^ (15 : ℝ) :=
        Real.rpow_le_rpow hq_pos.le hle (by norm_num)
      have hH_le : H ≤ ((p ^ γ₀ : ℕ) : ℝ) ^ (15 : ℝ) + 3 := max_le (hle.trans (by
        calc ((p ^ γ₀ : ℕ) : ℝ) = ((p ^ γ₀ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((p ^ γ₀ : ℕ) : ℝ) ^ (15 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq0_ge1 (by norm_num)
          _ ≤ ((p ^ γ₀ : ℕ) : ℝ) ^ (15 : ℝ) + 3 := by linarith only []))
        (by linarith only [ht_le, hq15])
      have hq15_ge1 : (1 : ℝ) ≤ ((p ^ γ₀ : ℕ) : ℝ) ^ (15 : ℝ) :=
        Real.one_le_rpow hq0_ge1 (by norm_num)
      linarith only [hH_ge_q0, hH_le, hq15_ge1]
    have hγ_ge_γ0 : γ₀ ≤ γ := by
      by_contra hlt; push Not at hlt
      have h1 : p ^ γ ≤ p ^ γ₀ := Nat.pow_le_pow_right hp.pos hlt.le
      have h2 : ((p ^ γ : ℕ) : ℝ) ≤ ((p ^ γ₀ : ℕ) : ℝ) := Nat.cast_le.mpr h1
      linarith only [hq_gt_q0, h2]
    have hγA : γA ≤ γ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hγ_ge_γ0
    have hγ10 : 10 ≤ γ := le_trans (le_max_right _ _) hγ_ge_γ0
    have hq_ge_1024 : (1024 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := by
      have h1 : 2 ^ 10 ≤ p ^ γ :=
        (Nat.pow_le_pow_left hp.two_le 10).trans (Nat.pow_le_pow_right hp.pos hγ10)
      have : (1024 : ℕ) ≤ p ^ γ := by simpa using h1
      exact_mod_cast this
    have hH_ge_q : ((p ^ γ : ℕ) : ℝ) ≤ H := le_max_left _ _
    have hlogq_pos : 0 < Real.log ((p ^ γ : ℕ) : ℝ) := Real.log_pos (by linarith only [hq_ge_1024])
    have hlogq_le_H : Real.log ((p ^ γ : ℕ) : ℝ) ≤ Real.log H := Real.log_le_log hq_pos hH_ge_q
    have hH_le_q16 : H ≤ ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) := by
      have hq15_ge : (1024 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) := by
        calc (1024 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hq_ge_1024
          _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hq_ge_1024]) (by norm_num)
      have hq16 : ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) * ((p ^ γ : ℕ) : ℝ) =
          ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) := by rw [← Real.rpow_add_one hq_pos.ne']; norm_num
      refine max_le ?_ ?_
      · calc ((p ^ γ : ℕ) : ℝ) = ((p ^ γ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (16 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hq_ge_1024]) (by norm_num)
      · have h1 : |t| + 3 ≤ 2 * ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) := by linarith only [ht_le, hq15_ge]
        have h2 : 2 * ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) ≤
            ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) * ((p ^ γ : ℕ) : ℝ) := by
          rw [mul_comm _ ((p ^ γ : ℕ) : ℝ)]
          exact mul_le_mul_of_nonneg_right (by linarith only [hq_ge_1024]) (by positivity)
        exact h1.trans (h2.trans hq16.le)
    by_cases hN_le_q11 : (N : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (11 : ℝ)
    · have hN_lo_A : Real.exp (CA1 * (Real.log ((p ^ γ : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hN_small
        have hCA : CA1 ≤ C₁ := le_trans (le_max_left CA1 CB1) (le_max_left _ CT1)
        exact mul_le_mul hCA (Real.rpow_le_rpow hlogq_pos.le hlogq_le_H (by norm_num))
          (by positivity) (by positivity)
      refine (hA γ hγA χ hprim t N M ht_le hN_lo_A hN_le_q11 hNM hM2N).trans ?_
      have hexp_le : -cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 ≤
          -c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 := by
        have h1 : c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 ≤
            cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 := by
          have hnum : c₀ * (Real.log (N : ℝ)) ^ 3 ≤ cA * (Real.log (N : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right hc0_le_A (pow_nonneg hlogN_nn 3)
          have hden : (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 ≤ (Real.log H) ^ 2 :=
            pow_le_pow_left₀ hlogq_pos.le hlogq_le_H 2
          exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogq_pos 2) hden)
        have hL : -cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2 =
            -(cA * (Real.log (N : ℝ)) ^ 3 / (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2) := by ring
        have hR : -c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 =
            -(c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by ring
        rw [hL, hR]; linarith only [h1]
      have hCA2_le : CA2 ≤ C₀ :=
        le_trans (le_max_left CA2 CB2) (le_trans (le_max_left _ _) (le_max_left _ _))
      gcongr
    · push Not at hN_le_q11
      exact primePow_case_large_q_large_N hp χ hprim hH_ge_4 hlogH_ge hN_pos hN_hi hNM hM2N
        hq_ge_1024 hH_le_q16 ht_le hN_le_q11 hC0_ge_100 hc0_le_pow
  · push Not at ht_le
    have hq_le_q15 : ((p ^ γ : ℕ) : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) := by
      calc ((p ^ γ : ℕ) : ℝ) = ((p ^ γ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((p ^ γ : ℕ) : ℝ) ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
    have hH_eq : H = |t| + 3 := max_eq_right (by linarith only [hq_le_q15, ht_le])
    have ht_ge_T0 : T₀ ≤ |t| := by linarith only [hH_ge_2T0, hH_eq, hT0]
    have ht_ge_halfH : H / 2 ≤ |t| := by
      have h6 : (6 : ℝ) ≤ H := by
        have := Real.add_one_le_exp (2 * 10 ^ 6 : ℝ); linarith only [this, hH_ge_e6]
      linarith only [h6, hH_eq]
    have ht_pos : 0 < |t| := by linarith only [ht_ge_T0, hT0]
    have ht_ge_e5 : Real.exp (10 ^ 5 : ℝ) ≤ |t| := by
      have h1 : Real.exp (10 ^ 5 : ℝ) ≤ Real.exp (2 * 10 ^ 6 : ℝ) / 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp (19 * 10 ^ 5 : ℝ) :=
          two_le_exp_one_B.trans (Real.exp_le_exp.mpr (by norm_num))
        rw [le_div_iff₀ (by norm_num)]
        calc Real.exp (10 ^ 5 : ℝ) * 2
            ≤ Real.exp (10 ^ 5 : ℝ) * Real.exp (19 * 10 ^ 5 : ℝ) := by gcongr
          _ = Real.exp (2 * 10 ^ 6 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
      have hhalf : Real.exp (2 * 10 ^ 6 : ℝ) / 2 ≤ H / 2 :=
        div_le_div_of_nonneg_right hH_ge_e6 (by norm_num)
      exact h1.trans (hhalf.trans ht_ge_halfH)
    have hlogt_pos : 0 < Real.log |t| := by
      have h1 : (10 ^ 5 : ℝ) ≤ Real.log |t| := by
        calc (10 ^ 5 : ℝ) = Real.log (Real.exp (10 ^ 5 : ℝ)) := (Real.log_exp _).symm
          _ ≤ Real.log |t| := Real.log_le_log (Real.exp_pos _) ht_ge_e5
      linarith only [h1]
    have hlogt_le_H : Real.log |t| ≤ Real.log H :=
      Real.log_le_log ht_pos (by linarith only [hH_eq])
    by_cases hN_le_t : (N : ℝ) ≤ |t| ^ (7 / 10 : ℝ)
    · by_cases hγ_ge : γ₀ ≤ γ
      · have hγB : γB ≤ γ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hγ_ge
        have hN_lo_B : Real.exp (CB1 * (Real.log |t|) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) := by
          refine le_trans (Real.exp_le_exp.mpr ?_) hN_small
          have hCB : CB1 ≤ C₁ := le_trans (le_max_right CA1 CB1) (le_max_left _ CT1)
          exact mul_le_mul hCB (Real.rpow_le_rpow hlogt_pos.le hlogt_le_H (by norm_num))
            (by positivity) (by positivity)
        refine (hB γ hγB χ t N M ht_le hN_lo_B hN_le_t hNM hM2N).trans ?_
        have hexp_le : -cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 ≤
            -c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 := by
          have h1 : c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 ≤
              cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 := by
            have hnum : c₀ * (Real.log (N : ℝ)) ^ 3 ≤ cB * (Real.log (N : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hc0_le_B (pow_nonneg hlogN_nn 3)
            have hden : (Real.log |t|) ^ 2 ≤ (Real.log H) ^ 2 :=
              pow_le_pow_left₀ hlogt_pos.le hlogt_le_H 2
            exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
              (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogt_pos 2) hden)
          have hL : -cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 =
              -(cB * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by ring
          have hR : -c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 =
              -(c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by ring
          rw [hL, hR]; linarith only [h1]
        have hCB2_le : CB2 ≤ C₀ :=
          le_trans (le_max_right CA2 CB2) (le_trans (le_max_left _ _) (le_max_left _ _))
        gcongr
      · push Not at hγ_ge
        have hq_le_q0 : ((p ^ γ : ℕ) : ℝ) ≤ ((p ^ γ₀ : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_le_pow_right hp.pos hγ_ge.le)
        have hq_le_Nhalf : ((p ^ γ : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
          have hlogq0_le : 2 * Real.log ((p ^ γ₀ : ℕ) : ℝ) ≤ (Real.log H) ^ (2 / 3 : ℝ) := by
            have h1 : (2 * Real.log ((p ^ γ₀ : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ Real.log H := by
              have := Real.log_le_log (Real.exp_pos _) hH_ge_logq0
              rw [Real.log_exp] at this; linarith only [this]
            have hnn : 0 ≤ 2 * Real.log ((p ^ γ₀ : ℕ) : ℝ) :=
              mul_nonneg (by norm_num) (Real.log_nonneg hq0_ge1)
            calc 2 * Real.log ((p ^ γ₀ : ℕ) : ℝ)
                = ((2 * Real.log ((p ^ γ₀ : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
                  rw [← Real.rpow_mul hnn]; norm_num
              _ ≤ (Real.log H) ^ (2 / 3 : ℝ) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 (by norm_num)
          have hlogN_ge : (Real.log H) ^ (2 / 3 : ℝ) ≤ Real.log (N : ℝ) := by
            calc (Real.log H) ^ (2 / 3 : ℝ) = Real.log (Real.exp ((Real.log H) ^ (2 / 3 : ℝ))) :=
                  (Real.log_exp _).symm
              _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hN_lo
          have hq0_le_Nhalf : ((p ^ γ₀ : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            have hq0_pos : (0 : ℝ) < ((p ^ γ₀ : ℕ) : ℝ) := by linarith only [hq0_ge1]
            rw [Real.rpow_def_of_pos hN_pos_r, ← Real.exp_log hq0_pos]
            exact Real.exp_le_exp.mpr (by linarith only [hlogq0_le, hlogN_ge])
          exact hq_le_q0.trans hq0_le_Nhalf
        have hN_lo_T : Real.exp (CT1 * (Real.log |t|) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) := by
          refine le_trans (Real.exp_le_exp.mpr ?_) hN_small
          have hCT : CT1 ≤ C₁ := le_max_right _ CT1
          exact mul_le_mul hCT (Real.rpow_le_rpow hlogt_pos.le hlogt_le_H (by norm_num))
            (by positivity) (by positivity)
        refine (hT (p ^ γ) hq_pos_n χ t N M ht_ge_T0 hN_lo_T hN_le_t hq_le_Nhalf hNM hM2N).trans ?_
        have hexp_le : -cT * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 ≤
            -c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 := by
          have h1 : c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 ≤
              cT * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 := by
            have hnum : c₀ * (Real.log (N : ℝ)) ^ 3 ≤ cT * (Real.log (N : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hc0_le_T (pow_nonneg hlogN_nn 3)
            have hden : (Real.log |t|) ^ 2 ≤ (Real.log H) ^ 2 :=
              pow_le_pow_left₀ hlogt_pos.le hlogt_le_H 2
            exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
              (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogt_pos 2) hden)
          have hL : -cT * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2 =
              -(cT * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by ring
          have hR : -c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2 =
              -(c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log H) ^ 2) := by ring
          rw [hL, hR]; linarith only [h1]
        have hCT2_le : CT2 ≤ C₀ :=
          le_trans (le_max_left CT2 100) (le_trans (le_max_right _ _) (le_max_left _ _))
        gcongr
    · push Not at hN_le_t
      exact primePow_case_large_t_large_N hp χ hH_ge_4 hH_eq ht_ge_e5 hN_ge1 hN_hi hNM hM2N
        ht_le hN_le_t hC0_ge_100 hc0_le_pow

end DirichletCharacter
