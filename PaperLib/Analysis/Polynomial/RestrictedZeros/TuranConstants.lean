module

public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Babenko–Pichugov and Tyrygin Extremal Constants

Definitions, explicit bounds, kernel integral representations, $p \to \infty$ convergence, and
degree-$n$ order asymptotics for the Babenko–Pichugov weighted $L^\infty$ constant $A_\infty(n)$
and Tyrygin's weighted $L^p$ constant $A_p(n)$.

## Main declarations

- `Polynomial.babenkoPichugovConst`, `Polynomial.babenkoPichugovConst_def`,
  `Polynomial.babenkoPichugovConst_pos`:
  $A_\infty(n) = \frac{\sqrt{n}}{\sqrt{2}}\left(1 - \frac{1}{2n}\right)^{n - 1/2}$.
- `Polynomial.tyryginConst`, `Polynomial.tyryginConst_def`, `Polynomial.tyryginConst_top`,
  `Polynomial.tyryginConst_ofReal`, `Polynomial.tyryginConst_one`,
  `Polynomial.tyryginConst_pos`: Tyrygin's constant $A_p(n)$ for $p \in [1, \infty]$.
- `Polynomial.tyryginKernel`, `Polynomial.tyryginKernel_def`, `Polynomial.tyryginKernel_apply`,
  `Polynomial.tyryginKernel_nonneg`, `Polynomial.tyryginKernel_le_babenkoPichugovConst`,
  `Polynomial.exists_tyryginKernel_eq_babenkoPichugovConst`,
  `Polynomial.integral_tyryginKernel_rpow`: the extremal trigonometric kernel
  $g_n(\theta) = n \cos^{2n - 1}(\theta / 2) \sin(\theta / 2)$ and its $L^p[0, \pi]$ integral
  identity.
- `Polynomial.sqrt_div_sqrt_two_exp_lt_babenkoPichugovConst`,
  `Polynomial.babenkoPichugovConst_le_sqrt_div_sqrt_two`,
  `Polynomial.tendsto_tyryginConst_atTop`, `Polynomial.isTheta_tyryginConst`: bounds,
  $p \to \infty$ limit, and $n \to \infty$ order asymptotics $A_p(n) = \Theta(n^{(1 - 1/p)/2})$.

## References

* Mikhail A. Komarov, *On reverse Markov-Nikol'skii inequalities for polynomials with restricted
  zeros*, arXiv:2405.19158 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace Polynomial

open MeasureTheory Asymptotics Filter
open scoped Topology

/-! ### Babenko–Pichugov and Tyrygin Constants -/

/-- The Babenko–Pichugov extremal constant
$A_\infty(n) = \frac{\sqrt{n}}{\sqrt{2}}\left(1 - \frac{1}{2n}\right)^{n - 1/2}$. -/
noncomputable def babenkoPichugovConst (n : ℕ) : ℝ :=
  (√(n : ℝ) / √2) * (1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2)

/-- Unfolding equation for `Polynomial.babenkoPichugovConst`. -/
theorem babenkoPichugovConst_def (n : ℕ) :
    babenkoPichugovConst n = (√(n : ℝ) / √2) * (1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2) :=
  rfl

/-- The Tyrygin weighted $L^p$ extremal constant $A_p(n)$, equal to `babenkoPichugovConst n` at
$p = \infty$ and $n\,\mathrm{B}\!\left(\frac{(2n - 1)p + 1}{2},\,\frac{p + 1}{2}\right)^{1/p}$
for $0 < p < \infty$. -/
noncomputable def tyryginConst (p : ℝ≥0∞) (n : ℕ) : ℝ :=
  if p = ⊤ then babenkoPichugovConst n
  else (n : ℝ) *
    (ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * p.toReal + 1) / 2)
      ((p.toReal + 1) / 2)) ^ (1 / p.toReal)

/-- Unfolding equation for `Polynomial.tyryginConst`. -/
theorem tyryginConst_def (p : ℝ≥0∞) (n : ℕ) :
    tyryginConst p n = if p = ⊤ then babenkoPichugovConst n
      else (n : ℝ) *
        (ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * p.toReal + 1) / 2)
          ((p.toReal + 1) / 2)) ^ (1 / p.toReal) :=
  rfl

/-- At $p = \infty$, `Polynomial.tyryginConst ⊤ n` reduces to
`Polynomial.babenkoPichugovConst n`. -/
@[simp]
theorem tyryginConst_top (n : ℕ) : tyryginConst ⊤ n = babenkoPichugovConst n := by
  simp [tyryginConst_def]

/-- For finite $p > 0$, `Polynomial.tyryginConst (ENNReal.ofReal p) n` equals
$n\,\mathrm{B}\!\left(\frac{(2n - 1)p + 1}{2},\,\frac{p + 1}{2}\right)^{1/p}$. -/
theorem tyryginConst_ofReal {p : ℝ} (hp : 0 < p) (n : ℕ) :
    tyryginConst (ENNReal.ofReal p) n =
      (n : ℝ) *
        (ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * p + 1) / 2)
          ((p + 1) / 2)) ^ (1 / p) := by
  simp [tyryginConst_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

/-- At $p = 1$, `Polynomial.tyryginConst 1 n = 1` for every $n \ge 1$. -/
@[simp]
theorem tyryginConst_one {n : ℕ} (hn : 1 ≤ n) : tyryginConst 1 n = 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [h1, tyryginConst_ofReal zero_lt_one n]
  have ha : ((2 * (n : ℝ) - 1) * 1 + 1) / 2 = (n : ℝ) := by ring
  have hb : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [ha, hb, ProbabilityTheory.beta_one_right hn_pos.le]
  norm_num [hn_pos.ne']

/-- For every $n \ge 1$, `0 < Polynomial.babenkoPichugovConst n`. -/
theorem babenkoPichugovConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < babenkoPichugovConst n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 0 < 1 - 1 / (2 * (n : ℝ)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  rw [babenkoPichugovConst_def]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr zero_lt_two))
    (Real.rpow_pos_of_pos hbase _)

/-- For every $p \in [1, \infty]$ and $n \ge 1$, `0 < Polynomial.tyryginConst p n`. -/
theorem tyryginConst_pos {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    0 < tyryginConst p n := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simpa using babenkoPichugovConst_pos hn
  · have hp_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hp_top hp)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha : 0 < ((2 * (n : ℝ) - 1) * p.toReal + 1) / 2 := by nlinarith
    have hb : 0 < (p.toReal + 1) / 2 := by positivity
    rw [tyryginConst_def]
    split_ifs with h
    · exact absurd h hp_top
    · exact mul_pos (by linarith) (Real.rpow_pos_of_pos (ProbabilityTheory.beta_pos ha hb) _)

/-! ### Bounds, Kernel Integral Identity, Limit, and Asymptotics of $A_p(n)$ -/

/-- Lower exponential bound $\sqrt{n}/\sqrt{2e} < A_\infty(n)$ for every $n \ge 1$. -/
theorem sqrt_div_sqrt_two_exp_lt_babenkoPichugovConst {n : ℕ} (hn : 1 ≤ n) :
    √(n : ℝ) / √(2 * Real.exp 1) < babenkoPichugovConst n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h1m_pos : 0 < 1 + 1 / (2 * (n : ℝ) - 1) := by positivity
  have h1m_ne : 1 + 1 / (2 * (n : ℝ) - 1) ≠ 1 := by
    have : 0 < 1 / (2 * (n : ℝ) - 1) := one_div_pos.mpr hm_pos
    linarith
  have hlog : Real.log (1 + 1 / (2 * (n : ℝ) - 1)) < 1 / (2 * (n : ℝ) - 1) := by
    have := Real.log_lt_sub_one_of_pos h1m_pos h1m_ne
    linarith
  have hmul : (2 * (n : ℝ) - 1) * Real.log (1 + 1 / (2 * (n : ℝ) - 1)) < 1 := by
    have := mul_lt_mul_of_pos_left hlog hm_pos
    rwa [mul_one_div_cancel hm_pos.ne'] at this
  have hpow_lt : (1 + 1 / (2 * (n : ℝ) - 1)) ^ (2 * (n : ℝ) - 1) < Real.exp 1 := by
    rw [Real.rpow_def_of_pos h1m_pos, mul_comm]
    exact Real.exp_lt_exp.mpr hmul
  have hinv_eq : 1 - 1 / (2 * (n : ℝ)) = (1 + 1 / (2 * (n : ℝ) - 1))⁻¹ := by
    field_simp [hn_pos.ne', hm_pos.ne']
    ring
  have hpow_gt : (Real.exp 1) ^ (-(1 / 2 : ℝ)) < (1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2) := by
    have h1 : (1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2) =
        ((1 + 1 / (2 * (n : ℝ) - 1)) ^ (2 * (n : ℝ) - 1)) ^ (-(1 / 2 : ℝ)) := by
      rw [hinv_eq, Real.inv_rpow h1m_pos.le, ← Real.rpow_neg h1m_pos.le,
        ← Real.rpow_mul h1m_pos.le]
      congr 1; ring
    rw [h1]
    exact Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos h1m_pos _) hpow_lt (by norm_num)
  have hexp_sqrt : (Real.exp 1) ^ (-(1 / 2 : ℝ)) = (√(Real.exp 1))⁻¹ := by
    rw [Real.rpow_neg (Real.exp_pos 1).le, ← Real.sqrt_eq_rpow]
  rw [babenkoPichugovConst_def, Real.sqrt_mul zero_le_two, div_mul_eq_div_div, div_eq_mul_inv,
    ← hexp_sqrt]
  exact mul_lt_mul_of_pos_left hpow_gt
    (div_pos (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr zero_lt_two))

/-- Upper bound $A_\infty(n) \le \sqrt{n}/\sqrt{2}$ for every $n \in \mathbb{N}$. -/
theorem babenkoPichugovConst_le_sqrt_div_sqrt_two (n : ℕ) :
    babenkoPichugovConst n ≤ √(n : ℝ) / √2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [babenkoPichugovConst_def]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase_nn : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hbase_le : 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [sub_le_self_iff]; positivity
    have hpow_le : (1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2) ≤ 1 :=
      Real.rpow_le_one hbase_nn hbase_le (by linarith)
    rw [babenkoPichugovConst_def]
    exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (mul_one _)

/-- The extremal trigonometric kernel $g_n(\theta) = n \cos^{2n - 1}(\theta / 2)\sin(\theta / 2)$
whose $L^p[0, \pi]$ norm equals $A_p(n)$. -/
noncomputable def tyryginKernel (n : ℕ) (θ : ℝ) : ℝ :=
  (n : ℝ) * Real.cos (θ / 2) ^ (2 * n - 1) * Real.sin (θ / 2)

/-- Functional unfolding equation for `Polynomial.tyryginKernel`. -/
theorem tyryginKernel_def (n : ℕ) :
    tyryginKernel n = fun θ : ℝ ↦ (n : ℝ) * Real.cos (θ / 2) ^ (2 * n - 1) * Real.sin (θ / 2) :=
  rfl

/-- Pointwise evaluation of `Polynomial.tyryginKernel`. -/
@[simp]
theorem tyryginKernel_apply (n : ℕ) (θ : ℝ) :
    tyryginKernel n θ = (n : ℝ) * Real.cos (θ / 2) ^ (2 * n - 1) * Real.sin (θ / 2) :=
  rfl

private lemma tyryginKernel_cont (n : ℕ) : Continuous (tyryginKernel n) := by
  rw [tyryginKernel_def]
  exact continuous_const.mul ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow _) |>.mul
    (Real.continuous_sin.comp (continuous_id.div_const 2))

/-- Nonnegativity of `Polynomial.tyryginKernel n θ` on $[0, \pi]$. -/
theorem tyryginKernel_nonneg {n : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    0 ≤ tyryginKernel n θ := by
  have h0 : 0 ≤ θ / 2 := by linarith [hθ.1]
  have h1 : θ / 2 ≤ Real.pi / 2 := by linarith [hθ.2]
  have hcos : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  rw [tyryginKernel_apply]
  positivity

private lemma tyryginKernel_sq_eq (n : ℕ) (θ : ℝ) :
    (tyryginKernel n θ) ^ 2 =
      (n : ℝ) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) ^ (2 * n - 1) * Real.sin (θ / 2) ^ 2 := by
  rw [tyryginKernel_apply]
  have hcs : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 * n - 1) 2, pow_mul, hcs]

/-- Pointwise bound $g_n(\theta) \le A_\infty(n)$ for every $n \ge 1$ and $\theta \in \mathbb{R}$.
-/
theorem tyryginKernel_le_babenkoPichugovConst {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    tyryginKernel n θ ≤ babenkoPichugovConst n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hA_pos : 0 < babenkoPichugovConst n := babenkoPichugovConst_pos hn
  set t : ℝ := Real.sin (θ / 2) ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := Real.sin_sq_le_one _
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hm_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h_amgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (w₂ := 1 / (2 * (n : ℝ)))
    (p₁ := 1 - t) (p₂ := (2 * (n : ℝ) - 1) * t)
    (by positivity) (by positivity) h1t (by positivity) (by field_simp; ring)
  have h_arith : ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) * (1 - t) +
      (1 / (2 * (n : ℝ))) * ((2 * (n : ℝ) - 1) * t) = 1 - 1 / (2 * (n : ℝ)) := by
    field_simp; ring
  rw [h_arith] at h_amgm
  have h_pow_amgm :
      ((1 - t) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
        ((2 * (n : ℝ) - 1) * t) ^ (1 / (2 * (n : ℝ)))) ^ (2 * (n : ℝ)) ≤
      (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h_amgm hN_pos.le
  have hlhs : ((1 - t) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
      ((2 * (n : ℝ) - 1) * t) ^ (1 / (2 * (n : ℝ)))) ^ (2 * (n : ℝ)) =
      (2 * (n : ℝ) - 1) * (1 - t) ^ (2 * n - 1) * t := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul h1t, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hN_pos.ne', one_div_mul_cancel hN_pos.ne', Real.rpow_one,
      ← Real.rpow_natCast (1 - t) (2 * n - 1)]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hlhs] at h_pow_amgm
  have hrhs_eq : (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ)) =
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) *
        (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ) - 1) := by
    have h1n_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
      rw [sub_pos, div_lt_one hN_pos]; linarith
    have hadd : (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ)) =
        (1 - 1 / (2 * (n : ℝ))) ^ ((2 * (n : ℝ) - 1) + 1) := by
      congr 1; ring
    rw [hadd, Real.rpow_add_one h1n_pos.ne']
    have hcoeff : (1 - 1 / (2 * (n : ℝ))) = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
      field_simp [hN_pos.ne']
    rw [hcoeff, mul_comm]
  rw [hrhs_eq] at h_pow_amgm
  have hprod_le : (1 - t) ^ (2 * n - 1) * t ≤
      1 / (2 * (n : ℝ)) * (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left h_pow_amgm (inv_nonneg.mpr hm_pos.le)
    have hL : (2 * (n : ℝ) - 1)⁻¹ * ((2 * (n : ℝ) - 1) * (1 - t) ^ (2 * n - 1) * t) =
        (1 - t) ^ (2 * n - 1) * t := by field_simp [hm_pos.ne']
    have hR : (2 * (n : ℝ) - 1)⁻¹ *
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ)) * (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ) - 1)) =
        1 / (2 * (n : ℝ)) * (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ) - 1) := by
      field_simp [hm_pos.ne']
    linarith
  have hsq_le : (tyryginKernel n θ) ^ 2 ≤ (babenkoPichugovConst n) ^ 2 := by
    rw [tyryginKernel_sq_eq n θ, babenkoPichugovConst_def, mul_pow, div_pow,
      Real.sq_sqrt hn_pos.le, Real.sq_sqrt zero_le_two,
      ← Real.rpow_two ((1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2)),
      ← Real.rpow_mul (by rw [sub_nonneg, div_le_one hN_pos]; linarith)]
    rw [show ((n : ℝ) - 1 / 2) * 2 = 2 * (n : ℝ) - 1 by ring]
    calc
      (n : ℝ) ^ 2 * (1 - t) ^ (2 * n - 1) * t = (n : ℝ) ^ 2 * ((1 - t) ^ (2 * n - 1) * t) := by
        ring
      _ ≤ (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ)) * (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ) - 1)) := by
        gcongr
      _ = (n : ℝ) / 2 * (1 - 1 / (2 * (n : ℝ))) ^ (2 * (n : ℝ) - 1) := by
        field_simp [hn_pos.ne']
  exact le_of_sq_le_sq hsq_le hA_pos.le

/-- Attainment of $A_\infty(n)$ by `Polynomial.tyryginKernel n` on $[0, \pi]$ for $n \ge 1$. -/
theorem exists_tyryginKernel_eq_babenkoPichugovConst {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ₀ ∈ Set.Icc 0 Real.pi, tyryginKernel n θ₀ = babenkoPichugovConst n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let s₀ : ℝ := 1 / √(2 * (n : ℝ))
  have hs0_pos : 0 < s₀ := by positivity
  have hs0_le : s₀ ≤ 1 := by
    dsimp [s₀]
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity)), Real.le_sqrt' (by positivity)]
    linarith
  let θ₀ : ℝ := 2 * Real.arcsin s₀
  have hθ0_mem : θ₀ ∈ Set.Icc 0 Real.pi := by
    constructor
    · dsimp [θ₀]; linarith [Real.arcsin_nonneg.mpr hs0_pos.le]
    · dsimp [θ₀]; linarith [Real.arcsin_le_pi_div_two s₀]
  refine ⟨θ₀, hθ0_mem, ?_⟩
  have hsin_eq : Real.sin (θ₀ / 2) = s₀ := by
    dsimp [θ₀]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) hs0_le]
  have hsin_sq : Real.sin (θ₀ / 2) ^ 2 = 1 / (2 * (n : ℝ)) := by
    rw [hsin_eq]
    dsimp [s₀]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hsq : (tyryginKernel n θ₀) ^ 2 = (babenkoPichugovConst n) ^ 2 := by
    rw [tyryginKernel_sq_eq n θ₀, hsin_sq, babenkoPichugovConst_def, mul_pow, div_pow,
      Real.sq_sqrt hn_pos.le, Real.sq_sqrt zero_le_two,
      ← Real.rpow_two ((1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2)),
      ← Real.rpow_mul (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)]
    rw [show ((n : ℝ) - 1 / 2) * 2 = 2 * (n : ℝ) - 1 by ring,
      ← Real.rpow_natCast (1 - 1 / (2 * (n : ℝ))) (2 * n - 1),
      Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hn_pos.ne']
  have hsum_pos : 0 < tyryginKernel n θ₀ + babenkoPichugovConst n := by
    have := tyryginKernel_nonneg (n := n) hθ0_mem
    have := babenkoPichugovConst_pos hn
    linarith
  have hprod : (tyryginKernel n θ₀ - babenkoPichugovConst n) *
      (tyryginKernel n θ₀ + babenkoPichugovConst n) = 0 := by linarith
  have hsub := (mul_eq_zero.mp hprod).resolve_right hsum_pos.ne'
  linarith

/-- Exact beta-function integral identity $\int_0^\pi g_n(\theta)^p\,d\theta = \{A_p(n)\}^p$ for
$n \ge 1$ and $p > 0$. -/
theorem integral_tyryginKernel_rpow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∫ θ in (0 : ℝ)..Real.pi, (tyryginKernel n θ) ^ p = (tyryginConst (ENNReal.ofReal p) n) ^ p := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let f : ℝ → ℝ := fun θ ↦ Real.sin (θ / 2) ^ 2
  have hf_deriv : ∀ θ ∈ Set.uIcc 0 Real.pi,
      HasDerivAt f (Real.sin (θ / 2) * Real.cos (θ / 2)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) θ :=
      (hasDerivAt_id θ).div_const 2
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ / 2)).comp θ hlin
    have h2 : HasDerivAt f (2 * Real.sin (θ / 2) ^ (2 - 1) * (Real.cos (θ / 2) * (1 / 2))) θ :=
      h1.pow 2
    convert h2 using 1
    ring
  let g : ℝ → ℝ := fun t ↦ (n : ℝ) ^ p * (1 - t) ^ (((2 * (n : ℝ) - 1) * p - 1) / 2) *
    t ^ ((p - 1) / 2)
  have h_sub : (∫ θ in (0 : ℝ)..Real.pi, (tyryginKernel n θ) ^ p) =
      ∫ θ in (0 : ℝ)..Real.pi, (g ∘ f) θ * (Real.sin (θ / 2) * Real.cos (θ / 2)) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hθ0 : 0 < θ / 2 := by linarith [hθ.1]
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · simp only [tyryginKernel_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
        mul_one, Function.comp_def, g, f, one_pow, sub_self]
      have h2n1 : 2 * n - 1 ≠ 0 := by omega
      rw [zero_pow h2n1, mul_zero, Real.zero_rpow hp.ne', mul_zero, mul_zero]
    · have hsin : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
      have hcos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hθ_lt]⟩
      have h1s : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      dsimp only [Function.comp_def, g, f]
      rw [tyryginKernel_apply, Real.mul_rpow (by positivity) hsin.le,
        Real.mul_rpow hn_pos.le (by positivity), h1s,
        ← Real.rpow_natCast (Real.cos (θ / 2)) (2 * n - 1), ← Real.rpow_mul hcos.le,
        ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hcos.le,
        ← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_mul hsin.le,
        Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hcos_eq : Real.cos (θ / 2) ^ ((2 * (n : ℝ) - 1) * p) =
          Real.cos (θ / 2) ^ ((2 : ℝ) * (((2 * (n : ℝ) - 1) * p - 1) / 2)) *
            Real.cos (θ / 2) := by
        rw [← Real.rpow_add_one hcos.ne']
        congr 1; ring
      have hsin_eq : Real.sin (θ / 2) ^ p =
          Real.sin (θ / 2) ^ ((2 : ℝ) * ((p - 1) / 2)) * Real.sin (θ / 2) := by
        rw [← Real.rpow_add_one hsin.ne']
        congr 1; ring
      rw [hcos_eq, hsin_eq]
      ring
  have hf_mono : ∀ θ ∈ Set.Ioo (min 0 Real.pi) (max 0 Real.pi),
      0 ≤ Real.sin (θ / 2) * Real.cos (θ / 2) := by
    intro θ hθ
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    exact mul_nonneg hsin_nn hcos_nn
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (by fun_prop) (fun θ hθ ↦ hf_deriv θ (Set.Ioo_subset_Icc_self hθ)) hf_mono
  have hf0 : f 0 = 0 := by simp [f]
  have hfπ : f Real.pi = 1 := by simp [f]
  rw [h_sub, hcov, hf0, hfπ]
  have ha : 0 < ((2 * (n : ℝ) - 1) * p + 1) / 2 := by nlinarith
  have hb : 0 < (p + 1) / 2 := by positivity
  have hbeta_eq : ∫ t in (0 : ℝ)..1, g t = (n : ℝ) ^ p *
      ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * p + 1) / 2) ((p + 1) / 2) := by
    have hswap : ∫ t in (0 : ℝ)..1, g t =
        (n : ℝ) ^ p * ∫ t in (0 : ℝ)..1, t ^ ((p + 1) / 2 - 1) *
          (1 - t) ^ (((2 * (n : ℝ) - 1) * p + 1) / 2 - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [g]
      have e1 : (p + 1) / 2 - 1 = (p - 1) / 2 := by ring
      have e2 : ((2 * (n : ℝ) - 1) * p + 1) / 2 - 1 = ((2 * (n : ℝ) - 1) * p - 1) / 2 := by ring
      rw [e1, e2]
      ring
    rw [hswap, TauCeti.integral_rpow_mul_one_sub_rpow hb ha, ProbabilityTheory.beta_comm]
  rw [hbeta_eq, tyryginConst_ofReal hp n, Real.mul_rpow hn_pos.le
    (Real.rpow_nonneg (ProbabilityTheory.beta_pos ha hb).le _),
    ← Real.rpow_mul (ProbabilityTheory.beta_pos ha hb).le, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Convergence of the Tyrygin extremal constants $A_p(n) \to A_\infty(n)$ as $p \to \infty$,
for every $n \ge 1$. -/
theorem tendsto_tyryginConst_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun p : ℝ ↦ tyryginConst (ENNReal.ofReal p) n) atTop
      (nhds (babenkoPichugovConst n)) := by
  have hA_pos : 0 < babenkoPichugovConst n := babenkoPichugovConst_pos hn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨θ₀, hθ0_mem, hθ0_eq⟩ := exists_tyryginKernel_eq_babenkoPichugovConst hn
  have h_upper : ∀ᶠ p : ℝ in atTop, tyryginConst (ENNReal.ofReal p) n <
      babenkoPichugovConst n + ε := by
    have hpi_lim : Tendsto (fun p : ℝ ↦ Real.pi ^ (1 / p)) atTop (nhds 1) := by
      have hdiv : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hpow : Tendsto (fun x : ℝ ↦ Real.pi ^ x) (nhds 0) (nhds (Real.pi ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow Real.pi_pos.ne').tendsto
      simpa only [Function.comp_def, one_div, Real.rpow_zero] using (hpow.comp hdiv)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hpi_lim.eventually (gt_mem_nhds (by linarith [div_pos hε hA_pos] :
        (1 : ℝ) < 1 + ε / babenkoPichugovConst n))] with p hp1 hpi
    have hp : 0 < p := by linarith
    have h_int_le : (tyryginConst (ENNReal.ofReal p) n) ^ p ≤
        Real.pi * (babenkoPichugovConst n) ^ p := by
      rw [← integral_tyryginKernel_rpow hn hp]
      have hcont_pow : Continuous (fun θ : ℝ ↦ (tyryginKernel n θ) ^ p) :=
        (tyryginKernel_cont n).rpow_const (fun _ ↦ Or.inr hp.le)
      have h_mono := intervalIntegral.integral_mono_on Real.pi_pos.le
        (hcont_pow.intervalIntegrable 0 Real.pi)
        (intervalIntegrable_const (μ := volume))
        (fun θ hθ ↦ Real.rpow_le_rpow (tyryginKernel_nonneg hθ)
          (tyryginKernel_le_babenkoPichugovConst hn θ) hp.le)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h_mono
    have hA_nn : 0 ≤ tyryginConst (ENNReal.ofReal p) n :=
      (tyryginConst_pos (by simp [hp1]) hn).le
    have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn p) h_int_le (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hA_nn, mul_one_div_cancel hp.ne', Real.rpow_one,
      Real.mul_rpow Real.pi_pos.le (Real.rpow_nonneg hA_pos.le p),
      ← Real.rpow_mul hA_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at h_rpow
    have hmul : Real.pi ^ (1 / p) * babenkoPichugovConst n < babenkoPichugovConst n + ε := by
      have := mul_lt_mul_of_pos_right hpi hA_pos
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hA_pos.ne'] at this
    exact h_rpow.trans_lt hmul
  have h_lower : ∀ᶠ p : ℝ in atTop, babenkoPichugovConst n - ε <
      tyryginConst (ENNReal.ofReal p) n := by
    let δ : ℝ := min (ε / 2) (babenkoPichugovConst n / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hA_pos)
    have hm_pos : 0 < babenkoPichugovConst n - δ := by
      have : δ ≤ babenkoPichugovConst n / 2 := min_le_right _ _
      linarith
    have hcont_at : ContinuousAt (tyryginKernel n) θ₀ := (tyryginKernel_cont n).continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨η, hη, hη_ball⟩ := hcont_at δ hδ_pos
    let a : ℝ := max 0 (θ₀ - η / 2)
    let b : ℝ := min Real.pi (θ₀ + η / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨Real.pi_pos, by linarith [hθ0_mem.2]⟩, ⟨by linarith [hθ0_mem.1], by linarith⟩⟩
    have ha0 : 0 ≤ a := le_max_left _ _
    have hbπ : b ≤ Real.pi := min_le_left _ _
    have hsub : Set.Icc a b ⊆ Set.Icc 0 Real.pi := Set.Icc_subset_Icc ha0 hbπ
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hlen_lim : Tendsto (fun p : ℝ ↦ (b - a) ^ (1 / p)) atTop (nhds 1) := by
      have hdiv : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hpow : Tendsto (fun x : ℝ ↦ (b - a) ^ x) (nhds 0) (nhds ((b - a) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hba_pos.ne').tendsto
      simpa only [Function.comp_def, one_div, Real.rpow_zero] using (hpow.comp hdiv)
    have hlen_thresh : (babenkoPichugovConst n - ε) / (babenkoPichugovConst n - δ) < 1 := by
      rw [div_lt_one hm_pos]
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hlen_lim.eventually (lt_mem_nhds hlen_thresh)] with p hp1 hlen
    have hp : 0 < p := by linarith
    have hcont_pow : Continuous (fun θ : ℝ ↦ (tyryginKernel n θ) ^ p) :=
      (tyryginKernel_cont n).rpow_const (fun _ ↦ Or.inr hp.le)
    have h_pt : ∀ θ ∈ Set.Icc a b, (babenkoPichugovConst n - δ) ^ p ≤ (tyryginKernel n θ) ^ p := by
      intro θ hθ
      have hdist : dist θ θ₀ < η := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right 0 (θ₀ - η / 2), min_le_right Real.pi (θ₀ + η / 2),
          hθ.1, hθ.2]
      have hclose := hη_ball hdist
      rw [Real.dist_eq, abs_lt, hθ0_eq] at hclose
      exact Real.rpow_le_rpow hm_pos.le (by linarith [hclose.1]) hp.le
    have h_mono_sub : (b - a) * (babenkoPichugovConst n - δ) ^ p ≤
        ∫ θ in a..b, (tyryginKernel n θ) ^ p := by
      have hle := intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_const (μ := volume)) (hcont_pow.intervalIntegrable a b) h_pt
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    have h_sub_le : ∫ θ in a..b, (tyryginKernel n θ) ^ p ≤
        ∫ θ in (0 : ℝ)..Real.pi, (tyryginKernel n θ) ^ p := by
      have h_int_0π : IntervalIntegrable (fun θ ↦ (tyryginKernel n θ) ^ p) volume 0 Real.pi :=
        hcont_pow.intervalIntegrable 0 Real.pi
      have h_0a : 0 ≤ ∫ θ in (0 : ℝ)..a, (tyryginKernel n θ) ^ p :=
        intervalIntegral.integral_nonneg ha0 fun θ hθ ↦
          Real.rpow_nonneg (tyryginKernel_nonneg ⟨hθ.1, hθ.2.trans (hab.le.trans hbπ)⟩) p
      have h_bπ : 0 ≤ ∫ θ in b..Real.pi, (tyryginKernel n θ) ^ p :=
        intervalIntegral.integral_nonneg hbπ fun θ hθ ↦
          Real.rpow_nonneg (tyryginKernel_nonneg ⟨(ha0.trans hab.le).trans hθ.1, hθ.2⟩) p
      have h1 : IntervalIntegrable (fun θ ↦ (tyryginKernel n θ) ^ p) volume 0 a :=
        h_int_0π.mono_set (by
          rw [Set.uIcc_of_le ha0, Set.uIcc_of_le Real.pi_pos.le]
          exact Set.Icc_subset_Icc_right (hab.le.trans hbπ))
      have h2 : IntervalIntegrable (fun θ ↦ (tyryginKernel n θ) ^ p) volume a b :=
        h_int_0π.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le Real.pi_pos.le]; exact hsub)
      have h3 : IntervalIntegrable (fun θ ↦ (tyryginKernel n θ) ^ p) volume b Real.pi :=
        h_int_0π.mono_set (by
          rw [Set.uIcc_of_le hbπ, Set.uIcc_of_le Real.pi_pos.le]
          exact Set.Icc_subset_Icc_left (ha0.trans hab.le))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2] at hsplit
      linarith
    have h_int_ge : (b - a) * (babenkoPichugovConst n - δ) ^ p ≤
        (tyryginConst (ENNReal.ofReal p) n) ^ p := by
      rw [← integral_tyryginKernel_rpow hn hp]
      exact h_mono_sub.trans h_sub_le
    have hA_nn : 0 ≤ tyryginConst (ENNReal.ofReal p) n :=
      (tyryginConst_pos (by simp [hp1]) hn).le
    have h_rpow := Real.rpow_le_rpow (mul_nonneg hba_pos.le (Real.rpow_nonneg hm_pos.le p))
      h_int_ge (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow hba_pos.le (Real.rpow_nonneg hm_pos.le p),
      ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hA_nn, mul_one_div_cancel hp.ne',
      Real.rpow_one, Real.rpow_one] at h_rpow
    have hmul : babenkoPichugovConst n - ε < (b - a) ^ (1 / p) * (babenkoPichugovConst n - δ) := by
      have := mul_lt_mul_of_pos_right hlen hm_pos
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
    exact hmul.trans_le h_rpow
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_upper.and h_lower)
  refine ⟨N, fun p hp ↦ ?_⟩
  rcases hN p hp with ⟨hp_up, hp_lo⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_div_rpow_ge_exp_neg_two {M : ℝ} (hM : 2 ≤ M) :
    Real.exp (-2) ≤ (1 - 1 / M) ^ M := by
  have hM0 : 0 < M := by linarith
  have h1M : 0 < 1 - 1 / M := sub_pos.mpr ((div_lt_one hM0).mpr (by linarith))
  have hm1_pos : 0 < M - 1 := by linarith
  have hinv_eq : (1 - 1 / M)⁻¹ = 1 + 1 / (M - 1) := by
    field_simp [hM0.ne', hm1_pos.ne']
    ring
  have hlog : Real.log ((1 - 1 / M)⁻¹) ≤ 2 / M := by
    rw [hinv_eq]
    have hlog1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (M - 1))
    have hle : 1 / (M - 1) ≤ 2 / M := by
      rw [div_le_div_iff₀ hm1_pos hM0]
      linarith
    linarith
  have hmul : -2 ≤ M * Real.log (1 - 1 / M) := by
    have hneg : Real.log (1 - 1 / M) = -Real.log ((1 - 1 / M)⁻¹) := by
      rw [Real.log_inv, neg_neg]
    rw [hneg]
    have hle := mul_le_mul_of_nonneg_left hlog hM0.le
    rw [mul_div_cancel₀ _ hM0.ne'] at hle
    linarith
  rw [Real.rpow_def_of_pos h1M, mul_comm]
  exact Real.exp_le_exp.mpr hmul

private lemma beta_bounds_for_large {c M : ℝ} (hc : -1 < c) (hM : 2 ≤ M) :
    Real.exp (-2) / (c + 1) * M ^ (-(c + 1)) ≤ ProbabilityTheory.beta (c + 1) (M + 1) ∧
      ProbabilityTheory.beta (c + 1) (M + 1) ≤ Real.Gamma (c + 1) * M ^ (-(c + 1)) := by
  have hc1 : 0 < c + 1 := by linarith
  have hM_pos : 0 < M := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hsub : ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M =
      M ^ (c + 1) * ProbabilityTheory.beta (c + 1) (M + 1) := by
    have hcomp := intervalIntegral.integral_comp_div
      (fun u : ℝ ↦ u ^ c * (1 - u) ^ M) hM_pos.ne' (a := (0 : ℝ)) (b := M)
    rw [zero_div, div_self hM_pos.ne', smul_eq_mul] at hcomp
    have hcongr : ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M =
        M ^ c * ∫ t in (0 : ℝ)..M, (t / M) ^ c * (1 - t / M) ^ M := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hM_pos.le] at ht
      rw [Real.div_rpow ht.1 hM_pos.le, ← mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM_pos c).ne']
    have hbeta : ∫ u in (0 : ℝ)..1, u ^ ((c + 1) - 1) * (1 - u) ^ ((M + 1) - 1) =
        ProbabilityTheory.beta (c + 1) (M + 1) :=
      TauCeti.integral_rpow_mul_one_sub_rpow hc1 hM1
    simp only [add_sub_cancel_right] at hbeta
    rw [hcongr, hcomp, hbeta, ← mul_assoc, ← Real.rpow_add_one hM_pos.ne' c, add_comm c 1]
  have hI_eq : ProbabilityTheory.beta (c + 1) (M + 1) =
      M ^ (-(c + 1)) * ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M := by
    rw [hsub, ← mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hf_int_0M : IntervalIntegrable (fun t : ℝ ↦ t ^ c * (1 - t / M) ^ M) volume 0 M := by
    have h01 := IntervalIntegrable.comp_mul_right
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hc1 hM1 (u := 0) (v := 1)) (c := M⁻¹)
    rw [div_inv_eq_mul, zero_mul, div_inv_eq_mul, one_mul] at h01
    have hcongr : IntervalIntegrable (fun t : ℝ ↦ M ^ (-c) * (t ^ c * (1 - t / M) ^ M))
        volume 0 M := by
      refine h01.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hM_pos.le] at ht
      simp only [add_sub_cancel_right]
      rw [← div_eq_mul_inv, Real.div_rpow ht.1.le hM_pos.le, Real.rpow_neg hM_pos.le,
        div_eq_mul_inv]
      ring
    exact (hcongr.const_mul (M ^ c)).congr fun t _ ↦ by
      rw [← mul_assoc, ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hf_int_01 : IntervalIntegrable (fun t : ℝ ↦ t ^ c * (1 - t / M) ^ M) volume 0 1 :=
    hf_int_0M.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hM_pos.le]
      exact Set.Icc_subset_Icc_right (by linarith))
  have h_lower_piece : Real.exp (-2) / (c + 1) ≤ ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M := by
    have hpow_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-2) * t ^ c) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' hc).const_mul _
    have h01 : Real.exp (-2) / (c + 1) ≤ ∫ t in (0 : ℝ)..1, t ^ c * (1 - t / M) ^ M := by
      have hval : ∫ t in (0 : ℝ)..1, Real.exp (-2) * t ^ c = Real.exp (-2) / (c + 1) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hc), Real.one_rpow,
          Real.zero_rpow hc1.ne', sub_zero]
        ring
      rw [← hval]
      refine intervalIntegral.integral_mono_on zero_le_one hpow_int hf_int_01 fun t ht ↦ ?_
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have h1M : 0 ≤ 1 - 1 / M := sub_nonneg.mpr ((div_le_one hM_pos).mpr (by linarith))
      have hsub_le : 1 - 1 / M ≤ 1 - t / M :=
        sub_le_sub_left (div_le_div_of_nonneg_right ht1 hM_pos.le) 1
      have hpow_le : Real.exp (-2) ≤ (1 - t / M) ^ M :=
        (one_sub_div_rpow_ge_exp_neg_two hM).trans (Real.rpow_le_rpow h1M hsub_le hM_pos.le)
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg ht0 c)).trans_eq (mul_comm _ _)
    have h1M : 0 ≤ ∫ t in (1 : ℝ)..M, t ^ c * (1 - t / M) ^ M := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
      exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) c)
        (Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hM_pos).mpr ht.2)) M)
    have hf_int_1M : IntervalIntegrable (fun t : ℝ ↦ t ^ c * (1 - t / M) ^ M) volume 1 M :=
      hf_int_0M.mono_set (by
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ M), Set.uIcc_of_le hM_pos.le]
        exact Set.Icc_subset_Icc_left zero_le_one)
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_int_01 hf_int_1M]
    linarith
  have h_upper_piece : ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M ≤ Real.Gamma (c + 1) := by
    have hgam_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ c) (Set.Ioi 0) := by
      simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent hc1
    have hgam_0M : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ c) (Set.Ioc 0 M) :=
      hgam_int.mono_set Set.Ioc_subset_Ioi_self
    have hf_int_on : IntegrableOn (fun t : ℝ ↦ t ^ c * (1 - t / M) ^ M) (Set.Ioc 0 M) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mp hf_int_0M
    have h_pt : ∀ t ∈ Set.Ioc 0 M, t ^ c * (1 - t / M) ^ M ≤ Real.exp (-t) * t ^ c := by
      intro t ht
      have h1_sub : 1 - t / M ≤ Real.exp (-(t / M)) := by
        linarith [Real.add_one_le_exp (-(t / M))]
      have hpow : (1 - t / M) ^ M ≤ Real.exp (-t) := by
        calc
          (1 - t / M) ^ M ≤ (Real.exp (-(t / M))) ^ M :=
            Real.rpow_le_rpow (sub_nonneg.mpr ((div_le_one hM_pos).mpr ht.2)) h1_sub hM_pos.le
          _ = Real.exp (-(t / M) * M) := (Real.exp_mul _ _).symm
          _ = Real.exp (-t) := by congr 1; field_simp [hM_pos.ne']
      exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht.1.le c)).trans_eq (mul_comm _ _)
    have hle_0M : ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M ≤
        ∫ t in Set.Ioc 0 M, Real.exp (-t) * t ^ c := by
      rw [intervalIntegral.integral_of_le hM_pos.le]
      exact setIntegral_mono_on hf_int_on hgam_0M measurableSet_Ioc h_pt
    have hle_Ioi : ∫ t in Set.Ioc 0 M, Real.exp (-t) * t ^ c ≤
        ∫ t in Set.Ioi 0, Real.exp (-t) * t ^ c := by
      refine setIntegral_mono_set hgam_int ?_ (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun t (ht : 0 < t) ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le c)
    have hgam_eq : Real.Gamma (c + 1) = ∫ t in Set.Ioi 0, Real.exp (-t) * t ^ c := by
      have h := Real.Gamma_eq_integral hc1
      simp only [add_sub_cancel_right] at h
      exact h.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring)
    linarith [hle_0M, hle_Ioi, hgam_eq]
  rw [hI_eq]
  exact ⟨(mul_le_mul_of_nonneg_left h_lower_piece (Real.rpow_nonneg hM_pos.le _)).trans_eq'
      (mul_comm _ _),
    (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right h_upper_piece (Real.rpow_nonneg hM_pos.le _))⟩

/-- Exact degree-$n$ order asymptotic $A_p(n) = \Theta\bigl(n^{(1 - 1/p)/2}\bigr)$ as
$n \to \infty$, uniformly for every fixed $p \in [1, \infty]$. -/
theorem isTheta_tyryginConst {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (fun n : ℕ ↦ tyryginConst p n) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 - p.toReal⁻¹) / 2)) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [tyryginConst_top, ENNReal.toReal_top, inv_zero, sub_zero]
    refine ⟨IsBigO.of_bound (1 / √2) ?_, IsBigO.of_bound (√(2 * Real.exp 1)) ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_nn : 0 ≤ babenkoPichugovConst n := (babenkoPichugovConst_pos hn).le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn_nn,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.sqrt_eq_rpow]
      have hup := babenkoPichugovConst_le_sqrt_div_sqrt_two n
      linarith [show √(n : ℝ) / √2 = 1 / √2 * √(n : ℝ) by ring]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_nn : 0 ≤ babenkoPichugovConst n := (babenkoPichugovConst_pos hn).le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn_nn,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.sqrt_eq_rpow]
      have hlo := (sqrt_div_sqrt_two_exp_lt_babenkoPichugovConst hn).le
      have hmul := mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg (2 * Real.exp 1))
      rwa [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'] at hmul
  · have hp_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hp_top hp)
    let r : ℝ := p.toReal
    have hr_pos : 0 < r := hp_pos
    let c : ℝ := (r - 1) / 2
    have hc : -1 < c := by dsimp [c]; linarith
    have hc1 : c + 1 = (r + 1) / 2 := by dsimp [c]; ring
    let M : ℕ → ℝ := fun n ↦ r * (n : ℝ) - (r + 1) / 2
    have hM_large : ∀ᶠ n : ℕ in atTop, 2 ≤ M n := by
      have ht : Tendsto M atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop hr_pos).atTop_add tendsto_const_nhds
      exact ht.eventually_ge_atTop 2
    have hratio : Tendsto (fun n : ℕ ↦ M n / (n : ℝ)) atTop (nhds r) := by
      have ht : Tendsto (fun n : ℕ ↦ r + (-(r + 1) / 2) / (n : ℝ)) atTop (nhds (r + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [M]
      field_simp
      ring
    have hM_theta : (fun n : ℕ ↦ (M n) ^ (-(c + 1))) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(c + 1))) := by
      have hpow : Tendsto (fun n : ℕ ↦ (M n) ^ (-(c + 1)) / (n : ℝ) ^ (-(c + 1))) atTop
          (nhds (r ^ (-(c + 1)))) := by
        refine ((Real.continuousAt_rpow_const r (-(c + 1)) (Or.inl hr_pos.ne')).tendsto.comp
          hratio).congr' ?_
        filter_upwards [hM_large, eventually_gt_atTop 0] with n hMn hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hMn_pos : 0 < M n := by linarith
        simp only [Function.comp_apply]
        exact Real.div_rpow hMn_pos.le hn_pos.le (-(c + 1))
      exact (isTheta_of_div_tendsto_nhds_ne_zero hpow (Real.rpow_pos_of_pos hr_pos _).ne').symm
    have hbeta_theta :
        (fun n : ℕ ↦ ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2))
          =Θ[atTop] (fun n : ℕ ↦ (M n) ^ (-(c + 1))) := by
      have hc1_pos : 0 < c + 1 := by linarith
      have hC1 : 0 < Real.exp (-2) / (c + 1) := div_pos (Real.exp_pos _) hc1_pos
      refine ⟨IsBigO.of_bound (Real.Gamma (c + 1)) ?_,
        IsBigO.of_bound ((Real.exp (-2) / (c + 1))⁻¹) ?_⟩
      · filter_upwards [hM_large] with n hMn
        have hMn_pos : 0 < M n := by linarith
        have hb_pos : 0 < ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2) :=
          ProbabilityTheory.beta_pos (by dsimp [M] at hMn; linarith) (by positivity)
        have hb_eq : ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2) =
            ProbabilityTheory.beta (c + 1) (M n + 1) := by
          rw [ProbabilityTheory.beta_comm, hc1]
          congr 1; dsimp [M]; ring
        have hup := (beta_bounds_for_large hc hMn).2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb_pos,
          abs_of_pos (Real.rpow_pos_of_pos hMn_pos _), hb_eq]
        exact hup
      · filter_upwards [hM_large] with n hMn
        have hMn_pos : 0 < M n := by linarith
        have hb_pos : 0 < ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2) :=
          ProbabilityTheory.beta_pos (by dsimp [M] at hMn; linarith) (by positivity)
        have hb_eq : ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2) =
            ProbabilityTheory.beta (c + 1) (M n + 1) := by
          rw [ProbabilityTheory.beta_comm, hc1]
          congr 1; dsimp [M]; ring
        have hlow := (beta_bounds_for_large hc hMn).1
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb_pos,
          abs_of_pos (Real.rpow_pos_of_pos hMn_pos _), hb_eq]
        exact (le_inv_mul_iff₀ hC1).mpr (by simpa [mul_comm] using hlow)
    have hbeta_n :
        (fun n : ℕ ↦ ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2))
          =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(c + 1))) := hbeta_theta.trans hM_theta
    have hbeta_rpow :
        (fun n : ℕ ↦
          (ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2)) ^ (1 / r))
          =Θ[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ (-(c + 1))) ^ (1 / r)) := by
      refine hbeta_n.rpow ?_ (Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
      filter_upwards [hM_large] with n hMn
      exact (ProbabilityTheory.beta_pos (by dsimp [M] at hMn; linarith) (by positivity)).le
    have hmul_id : IsTheta atTop
        (fun n : ℕ ↦ (n : ℝ) *
          (ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2)) ^ (1 / r))
        (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-(c + 1))) ^ (1 / r)) :=
      (isTheta_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul hbeta_rpow
    have htyr_eq : (fun n : ℕ ↦ tyryginConst p n) =ᶠ[atTop]
        (fun n : ℕ ↦ (n : ℝ) *
          (ProbabilityTheory.beta (((2 * (n : ℝ) - 1) * r + 1) / 2) ((r + 1) / 2)) ^ (1 / r)) :=
      Eventually.of_forall fun n ↦ by simp [tyryginConst_def, hp_top, r]
    have hrhs_eq : (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-(c + 1))) ^ (1 / r)) =ᶠ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 - r⁻¹) / 2)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← Real.rpow_mul hn_pos.le]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp [c]
      field_simp [hr_pos.ne']
      ring
    exact htyr_eq.trans_isTheta (hmul_id.trans_eventuallyEq hrhs_eq)

end Polynomial
