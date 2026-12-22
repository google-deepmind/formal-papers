/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DiscreteDysonStep

/-!
# Discrete Dyson Edge Relaxation via Rayleigh–Schrödinger Perturbation and Moser Iteration

Establishes quantitative edge relaxation for the discrete-time coupled Ornstein–Uhlenbeck (OU)
matrix flow approximating Dyson Brownian motion at the soft spectral edge, connecting the
single-step Rayleigh–Schrödinger, level-repulsion, and universal edge Nash estimates from
`DiscreteDysonStep`, `DysonCoupling`, `DysonStepBounds`, and `DysonMoser`.

## Main results

- `PaperLib.Probability.RandomMatrixUniversality.coupledOU_step_moment_le`: single-step coupled
  OU moment inequality with two-regime Nash–Riccati dissipation and `O(h^(1 + η))` discretization
  error for every exponent `η ∈ (0, 1/10)`.
- `PaperLib.Probability.RandomMatrixUniversality.moser_subinterval_riccati_bound`: general
  `K`-stage Moser subinterval Riccati contraction for arbitrary stage count `K ≥ 1`, moment
  exponent `s ≥ 1`, bad-event floor `E_bad ≥ 0`, and horizon `0 < T ≤ K`.
- `PaperLib.Probability.RandomMatrixUniversality.moser_dyadic_affine_chain`: general `K`-stage
  dyadic affine Moser chaining inequality yielding the `2^(K + 2)`-th root estimate with
  exponents `-(1/2 - 1/2^(K + 1))` and `-3(1/2 - 1/2^(K + 1))`.
- `PaperLib.Probability.RandomMatrixUniversality.coupledOU_markov_cdf_bound`: general `(q, s)`
  Markov-to-CDF two-sided comparison at time `T > 0` with error `B^(1 / (2 * q * s)) / η`.
- `PaperLib.Probability.RandomMatrixUniversality.discrete_dyson_edge_relaxation`: five-stage
  (`K = 5`, `2^(K + 2) = 128`, `256`-th moment) instantiation giving two-sided edge CDF
  comparison between the OU-evolved Gaussian ensemble at time `T ≤ 1` and GOE with explicit
  `O(N^(-1/2 + 1/64) T^(-3/2 + 3/64) L₂ + dysonBadErrTerm)` error.

## References

- P. Bourgade, L. Erdős, H.-T. Yau, *Edge Universality of Beta Ensembles*,
  Commun. Math. Phys. 332 (2014), 261–353, doi:10.1007/s00220-014-2120-z.
- L. Erdős, H.-T. Yau, *Gap universality of generalized Wigner and β-ensembles*,
  J. Eur. Math. Soc. 17 (2015), 1927–2036, doi:10.4171/jems/548.
- B. Landon, H.-T. Yau, *Convergence of Local Statistics of Dyson Brownian Motion*,
  Commun. Math. Phys. 355 (2017), 949–1000, doi:10.1007/s00220-017-2955-1.
- J. Moser, *A Harnack inequality for parabolic differential equations*,
  Commun. Pure Appl. Math. 17 (1964), 101–134, doi:10.1002/cpa.3160170106.
-/

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace PaperLib.Probability.RandomMatrixUniversality

/-! ### 1. Private Analytic, Step-Error, and Sub-Polynomial Helpers -/

private lemma pow_add_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ {s : ℕ}, 1 ≤ s → a ^ s + b ^ s ≤ (a + b) ^ s
  | 0, hs => by omega
  | 1, _ => by simp
  | s + 2, _ => by
    have ih := pow_add_pow_le_add_pow ha hb (s := s + 1) (by omega)
    have h1 : a ^ (s + 2) + b ^ (s + 2) ≤ (a + b) * (a ^ (s + 1) + b ^ (s + 1)) := by
      have : 0 ≤ a * b ^ (s + 1) + b * a ^ (s + 1) := by positivity
      calc a ^ (s + 2) + b ^ (s + 2) = a * a ^ (s + 1) + b * b ^ (s + 1) := by ring
        _ ≤ a * a ^ (s + 1) + b * b ^ (s + 1) + (a * b ^ (s + 1) + b * a ^ (s + 1)) := by linarith
        _ = (a + b) * (a ^ (s + 1) + b ^ (s + 1)) := by ring
    exact h1.trans
      ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq (pow_succ' (a + b) _).symm)

private lemma rpow_inv_nat_add_le {p : ℕ} (hp : 1 ≤ p) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ (1 / (p : ℝ)) ≤ u ^ (1 / (p : ℝ)) + v ^ (1 / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have ha := Real.rpow_nonneg hu (1 / (p : ℝ))
  have hb := Real.rpow_nonneg hv (1 / (p : ℝ))
  have hp_le : u + v ≤ (u ^ (1 / (p : ℝ)) + v ^ (1 / (p : ℝ))) ^ p := by
    have h := pow_add_pow_le_add_pow ha hb hp
    have hu1 : (u ^ (1 / (p : ℝ))) ^ p = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hv1 : (v ^ (1 / (p : ℝ))) ^ p = v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rwa [hu1, hv1] at h
  calc (u + v) ^ (1 / (p : ℝ))
      ≤ ((u ^ (1 / (p : ℝ)) + v ^ (1 / (p : ℝ))) ^ p) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (add_nonneg hu hv) hp_le (by positivity)
    _ = u ^ (1 / (p : ℝ)) + v ^ (1 / (p : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ha hb),
          mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma log_inv_add_two_le_rpow {h ε : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε) :
    Real.log (1 / h) + 2 ≤ (1 / ε + 2) * h ^ (-ε) := by
  have hx : 0 < 1 / h := div_pos zero_lt_one hh0
  have hlog : Real.log (1 / h) ≤ (1 / ε) * (1 / h) ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
    rw [Real.log_rpow hx] at h1
    have h2 : Real.log (1 / h) ≤ ((1 / h) ^ ε - 1) / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 : ((1 / h) ^ ε - 1) / ε ≤ (1 / ε) * (1 / h) ^ ε := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hε.le
    exact h2.trans h3
  have h1 : 1 ≤ (1 / h) ^ ε := Real.one_le_rpow ((one_le_div hh0).mpr hh1) hε.le
  have heq : h ^ (-ε) = (1 / h) ^ ε := by
    rw [one_div, Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le]
  rw [heq]; linarith

private lemma integral_abs_le_rpow_inv_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (hp : 1 ≤ p) {f : Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : Integrable (fun ω ↦ |f ω|) μ) (hfp : Integrable (fun ω ↦ |f ω| ^ p) μ)
    (hbd : ∫ ω, |f ω| ^ p ∂μ ≤ B) : ∫ ω, |f ω| ∂μ ≤ B ^ (1 / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  let t : ℝ := B ^ (1 / (p : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hB _
  have hw1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hw2 : (0 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := div_nonneg (by linarith) hp0.le
  have hsum : 1 / (p : ℝ) + ((p : ℝ) - 1) / (p : ℝ) = 1 := by field_simp [hp0.ne']; ring
  have hpt (ω : Ω) :
      |f ω| ≤ (1 / (p : ℝ)) * (|f ω| ^ p / t ^ (p - 1)) + (((p : ℝ) - 1) / (p : ℝ)) * t := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (show 0 ≤ |f ω| ^ p / t ^ (p - 1) by positivity) ht.le hsum
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    have hid : (|f ω| ^ p / t ^ (p - 1)) ^ (1 / (p : ℝ)) * t ^ (((p : ℝ) - 1) / (p : ℝ)) =
        |f ω| := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast |f ω|,
        ← Real.rpow_natCast t, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul ht.le,
        mul_one_div_cancel hp0.ne', Real.rpow_one, hcast, mul_one_div,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
    rwa [hid] at hgm
  have hle := integral_mono hf (((hfp.div_const _).const_mul _).add (integrable_const _)) hpt
  have hadd := integral_add ((hfp.div_const (t ^ (p - 1))).const_mul (1 / (p : ℝ)))
    (integrable_const ((((p : ℝ) - 1) / (p : ℝ)) * t) (μ := μ))
  rw [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at hadd
  have hle' := hle.trans_eq hadd
  have hBt : B / t ^ (p - 1) = t := by
    have htp : t ^ p = B := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hpow : t ^ p = t ^ (p - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    rw [← htp, hpow, mul_div_cancel_left₀ _ (pow_ne_zero (p - 1) ht.ne')]
  have hdiv := div_le_div_of_nonneg_right hbd (by positivity : (0 : ℝ) ≤ t ^ (p - 1))
  rw [hBt] at hdiv
  calc ∫ ω, |f ω| ∂μ
      ≤ (1 / (p : ℝ)) * ((∫ ω, |f ω| ^ p ∂μ) / t ^ (p - 1)) + (((p : ℝ) - 1) / (p : ℝ)) * t := hle'
    _ ≤ (1 / (p : ℝ)) * t + (((p : ℝ) - 1) / (p : ℝ)) * t := by gcongr
    _ = (1 / (p : ℝ) + ((p : ℝ) - 1) / (p : ℝ)) * t := by ring
    _ = t := by rw [hsum, one_mul]

private lemma step_error_algebra_le {N s : ℕ} (hN1 : 1 ≤ N) (hs64 : s ≤ 64)
    {h R K_R M_4 M_256 C_rep p_tail θ η ρ_R : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hR1 : 1 ≤ R) (hKR : 0 < K_R)
    (hM256 : 0 ≤ M_256) (hCrep : 0 ≤ C_rep) (hpt_nn : 0 ≤ p_tail)
    (hη0 : 0 < η) (hρR : 0 ≤ ρ_R)
    (hη_rs : η ≤ 1 - 3 * θ - 131 * ρ_R)
    (hη_rep : η ≤ 2 * θ - 1 / 2 - 128 * ρ_R)
    (hR_le : R ≤ K_R * h ^ (-ρ_R))
    (hp_tail_le : p_tail ≤ 2 * (N : ℝ) ^ 2 * h ^ (32 : ℕ))
    (hsqrt_pt : Real.sqrt p_tail ≤ 2 * (N : ℝ) * h ^ (16 : ℕ)) :
    let δ := h ^ θ
    let C₁ := 128 * (N : ℝ) ^ 64 * (2 * K_R) ^ 128 * (1 / 4 + (N : ℝ) ^ 2) +
      128 * (N : ℝ) ^ 64 * (2 * K_R) ^ 127 * (2 + 8 * Real.sqrt M_4 * (N : ℝ) + 80 * K_R ^ 4) +
      2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ 64 * (2 * K_R) ^ 126 * (64 * K_R ^ 4) +
      128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ 64 * K_R ^ 128 * (2 * C_rep) +
      Real.sqrt (2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256) * Real.sqrt 3 * (2 * (N : ℝ))
    h * (128 * (N : ℝ) ^ s * (2 * R) ^ 128 * (h / 4 + p_tail / 2) +
        128 * (N : ℝ) ^ s * (2 * R) ^ 127 *
          (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ + 80 * h * R ^ 4 / δ ^ 3) +
        2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2)) +
      (128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ s * R ^ 128 * Real.sqrt h * (2 * C_rep * δ ^ 2) +
        Real.sqrt (2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256) * Real.sqrt (3 * p_tail)) ≤
      h * (C₁ * h ^ η) := by
  intro δ C₁
  have hNs : (N : ℝ) ^ s ≤ (N : ℝ) ^ 64 := pow_le_pow_right₀ (by exact_mod_cast hN1) hs64
  have hN2s : (N : ℝ) ^ (2 * s) ≤ (N : ℝ) ^ 128 :=
    pow_le_pow_right₀ (by exact_mod_cast hN1) (by omega)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hh0 _
  have hR_term (n : ℕ) (e : ℝ) (he : η ≤ e - (n : ℝ) * ρ_R) :
      R ^ n * h ^ e ≤ K_R ^ n * h ^ η := by
    have hRn : R ^ n ≤ K_R ^ n * h ^ (-(n : ℝ) * ρ_R) := by
      calc R ^ n ≤ (K_R * h ^ (-ρ_R)) ^ n := pow_le_pow_left₀ (by linarith) hR_le n
        _ = K_R ^ n * (h ^ (-ρ_R)) ^ n := mul_pow _ _ _
        _ = K_R ^ n * h ^ (-(n : ℝ) * ρ_R) := by
            rw [← Real.rpow_natCast (h ^ _), ← Real.rpow_mul hh0.le]; congr 2; ring
    calc R ^ n * h ^ e ≤ (K_R ^ n * h ^ (-(n : ℝ) * ρ_R)) * h ^ e :=
          mul_le_mul_of_nonneg_right hRn (by positivity)
      _ = K_R ^ n * h ^ (e - (n : ℝ) * ρ_R) := by
          rw [mul_assoc, ← Real.rpow_add hh0]; congr 2; ring
      _ ≤ K_R ^ n * h ^ η :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh0 hh1 he) (by positivity)
  have hδ_pow (k : ℕ) : δ ^ k = h ^ ((k : ℝ) * θ) := by
    dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; congr 1; ring
  have hdiv_δ (k : ℕ) : h / δ ^ k = h ^ (1 - (k : ℝ) * θ) := by
    rw [hδ_pow, Real.rpow_sub hh0, Real.rpow_one]
  have ht1 : (2 * R) ^ 128 * (h / 4 + p_tail / 2) ≤
      (2 * K_R) ^ 128 * (1 / 4 + (N : ℝ) ^ 2) * h ^ η := by
    have h32 : h ^ (32 : ℕ) ≤ h :=
      (pow_le_pow_of_le_one hh0.le hh1 (by norm_num : 1 ≤ 32)).trans_eq (pow_one h)
    have hp1 : h / 4 + p_tail / 2 ≤ (1 / 4 + (N : ℝ) ^ 2) * h := by nlinarith [hp_tail_le, h32]
    calc (2 * R) ^ 128 * (h / 4 + p_tail / 2)
        ≤ (2 : ℝ) ^ 128 * R ^ 128 * ((1 / 4 + (N : ℝ) ^ 2) * h ^ (1 : ℝ)) := by
          rw [mul_pow, Real.rpow_one]; exact mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = (2 : ℝ) ^ 128 * (1 / 4 + (N : ℝ) ^ 2) * (R ^ 128 * h ^ (1 : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 128 * (1 / 4 + (N : ℝ) ^ 2) * (K_R ^ 128 * h ^ η) :=
          mul_le_mul_of_nonneg_left (hR_term 128 1 (by push_cast; linarith)) (by positivity)
      _ = (2 * K_R) ^ 128 * (1 / 4 + (N : ℝ) ^ 2) * h ^ η := by rw [mul_pow]; ring
  have ht2 : (2 * R) ^ 127 * (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ +
        80 * h * R ^ 4 / δ ^ 3) ≤
      (2 * K_R) ^ 127 * (2 + 8 * Real.sqrt M_4 * (N : ℝ) + 80 * K_R ^ 4) * h ^ η := by
    have ha1 : R ^ 127 * (h / δ) ≤ K_R ^ 127 * h ^ η := by
      have hd1 : h / δ = h ^ (1 - θ) := by simpa using hdiv_δ 1
      rw [hd1]; exact hR_term 127 (1 - θ) (by push_cast; linarith)
    have ha2 : R ^ 127 * (Real.sqrt p_tail / δ) ≤ 2 * (N : ℝ) * K_R ^ 127 * h ^ η := by
      have h16 : h ^ (16 : ℕ) / δ = h ^ (16 - θ) := by
        dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_sub hh0]; norm_num
      calc R ^ 127 * (Real.sqrt p_tail / δ)
          ≤ R ^ 127 * (2 * (N : ℝ) * h ^ (16 : ℕ) / δ) := by gcongr
        _ = 2 * (N : ℝ) * (R ^ 127 * h ^ (16 - θ)) := by rw [mul_div_assoc, h16]; ring
        _ ≤ 2 * (N : ℝ) * (K_R ^ 127 * h ^ η) :=
            mul_le_mul_of_nonneg_left
              (hR_term 127 (16 - θ) (by push_cast; linarith)) (by positivity)
        _ = _ := by ring
    have ha3 : R ^ 131 * (h / δ ^ 3) ≤ K_R ^ 131 * h ^ η := by
      rw [hdiv_δ 3]; exact hR_term 131 (1 - 3 * θ) (by push_cast; linarith)
    calc (2 * R) ^ 127 * (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ +
            80 * h * R ^ 4 / δ ^ 3)
        = (2 : ℝ) ^ 127 * (2 * (R ^ 127 * (h / δ)) +
            4 * Real.sqrt M_4 * (R ^ 127 * (Real.sqrt p_tail / δ)) +
            80 * (R ^ 131 * (h / δ ^ 3))) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ 127 * (2 * (K_R ^ 127 * h ^ η) +
            4 * Real.sqrt M_4 * (2 * (N : ℝ) * K_R ^ 127 * h ^ η) +
            80 * (K_R ^ 131 * h ^ η)) := by gcongr
      _ = (2 * K_R) ^ 127 * (2 + 8 * Real.sqrt M_4 * (N : ℝ) + 80 * K_R ^ 4) * h ^ η := by
          rw [mul_pow]; ring
  have ht3 : (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2) ≤
      (2 * K_R) ^ 126 * (64 * K_R ^ 4) * h ^ η := by
    calc (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2)
        = (2 : ℝ) ^ 126 * 64 * (R ^ 130 * (h / δ ^ 2)) := by rw [mul_pow]; ring
      _ = (2 : ℝ) ^ 126 * 64 * (R ^ 130 * h ^ (1 - 2 * θ)) := by rw [hdiv_δ 2]; norm_num
      _ ≤ (2 : ℝ) ^ 126 * 64 * (K_R ^ 130 * h ^ η) :=
          mul_le_mul_of_nonneg_left
            (hR_term 130 (1 - 2 * θ) (by push_cast; linarith)) (by positivity)
      _ = (2 * K_R) ^ 126 * (64 * K_R ^ 4) * h ^ η := by rw [mul_pow]; ring
  have ht4 : R ^ 128 * Real.sqrt h * δ ^ 2 ≤ h * (K_R ^ 128 * h ^ η) := by
    have hre : Real.sqrt h * δ ^ 2 = h * h ^ (2 * θ - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, hδ_pow 2, ← Real.rpow_add hh0,
        show h * h ^ (2 * θ - 1 / 2) = h ^ (1 : ℝ) * h ^ (2 * θ - 1 / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hh0]
      congr 1; push_cast; ring
    calc R ^ 128 * Real.sqrt h * δ ^ 2 = h * (R ^ 128 * h ^ (2 * θ - 1 / 2)) := by
          rw [mul_assoc, hre]; ring
      _ ≤ h * (K_R ^ 128 * h ^ η) :=
          mul_le_mul_of_nonneg_left (hR_term 128 (2 * θ - 1 / 2) (by push_cast; linarith)) hh0.le
  have ht5 : Real.sqrt (3 * p_tail) ≤ h * (Real.sqrt 3 * (2 * (N : ℝ)) * h ^ η) := by
    have h15 : h ^ (16 : ℕ) ≤ h * h ^ η := by
      rw [show h ^ (16 : ℕ) = h * h ^ (15 : ℕ) by ring, ← Real.rpow_natCast h 15]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by push_cast; linarith)) hh0.le
    calc Real.sqrt (3 * p_tail) = Real.sqrt 3 * Real.sqrt p_tail := Real.sqrt_mul (by norm_num) _
      _ ≤ Real.sqrt 3 * (2 * (N : ℝ) * h ^ (16 : ℕ)) :=
          mul_le_mul_of_nonneg_left hsqrt_pt (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 3 * (2 * (N : ℝ) * (h * h ^ η)) := by gcongr
      _ = _ := by ring
  have hsq_mono : Real.sqrt (2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256) ≤
      Real.sqrt (2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256) := Real.sqrt_le_sqrt (by gcongr)
  have hp1 : 128 * (N : ℝ) ^ s * (2 * R) ^ 128 * (h / 4 + p_tail / 2) ≤
      128 * (N : ℝ) ^ 64 * (2 * K_R) ^ 128 * (1 / 4 + (N : ℝ) ^ 2) * h ^ η := by
    nlinarith [mul_le_mul hNs ht1 (by positivity) (by positivity)]
  have hp2 : 128 * (N : ℝ) ^ s * (2 * R) ^ 127 *
        (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ + 80 * h * R ^ 4 / δ ^ 3) ≤
      128 * (N : ℝ) ^ 64 * (2 * K_R) ^ 127 *
        (2 + 8 * Real.sqrt M_4 * (N : ℝ) + 80 * K_R ^ 4) * h ^ η := by
    nlinarith [mul_le_mul hNs ht2 (by positivity) (by positivity)]
  have hp3 : 2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2) ≤
      2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ 64 * (2 * K_R) ^ 126 * (64 * K_R ^ 4) * h ^ η := by
    nlinarith [mul_le_mul hNs ht3 (by positivity) (by positivity)]
  have hp4 : 128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ s * R ^ 128 * Real.sqrt h * (2 * C_rep * δ ^ 2) ≤
      h * (128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ 64 * K_R ^ 128 * (2 * C_rep) * h ^ η) := by
    have h4 := mul_le_mul hNs ht4 (by positivity) (by positivity)
    have h4' := mul_le_mul_of_nonneg_left h4
      (show 0 ≤ 128 * (4 : ℝ) ^ 128 * (2 * C_rep) by positivity)
    linarith
  have hp5 : Real.sqrt (2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256) * Real.sqrt (3 * p_tail) ≤
      h * (Real.sqrt (2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256) *
        Real.sqrt 3 * (2 * (N : ℝ)) * h ^ η) := by
    have h5 := mul_le_mul hsq_mono ht5 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have h123 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp1 hp2) hp3) hh0.le
  exact (add_le_add h123 (add_le_add hp4 hp5)).trans_eq (by dsimp only [C₁]; ring)


private lemma coupledOU_dirichlet_nonneg {N M q s k : ℕ} (hq : 1 ≤ q)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {T δ : ℝ} (hδ0 : 0 < δ)
    {E : Set (CoupledOUSpace N M)} (hE_m : MeasurableSet E)
    (hE_gap : ∀ ω ∈ E,
      (∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → δ ≤ |realSortedEigenvalues (coupledOUH T M k ω) i₁ -
        realSortedEigenvalues (coupledOUH T M k ω) i₂|) ∧
      (∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i₁ -
        realSortedEigenvalues (coupledOUW T M k ω) i₂|)) :
    0 ≤ ∫ ω in E,
      (let lam := realSortedEigenvalues (coupledOUH T M k ω)
       let mu := realSortedEigenvalues (coupledOUW T M k ω)
       let w := fun i ↦ lam i - mu i
       (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
         (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) * dysonDirichletForm N lam mu (fun i ↦ w i ^ q))
      ∂coupledOUMeasure S₀ M :=
  setIntegral_nonneg hE_m fun ω hω ↦ by
    have hstrictH : StrictAnti (realSortedEigenvalues (coupledOUH T M k ω)) :=
      fun i₁ i₂ hij ↦ lt_of_le_of_ne (realSortedEigenvalues_antitone _ hij.le) fun heq ↦ by
        have hg := (hE_gap ω hω).1 i₁ i₂ hij.ne; rw [← heq, sub_self, abs_zero] at hg
        linarith only [hδ0, hg]
    have hstrictW : StrictAnti (realSortedEigenvalues (coupledOUW T M k ω)) :=
      fun i₁ i₂ hij ↦ lt_of_le_of_ne (realSortedEigenvalues_antitone _ hij.le) fun heq ↦ by
        have hg := (hE_gap ω hω).2 i₁ i₂ hij.ne; rw [← heq, sub_self, abs_zero] at hg
        linarith only [hδ0, hg]
    have hdir : 0 ≤ dysonDirichletForm N (realSortedEigenvalues (coupledOUH T M k ω))
        (realSortedEigenvalues (coupledOUW T M k ω))
        (fun i ↦ (realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) i) ^ q) := by
      rw [dysonDirichletForm_def]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i₁ _ ↦
        Finset.sum_nonneg fun i₂ hi₂ ↦ div_nonneg (sq_nonneg _) ?_)
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi₂).symm with hlt' | hgt'
      · exact (mul_pos (sub_pos.mpr (hstrictH hlt')) (sub_pos.mpr (hstrictW hlt'))).le
      · exact (mul_pos_of_neg_of_neg (sub_neg.mpr (hstrictH hgt'))
          (sub_neg.mpr (hstrictW hgt'))).le
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    have hSq : 0 ≤ ∑ i : Fin N, (realSortedEigenvalues (coupledOUH T M k ω) i -
        realSortedEigenvalues (coupledOUW T M k ω) i) ^ (2 * q) :=
      Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith only [hq1]))
      (by positivity)) (pow_nonneg hSq _)) hdir

private lemma coupledOU_step_error_bound {N : ℕ} (hN : 2 ≤ N)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS₀ : ∀ i j : Fin N, a ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T M_256 θ η : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hM256 : 0 ≤ M_256)
    (hθ_lo : (1 : ℝ) / 4 < θ) (hθ_hi : 3 * θ < 1)
    (hη0 : 0 < η) (hη_rs : η < 1 - 3 * θ) (hη_rep : η < 2 * θ - 1 / 2)
    (hMomH : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256
        ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ M_256)
    (hMomW : ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N ≤ M_256) :
    ∃ h₀ > 0, ∃ C_err > 0, ∀ M : ℕ, 1 ≤ M → T / (M : ℝ) ≤ h₀ →
      ∀ q s : ℕ, 1 ≤ q → 1 ≤ s → 2 * q * s = 128 → ∀ k : ℕ, k < M →
        let h := T / (M : ℝ); let μ := coupledOUMeasure S₀ M
        let δ := h ^ θ
        let R := max 1 (8 * (N : ℝ) * Real.sqrt (max b (2 / (N : ℝ)))) *
          Real.sqrt (Real.log (1 / h) + 2)
        let E_state : Set (CoupledOUSpace N M) :=
          {ω | ‖coupledOUH T M k ω‖ ≤ R ∧ ‖coupledOUW T M k ω‖ ≤ R ∧
            (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUH T M k ω) i -
              realSortedEigenvalues (coupledOUH T M k ω) j|) ∧
            (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i -
              realSortedEigenvalues (coupledOUW T M k ω) j|)}
        let D_k : CoupledOUSpace N M → ℝ := fun ω ↦
          let lam := realSortedEigenvalues (coupledOUH T M k ω)
          let mu := realSortedEigenvalues (coupledOUW T M k ω)
          let w := fun i ↦ lam i - mu i
          (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
            (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) * dysonDirichletForm N lam mu (fun i ↦ w i ^ q)
        0 < δ ∧ 1 ≤ R ∧ MeasurableSet E_state ∧ IntegrableOn D_k E_state μ ∧
        (∫ ω, dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
            realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) ∂μ ≤
          ∫ ω, dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i) ∂μ -
          h * ∫ ω in E_state, D_k ω ∂μ + h * (C_err * h ^ η)) ∧
        (∫ ω, dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
            realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) ∂μ ≤
          ∫ ω, dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i) ∂μ + h * (C_err * h ^ η)) ∧
        (∫ ω in E_stateᶜ, dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i) ∂μ ≤ C_err * h ^ η) := by
  have hN1 : 1 ≤ N := by omega
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hS₀_nn : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b := fun i j ↦
    ⟨ha.le.trans (hS₀ i j).1, (hS₀ i j).2⟩
  obtain ⟨M_4, hM4_pos, ⟨_, hM4⟩, _⟩ := coupledOU_l2_opNorm_moments (N := N) 4 hb hS₀_nn
  obtain ⟨C_H, hCH, hrepH⟩ := coupledOUH_level_repulsion hN1 ha hab hS₀
  obtain ⟨C_W, hCW, hrepW⟩ := coupledOUW_level_repulsion hN1 S₀
  let C_rep : ℝ := max C_H C_W
  have hC_rep : 0 < C_rep := lt_of_lt_of_le hCH (le_max_left _ _)
  let gap : ℝ := min (1 - 3 * θ - η) (2 * θ - 1 / 2 - η)
  have hgap : 0 < gap := lt_min (by linarith only [hη_rs]) (by linarith only [hη_rep])
  let ρ_R : ℝ := gap / 264
  have hρR : 0 < ρ_R := by dsimp only [ρ_R]; positivity
  have hη_rs' : η ≤ 1 - 3 * θ - 131 * ρ_R := by
    have : gap ≤ 1 - 3 * θ - η := min_le_left _ _
    dsimp only [ρ_R]; linarith only [this, hgap]
  have hη_rep' : η ≤ 2 * θ - 1 / 2 - 128 * ρ_R := by
    have : gap ≤ 2 * θ - 1 / 2 - η := min_le_right _ _
    dsimp only [ρ_R]; linarith only [this, hgap]
  let R₀ : ℝ := max 1 (8 * (N : ℝ) * Real.sqrt (max b (2 / (N : ℝ))))
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  let K_R : ℝ := Real.sqrt (1 / (2 * ρ_R) + 2) * R₀
  have hKR1 : 1 ≤ K_R := by
    have hsq1 : 1 ≤ Real.sqrt (1 / (2 * ρ_R) + 2) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      linarith only [show (0 : ℝ) < 1 / (2 * ρ_R) by positivity]
    exact one_le_mul_of_one_le_of_one_le hsq1 hR₀1
  let h₀ : ℝ := min 1 ((1 / (16 * K_R)) ^ (1 / η))
  have hh₀ : 0 < h₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  let C₁ : ℝ := 128 * (N : ℝ) ^ 64 * (2 * K_R) ^ 128 * (1 / 4 + (N : ℝ) ^ 2) +
    128 * (N : ℝ) ^ 64 * (2 * K_R) ^ 127 * (2 + 8 * Real.sqrt M_4 * (N : ℝ) + 80 * K_R ^ 4) +
    2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ 64 * (2 * K_R) ^ 126 * (64 * K_R ^ 4) +
    128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ 64 * K_R ^ 128 * (2 * C_rep) +
    Real.sqrt (2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256) * Real.sqrt 3 * (2 * (N : ℝ))
  let C₂ : ℝ := Real.sqrt (2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256) *
    Real.sqrt (4 * (N : ℝ) ^ 2 + 2 * C_rep)
  let C_err : ℝ := max 1 (max C₁ C₂)
  refine ⟨h₀, hh₀, C_err, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro M hM hh_le q s hq hs hqs k hk h μ δ R E_state D_k
  have hh0 : 0 < h := div_pos hT0 (Nat.cast_pos.mpr hM)
  have hh1 : h ≤ 1 := hh_le.trans (min_le_left _ _)
  have hθ0 : 0 < θ := by linarith only [hθ_lo]
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hh0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hh0.le hh1 hθ0.le
  have hlog_ge2 : 2 ≤ Real.log (1 / h) + 2 := by
    linarith only [Real.log_nonneg ((one_le_div hh0).mpr hh1)]
  have hR1 : 1 ≤ R := by
    have hsq1 : 1 ≤ Real.sqrt (Real.log (1 / h) + 2) := by
      rw [Real.le_sqrt zero_le_one (by linarith only [hlog_ge2])]; linarith only [hlog_ge2]
    exact one_le_mul_of_one_le_of_one_le hR₀1 hsq1
  have hR_le : R ≤ K_R * h ^ (-ρ_R) := by
    have hlog := log_inv_add_two_le_rpow hh0 hh1 (show 0 < 2 * ρ_R by positivity)
    have hsq : Real.sqrt (Real.log (1 / h) + 2) ≤
        Real.sqrt (1 / (2 * ρ_R) + 2) * h ^ (-ρ_R) := by
      calc Real.sqrt (Real.log (1 / h) + 2)
          ≤ Real.sqrt ((1 / (2 * ρ_R) + 2) * h ^ (-(2 * ρ_R))) := Real.sqrt_le_sqrt hlog
        _ = Real.sqrt (1 / (2 * ρ_R) + 2) * Real.sqrt (h ^ (-(2 * ρ_R))) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (1 / (2 * ρ_R) + 2) * h ^ (-ρ_R) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh0.le]; congr 1; ring
    dsimp only [R, K_R]
    exact (mul_le_mul_of_nonneg_left hsq (by linarith only [hR₀1])).trans_eq (by ring)
  have hstep_small : 2 * Real.sqrt h * R ≤ δ / 8 := by
    have h1 : h ^ η ≤ 1 / (16 * K_R) := by
      calc h ^ η ≤ ((1 / (16 * K_R)) ^ (1 / η)) ^ η :=
            Real.rpow_le_rpow hh0.le (hh_le.trans (min_le_right _ _)) hη0.le
        _ = 1 / (16 * K_R) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one]
    have h2 : h ^ ((1 : ℝ) / 2 - θ - ρ_R) ≤ h ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith only [hη_rs', hθ_lo, hρR])
    have h3 : 16 * K_R * h ^ ((1 : ℝ) / 2 - θ - ρ_R) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)).trans_eq
        (mul_one_div_cancel (by positivity))
    calc 2 * Real.sqrt h * R ≤ 2 * Real.sqrt h * (K_R * h ^ (-ρ_R)) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = (16 * K_R * h ^ ((1 : ℝ) / 2 - θ - ρ_R)) * (δ / 8) := by
          dsimp only [δ]; rw [Real.sqrt_eq_rpow]
          have hpow : h ^ ((1 : ℝ) / 2 - θ - ρ_R) * h ^ θ = h ^ ((1 : ℝ) / 2) * h ^ (-ρ_R) := by
            rw [← Real.rpow_add hh0, ← Real.rpow_add hh0]; congr 1; ring
          rw [show 2 * h ^ ((1 : ℝ) / 2) * (K_R * h ^ (-ρ_R)) =
              16 * K_R * (h ^ ((1 : ℝ) / 2) * h ^ (-ρ_R)) / 8 by ring, ← hpow]; ring
      _ ≤ 1 * (δ / 8) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = δ / 8 := one_mul _
  let p_tail : ℝ := 2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ))))
  have hp_tail_le : p_tail ≤ 2 * (N : ℝ) ^ 2 * h ^ (32 : ℕ) := by
    have hden_pos : 0 < 2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ)) := by
      have : 0 < max b (2 / (N : ℝ)) := lt_of_lt_of_le hb (le_max_left _ _); positivity
    have hR₀_sq : 64 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ)) ≤ R₀ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (le_max_right 1 _ : _ ≤ R₀) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_trans hb.le (le_max_left _ _))] at h1
      linarith only [h1]
    have hexp_ge : 32 * Real.log (1 / h) ≤ R ^ 2 / (2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ))) := by
      rw [le_div_iff₀ hden_pos, show R ^ 2 = R₀ ^ 2 * (Real.log (1 / h) + 2) by
        dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by linarith only [hlog_ge2])]]
      have hlog_nn : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((one_le_div hh0).mpr hh1)
      nlinarith only [sq_nonneg R₀, hR₀_sq, hlog_nn]
    have hexp_le : Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ)))) ≤ h ^ (32 : ℕ) := by
      calc Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ))))
          = Real.exp (-(R ^ 2 / (2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ))))) := by rw [neg_div]
        _ ≤ Real.exp (-(32 * Real.log (1 / h))) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
        _ = (Real.exp (Real.log ((1 / h) ^ (32 : ℕ))))⁻¹ := by
            rw [Real.exp_neg, Real.log_pow]; norm_num
        _ = h ^ (32 : ℕ) := by
            rw [Real.exp_log (by positivity), one_div, inv_pow, inv_inv]
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hsqrt_pt : Real.sqrt p_tail ≤ 2 * (N : ℝ) * h ^ (16 : ℕ) := by
    calc Real.sqrt p_tail ≤ Real.sqrt (2 * (N : ℝ) ^ 2 * h ^ (32 : ℕ)) :=
          Real.sqrt_le_sqrt hp_tail_le
      _ ≤ Real.sqrt ((2 * (N : ℝ) * h ^ (16 : ℕ)) ^ 2) := Real.sqrt_le_sqrt (by
          have hnn : 0 ≤ (N : ℝ) ^ 2 * h ^ (32 : ℕ) := by positivity
          nlinarith only [hnn, show (2 * (N : ℝ) * h ^ (16 : ℕ)) ^ 2 =
            4 * (N : ℝ) ^ 2 * h ^ (32 : ℕ) by ring])
      _ = 2 * (N : ℝ) * h ^ (16 : ℕ) := Real.sqrt_sq (by positivity)
  have hrepH_k : μ.real {ω | ∃ i j : Fin N, i ≠ j ∧
      |realSortedEigenvalues (coupledOUH T M k ω) i -
        realSortedEigenvalues (coupledOUH T M k ω) j| < δ} ≤ C_rep * δ ^ 2 :=
    (hrepH T hT0.le M hM k hk.le δ hδ0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _))
  have hrepW_k : μ.real {ω | ∃ i j : Fin N, i ≠ j ∧
      |realSortedEigenvalues (coupledOUW T M k ω) i -
        realSortedEigenvalues (coupledOUW T M k ω) j| < δ} ≤ C_rep * δ ^ 2 :=
    (hrepW T hT0.le M hM k hk.le δ hδ0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sq_nonneg _))
  obtain ⟨hE_m, hE_good_m, hD_int, hgood⟩ := coupledOU_good_step_bound hN1 hq hs hqs hM hk hb
    hS₀_nn hT0 hT1 hδ0 hδ1 hR1 hstep_small hM4
  have hbad := coupledOU_bad_step_bounds hN1 hq hs hqs hM hk hb hS₀_nn hT0 hT1 hR1 hMomH hMomW
    hrepH_k hrepW_k
  have hs64 : s ≤ 64 := by nlinarith only [hq, hqs]
  have hstep_main : ∫ ω, dysonMomentPow q s (fun i ↦
        realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
          realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) ∂μ ≤
      ∫ ω, dysonMomentPow q s (fun i ↦
        realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) i) ∂μ -
      h * ∫ ω in E_state, D_k ω ∂μ + h * (C_err * h ^ η) := by
    obtain ⟨hΦk_int, _⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀_nn hT0.le hM hk.le
    obtain ⟨hΦs_int, _⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀_nn hT0.le hM hk
    have hsplit : (∫ ω, dysonMomentPow q s (fun i ↦
          realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
            realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) ∂μ) -
        (∫ ω, dysonMomentPow q s (fun i ↦
          realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i) ∂μ) =
        (∫ ω in E_state ∩ {ω | ‖goeScaledMatrix N (ω.2.2 ⟨k, hk⟩)‖ ≤ R},
          (dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
              realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
            dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
              realSortedEigenvalues (coupledOUW T M k ω) i)) ∂μ) +
        (∫ ω in (E_state ∩ {ω | ‖goeScaledMatrix N (ω.2.2 ⟨k, hk⟩)‖ ≤ R})ᶜ,
          (dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
              realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
            dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
              realSortedEigenvalues (coupledOUW T M k ω) i)) ∂μ) := by
      symm; exact (integral_add_compl hE_good_m (hΦs_int.sub hΦk_int)).trans
        (integral_sub hΦs_int hΦk_int)
    have herr_alg := step_error_algebra_le (M_4 := M_4) hN1 hs64 hh0 hh1 hR1
      (by linarith only [hKR1] : 0 < K_R) hM256 hC_rep.le (by dsimp only [p_tail]; positivity)
      hη0 hρR.le hη_rs' hη_rep' hR_le hp_tail_le hsqrt_pt
    have hC1_le : C₁ ≤ C_err := (le_max_left _ _).trans (le_max_right _ _)
    have herr_le : h * (C₁ * h ^ η) ≤ h * (C_err * h ^ η) := by gcongr
    dsimp only [h, μ, E_state, D_k, C₁, δ, p_tail] at hsplit hgood hbad herr_alg herr_le ⊢
    linarith only [hsplit, hgood, hbad, herr_alg, herr_le]
  have hD_nn : 0 ≤ ∫ ω in E_state, D_k ω ∂μ :=
    coupledOU_dirichlet_nonneg hq hδ0 hE_m fun _ hω ↦ ⟨hω.2.2.1, hω.2.2.2⟩
  refine ⟨hδ0, hR1, hE_m, hD_int, hstep_main,
    by linarith only [hstep_main, mul_nonneg hh0.le hD_nn], ?_⟩
  obtain ⟨hΦk_int, hΦk2_int⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀_nn hT0.le hM hk.le
  have hcs := setIntegral_le_sqrt_mul_sqrt_real (μ := μ) hE_m.compl hΦk_int hΦk2_int
  have hsq := dysonMomentPow_coupledOU_sq_integral_le hqs hb hS₀_nn hT0.le hM hk.le hMomH hMomW
  have hN2s : (N : ℝ) ^ (2 * s) ≤ (N : ℝ) ^ 128 :=
    pow_le_pow_right₀ (by exact_mod_cast hN1) (by omega)
  have hprob_Ec : μ.real E_stateᶜ ≤ (4 * (N : ℝ) ^ 2 + 2 * C_rep) * δ ^ 2 := by
    have hsub : E_stateᶜ ⊆
        ({ω | R < ‖coupledOUH T M k ω‖} ∪ {ω | R < ‖coupledOUW T M k ω‖}) ∪
        ({ω | ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUH T M k ω) j| < δ} ∪
          {ω | ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues (coupledOUW T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) j| < δ}) := by
      intro ω hω; by_contra hnone
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hnone
      exact hω ⟨hnone.1.1, hnone.1.2, hnone.2.1, hnone.2.2⟩
    obtain ⟨htH, htW, _⟩ :=
      coupledOU_l2_opNorm_tails hN1 hb hS₀_nn hT0.le hM hk.le (R := R) (by linarith only [hR1])
    have h32_δ : h ^ (32 : ℕ) ≤ δ ^ 2 := by
      dsimp only [δ]
      rw [← Real.rpow_natCast h 32, ← Real.rpow_natCast (h ^ _), ← Real.rpow_mul hh0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by push_cast; linarith only [hθ_hi])
    have h2p : 2 * p_tail ≤ 4 * (N : ℝ) ^ 2 * δ ^ 2 := by
      have : 2 * p_tail ≤ 4 * (N : ℝ) ^ 2 * h ^ (32 : ℕ) := by linarith only [hp_tail_le]
      exact this.trans (mul_le_mul_of_nonneg_left h32_δ (by positivity))
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans (by
        dsimp only [p_tail] at h2p; linarith only [htH, htW, hrepH_k, hrepW_k, h2p])))
  have hsqrt_Ec : Real.sqrt (μ.real E_stateᶜ) ≤
      Real.sqrt (4 * (N : ℝ) ^ 2 + 2 * C_rep) * h ^ η := by
    calc Real.sqrt (μ.real E_stateᶜ)
        ≤ Real.sqrt ((4 * (N : ℝ) ^ 2 + 2 * C_rep) * δ ^ 2) := Real.sqrt_le_sqrt hprob_Ec
      _ = Real.sqrt (4 * (N : ℝ) ^ 2 + 2 * C_rep) * δ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0.le]
      _ ≤ Real.sqrt (4 * (N : ℝ) ^ 2 + 2 * C_rep) * h ^ η :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith only [hη_rep, hθ_hi]))
            (Real.sqrt_nonneg _)
  have hC2_le : C₂ ≤ C_err := (le_max_right _ _).trans (le_max_right _ _)
  calc ∫ ω in E_stateᶜ, dysonMomentPow q s (fun i ↦
          realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i) ∂μ
      ≤ Real.sqrt (2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256) *
          Real.sqrt (μ.real E_stateᶜ) :=
        hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256) *
          (Real.sqrt (4 * (N : ℝ) ^ 2 + 2 * C_rep) * h ^ η) := by gcongr
    _ = C₂ * h ^ η := by dsimp only [C₂]; ring
    _ ≤ C_err * h ^ η := mul_le_mul_of_nonneg_right hC2_le (by positivity)

/-! ### 2. Single-Step Coupled OU Nash–Riccati Moment Inequality -/

/-- **Single-step coupled OU moment inequality with Nash–Riccati dissipation**:
for every discretization-error exponent `η ∈ (0, 1/10)`, uniformly across all sufficiently fine
discretizations `M` (`T / M ≤ h₀`), all five-stage Moser levels `m ∈ {1, ..., 5}` (`2 * q * s =
128`), all steps `k < M`, and all previous-level moment bounds `Z_bd > 0`, the expected Dyson
moment observable obeys the discrete two-regime Nash–Riccati recurrence up to an explicit
`O(h ^ (1 + η))` discretization error. -/
public theorem coupledOU_step_moment_le {N : ℕ} (hN : 2 ≤ N)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS₀ : ∀ i j : Fin N, a ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T C_gap ρ M_256 p_bad η : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hC : 0 < C_gap) (hρ0 : 0 < ρ) (hρC : ρ ≤ C_gap) (hM256 : 0 ≤ M_256)
    (hη0 : 0 < η) (hη : η < (1 : ℝ) / 10)
    (hMomH : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256
        ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ M_256)
    (hMomW : ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N ≤ M_256)
    (hRigH : ∀ t ∈ Set.Icc 0 T,
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real
        {x | symmRealMatrixOfCoords x ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad)
    (hRigW : (gaussianMatrixMeasure N).real
      {g | goeScaledMatrix N g ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad) :
    ∃ h₀ > 0, ∃ C_err > 0, ∀ (M : ℕ), 1 ≤ M → T / (M : ℝ) ≤ h₀ →
      ∀ (m : ℕ), 1 ≤ m → m ≤ 5 → ∀ k < M,
        ∀ {Z_bd : ℝ}, 0 < Z_bd →
        (∫ ω, dysonMomentPow (2 ^ (m - 1)) (2 ^ (7 - m)) (fun i ↦
          realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i) ∂coupledOUMeasure S₀ M ≤ Z_bd) →
        let h := T / (M : ℝ); let μ := coupledOUMeasure S₀ M
        let q : ℕ := 2 ^ m; let s : ℕ := 2 ^ (6 - m); let α := 1 / (3 * (s : ℝ))
        let κ := (s : ℝ) * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
        let γ := (s : ℝ) * dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α
        let B := (2 / (N : ℝ)) ^ s * Z_bd + (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad)
        let Φ_k := ∫ ω, dysonMomentPow q s (fun i ↦
          realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i) ∂μ
        let Φ_s := ∫ ω, dysonMomentPow q s (fun i ↦
          realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
            realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) ∂μ
        let u := max 0 (Φ_k - B)
        Φ_s ≤ Φ_k - h * min (κ * u) (γ * u ^ (1 + α)) + h * (C_err * h ^ η) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hS₀_nn : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b := fun i j ↦
    ⟨ha.le.trans (hS₀ i j).1, (hS₀ i j).2⟩
  obtain ⟨h₀, hh₀, C_raw, hCraw, hstep⟩ := coupledOU_step_error_bound (θ := (3 : ℝ) / 10)
    (η := η) hN ha hab hS₀ hT0 hT1 hM256 (by norm_num) (by norm_num) hη0 (by linarith)
    (by linarith) hMomH hMomW
  let C_err : ℝ := C_raw * (1 + 64 * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2))
  refine ⟨h₀, hh₀, C_err, by dsimp only [C_err]; have := dysonKappaConst_pos hC; positivity, ?_⟩
  intro M hM hh_le m hm1 hm5 k hk Z_bd hZ_bd hZ_le h μ q s α κ γ B Φ_k Φ_s u
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hs32 : s ≤ 32 := (Nat.pow_le_pow_right (by norm_num) (by omega : 6 - m ≤ 5)).trans_eq
    (by norm_num)
  have hqs : 2 * q * s = 128 := by
    dsimp only [q, s]; rw [mul_assoc, ← pow_add, show m + (6 - m) = 6 by omega]; norm_num
  obtain ⟨hδ0, _, hE_m, hD_int, hstep_le, _, he_le⟩ := hstep M hM hh_le q s hq1 hs1 hqs k hk
  have hnash := coupledOU_nash_dissipation_lower hN hm1 hm5 hM hk hb hS₀_nn hT0 hC hρ0 hρC hδ0
    hM256 hZ_bd hMomH hMomW hRigH hRigW hZ_le hE_m hD_int
  have hh0 : 0 < h := div_pos hT0 (Nat.cast_pos.mpr hM)
  have hα_le1 : α ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 3 * (s : ℝ))).mpr (by
    have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1; linarith)
  have hκ_le : (1 + α) * κ ≤ 64 * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2) := by
    have hκ_pos : 0 < dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2) := by
      have := dysonKappaConst_pos hC; positivity
    have hs32' : (s : ℝ) ≤ 32 := by exact_mod_cast hs32
    have h1s : (1 + α) * (s : ℝ) ≤ 64 := by nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
    have := mul_le_mul_of_nonneg_right h1s hκ_pos.le
    dsimp only [κ]; linarith
  have he_nn := setIntegral_nonneg (μ := μ) hE_m.compl fun ω _ ↦ dysonMomentPow_nonneg q s (fun i ↦
    realSortedEigenvalues (coupledOUH T M k ω) i - realSortedEigenvalues (coupledOUW T M k ω) i)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul hκ_le he_le he_nn (by have := dysonKappaConst_pos hC; positivity)) hh0.le
  have h3 := mul_le_mul_of_nonneg_left hnash hh0.le
  dsimp only at hstep_le h3 h2
  rw [mul_sub] at h3
  have hC_eq : h * (C_raw * h ^ η) +
      h * (64 * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2) * (C_raw * h ^ η)) =
      h * (C_err * h ^ η) := by dsimp only [C_err]; ring
  dsimp only [h, μ, q, s, α, κ, γ, B, Φ_k, Φ_s, u] at hstep_le h3 h2 hC_eq ⊢
  linarith only [hstep_le, h3, h2, hC_eq]

/-! ### 3. General `K`-Stage Moser Contraction, Affine Chaining, and Markov-to-CDF Bounds -/

/-- **General `K`-stage Moser subinterval Riccati contraction**: for any stage count `K ≥ 1`,
moment exponent `s ≥ 1`, bad-event floor `E_bad ≥ 0`, and horizon `0 < T ≤ K`, a sequence obeying
the two-regime Nash–Riccati recurrence on `L` steps of size `h = T / (K * L)` contracts from
`f 0 ≤ Z_bd` to `(dysonStepConst C_gap / (N * (T / K)^3))^s * Z_bd + E_bad` plus discretization
error. -/
public theorem moser_subinterval_riccati_bound {N K s L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hs : 1 ≤ s) (hL : 1 ≤ L) {T C_gap ρ E_bad Z_bd δ_err : ℝ}
    (hT0 : 0 < T) (hTK : T ≤ (K : ℝ)) (hC : 0 < C_gap) (hρ0 : 0 < ρ)
    (hE_nn : 0 ≤ E_bad) (hZ_bd : 0 < Z_bd) (hδ_nn : 0 ≤ δ_err)
    (hcross : ρ * (Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)))) ^ 2 ≤
      (dysonKappaConst C_gap / (8 * (K : ℝ))) ^ 2 * T ^ 2)
    (hh_small : T / ((K * L : ℕ) : ℝ) ≤ T / (4 * (K : ℝ)))
    (hhκ : T / ((K * L : ℕ) : ℝ) *
      ((s : ℝ) * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)) ≤ 1)
    {f : ℕ → ℝ} (hf0 : f 0 ≤ Z_bd)
    (hrec : ∀ j < L,
      let h := T / ((K * L : ℕ) : ℝ)
      let α := 1 / (3 * (s : ℝ))
      let κ := (s : ℝ) * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
      let γ := (s : ℝ) * dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α
      let B := (2 / (N : ℝ)) ^ s * Z_bd + E_bad
      f (j + 1) ≤ f j - h * min (κ * max 0 (f j - B)) (γ * (max 0 (f j - B)) ^ (1 + α)) +
        h * δ_err) :
    let h := T / ((K * L : ℕ) : ℝ)
    let α := 1 / (3 * (s : ℝ))
    let κ := (s : ℝ) * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
    let γ := (s : ℝ) * dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α
    f L ≤ (dysonStepConst C_gap / ((N : ℝ) * (T / (K : ℝ)) ^ 3)) ^ s * Z_bd + E_bad +
      max ((2 * δ_err / γ) ^ (1 / (1 + α))) (2 * δ_err / κ) + h * δ_err := by
  intro h α κ γ
  let B : ℝ := (2 / (N : ℝ)) ^ s * Z_bd + E_bad
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := by dsimp only [α]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; have := dysonKappaConst_pos hC; positivity
  have hγ : 0 < γ := by dsimp only [γ]; have := dysonGammaConst_pos hC; positivity
  have hh : 0 < h := by dsimp only [h]; positivity
  have hLh : (L : ℝ) * h = T / (K : ℝ) := by
    dsimp only [h]; push_cast; field_simp [show (L : ℝ) ≠ 0 by positivity, hKpos.ne']
  have hinv_α : (1 : ℝ) / α = 3 * (s : ℝ) := by dsimp only [α]; field_simp
  have hratio_le : max 0 (f 0 - B) / (κ / γ) ^ (1 / α) ≤
      (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2))) ^ s := by
    have hf_le : max 0 (f 0 - B) ≤ Z_bd := max_le hZ_bd.le (by
      dsimp only [B]; linarith [show 0 ≤ (2 / (N : ℝ)) ^ s * Z_bd by positivity])
    have hκγ : κ / γ = 4 * ρ ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3) * Z_bd ^ α := by
      dsimp only [κ, γ]
      have hNneg : (N : ℝ) ^ (-(1 : ℝ) / 3) = ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
        rw [← Real.rpow_neg (Nat.cast_nonneg N)]; norm_num
      rw [dysonKappaConst_def, dysonGammaConst_def, hNneg]
      have := (edgeNashConst_pos hC).ne'; have : ((s : ℝ)) ≠ 0 := by positivity
      have := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N) ((1 : ℝ) / 3)).ne'
      field_simp; ring
    have hxstar_ge : ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)) ^ (-(s : ℝ)) * Z_bd ≤ (κ / γ) ^ (1 / α) := by
      rw [hκγ, hinv_α]
      have hbase_le : ρ ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3) * Z_bd ^ α ≤
          4 * ρ ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3) * Z_bd ^ α := by
        linarith [show 0 ≤ ρ ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3) * Z_bd ^ α by positivity]
      have heq : ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)) ^ (-(s : ℝ)) * Z_bd =
          (ρ ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3) * Z_bd ^ α) ^ (3 * (s : ℝ)) := by
        rw [Real.mul_rpow (Nat.cast_nonneg N) (by positivity), ← Real.rpow_mul hρ0.le,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hρ0.le, ← Real.rpow_mul (Nat.cast_nonneg N), ← Real.rpow_mul hZ_bd.le,
          show α * (3 * (s : ℝ)) = 1 by dsimp only [α]; field_simp, Real.rpow_one,
          show -(1 : ℝ) / 2 * (3 * (s : ℝ)) = (3 : ℝ) / 2 * -(s : ℝ) by ring,
          show -(1 : ℝ) / 3 * (3 * (s : ℝ)) = -(s : ℝ) by ring]; ring
      rw [heq]; exact Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    have hdiv : max 0 (f 0 - B) / (κ / γ) ^ (1 / α) ≤ ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)) ^ s :=
      (div_le_div₀ hZ_bd.le hf_le (by positivity) hxstar_ge).trans_eq (by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; field_simp [hZ_bd.ne'])
    exact hdiv.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) s)
  have hlog_le :
      (2 / κ) * Real.log (max 1 (max 0 (f 0 - B) / (κ / γ) ^ (1 / α))) ≤ T / (4 * (K : ℝ)) := by
    have hlog1 : Real.log (max 1 (max 0 (f 0 - B) / (κ / γ) ^ (1 / α))) ≤
        (s : ℝ) * Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2))) :=
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (max_le (one_le_pow₀ (le_max_left _ _)) hratio_le)).trans_eq (Real.log_pow _ _)
    have hsq_cross : Real.sqrt ρ * Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2))) ≤
        (dysonKappaConst C_gap / (8 * (K : ℝ))) * T := by
      have hsq := Real.sqrt_le_sqrt hcross
      rwa [Real.sqrt_mul hρ0.le, Real.sqrt_sq (Real.log_nonneg (le_max_left _ _)),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := dysonKappaConst_pos hC; positivity),
        Real.sqrt_sq hT0.le] at hsq
    calc (2 / κ) * Real.log (max 1 (max 0 (f 0 - B) / (κ / γ) ^ (1 / α)))
        ≤ (2 / κ) * ((s : ℝ) * Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)))) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = (2 / dysonKappaConst C_gap) *
            (Real.sqrt ρ * Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)))) := by
          dsimp only [κ]
          rw [show ρ ^ (-(1 : ℝ) / 2) = (Real.sqrt ρ)⁻¹ by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hρ0.le]; norm_num]
          field_simp [show (s : ℝ) ≠ 0 by positivity, (dysonKappaConst_pos hC).ne']
      _ ≤ (2 / dysonKappaConst C_gap) * ((dysonKappaConst C_gap / (8 * (K : ℝ))) * T) :=
          mul_le_mul_of_nonneg_left hsq_cross (by have := dysonKappaConst_pos hC; positivity)
      _ = T / (4 * (K : ℝ)) := by field_simp [(dysonKappaConst_pos hC).ne', hKpos.ne']; ring
  set T₁ : ℝ := (L : ℝ) * h -
    (2 / κ) * Real.log (max 1 (max 0 (f 0 - B) / (κ / γ) ^ (1 / α))) - h
  have hT₁_ge : T / (2 * (K : ℝ)) ≤ T₁ := by
    have : T / (K : ℝ) = T / (2 * (K : ℝ)) + T / (4 * (K : ℝ)) + T / (4 * (K : ℝ)) := by
      field_simp [hKpos.ne']; ring
    dsimp only [T₁]; linarith
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (by positivity) hT₁_ge
  have hdec := discrete_riccati_decay hα hγ hκ hδ_nn hh hhκ hrec hT₁_pos
  have hric_le : (2 / (α * γ * T₁)) ^ (1 / α) ≤
      ((12 / dysonGammaConst C_gap) ^ 3 / ((N : ℝ) * (T / (K : ℝ)) ^ 3)) ^ s * Z_bd := by
    have hαγ : α * γ * T₁ ≥
        (dysonGammaConst C_gap / 6) * (N : ℝ) ^ ((1 : ℝ) / 3) * (T / (K : ℝ)) / Z_bd ^ α := by
      rw [show α * γ = (dysonGammaConst C_gap / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α by
        dsimp only [α, γ]; field_simp [show (s : ℝ) ≠ 0 by positivity]]
      exact (mul_le_mul_of_nonneg_left hT₁_ge
        (by have := dysonGammaConst_pos hC; positivity)).trans_eq' (by field_simp [hKpos.ne']; ring)
    have hdiv_le : 2 / (α * γ * T₁) ≤
        (12 / dysonGammaConst C_gap) / ((N : ℝ) ^ ((1 : ℝ) / 3) * (T / (K : ℝ))) * Z_bd ^ α :=
      (div_le_div_of_nonneg_left zero_le_two (by have := dysonGammaConst_pos hC; positivity)
        hαγ).trans_eq (by
          have := (dysonGammaConst_pos hC).ne'
          have := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N) ((1 : ℝ) / 3)).ne'
          field_simp [hKpos.ne']; ring)
    refine (Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : (0 : ℝ) ≤ 1 / α)).trans_eq ?_
    rw [hinv_α, Real.mul_rpow (by have := dysonGammaConst_pos hC; positivity) (by positivity),
      ← Real.rpow_mul hZ_bd.le, show α * (3 * (s : ℝ)) = 1 by dsimp only [α]; field_simp,
      Real.rpow_one, Real.div_rpow (by have := dysonGammaConst_pos hC; positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg N),
      show (1 : ℝ) / 3 * (3 * (s : ℝ)) = (s : ℝ) by ring, Real.rpow_natCast,
      show (3 * (s : ℝ)) = ((3 * s : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, pow_mul, pow_mul, ← mul_pow, ← div_pow]
  have hB_comb : (2 / (N : ℝ)) ^ s * Z_bd +
      ((12 / dysonGammaConst C_gap) ^ 3 / ((N : ℝ) * (T / (K : ℝ)) ^ 3)) ^ s * Z_bd ≤
      (dysonStepConst C_gap / ((N : ℝ) * (T / (K : ℝ)) ^ 3)) ^ s * Z_bd := by
    have hTK_le1 : (T / (K : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hKpos).mpr hTK)
    have h2N : 2 / (N : ℝ) ≤ 2 / ((N : ℝ) * (T / (K : ℝ)) ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < (N : ℝ) by positivity]
    have hadd := pow_add_pow_le_add_pow (a := 2 / ((N : ℝ) * (T / (K : ℝ)) ^ 3))
      (b := (12 / dysonGammaConst C_gap) ^ 3 / ((N : ℝ) * (T / (K : ℝ)) ^ 3))
      (by positivity) (by have := dysonGammaConst_pos hC; positivity) hs
    rw [← add_div, ← dysonStepConst_def] at hadd
    have h1 := mul_le_mul_of_nonneg_right hadd hZ_bd.le
    have h2 : (2 / (N : ℝ)) ^ s * Z_bd ≤ (2 / ((N : ℝ) * (T / (K : ℝ)) ^ 3)) ^ s * Z_bd := by gcongr
    linarith
  have hmax_le : max (max ((2 * δ_err / γ) ^ (1 / (1 + α))) (2 * δ_err / κ) + h * δ_err)
      ((2 / (α * γ * T₁)) ^ (1 / α)) ≤
      (max ((2 * δ_err / γ) ^ (1 / (1 + α))) (2 * δ_err / κ) + h * δ_err) +
      ((2 / (α * γ * T₁)) ^ (1 / α)) :=
    max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (add_nonneg (le_trans (by positivity) (le_max_right _ _))
        (by positivity)))
  have hdec' : f L ≤ B + max (max ((2 * δ_err / γ) ^ (1 / (1 + α))) (2 * δ_err / κ) + h * δ_err)
      ((2 / (α * γ * T₁)) ^ (1 / α)) := hdec
  dsimp only [B] at hdec'; linarith

/-- **General `K`-stage dyadic affine Moser chaining**: for any `K ≥ 1` and sequence `B : ℕ → ℝ`
obeying `B 0 ≤ L₂ ^ (2 ^ (K + 2)) + ε` and `B m ≤ Q ^ (2 ^ (K + 1 - m)) * B (m - 1) + E₀ + ε`
for `1 ≤ m ≤ K` with `Q = C_step / (N * (T / K)^3)`, taking the `2 ^ (K + 2)`-th root yields the
explicit Moser scaling `(K^3 * C_step)^θ_K * (N * T^3)^(-θ_K) * L₂` (`θ_K = 1/2 - 1/2^(K + 1)`)
plus the accumulated bad-event and `ε`-approximation terms. -/
public theorem moser_dyadic_affine_chain {K : ℕ} (hK : 1 ≤ K) {N T C_step E₀ L₂ ε : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hC : 0 < C_step) (hE₀ : 0 ≤ E₀) (hL₂ : 0 ≤ L₂) (hε : 0 < ε)
    {B : ℕ → ℝ} (hBK_nn : 0 ≤ B K) (hB0 : B 0 ≤ L₂ ^ (2 ^ (K + 2)) + ε)
    (hB_step : ∀ m, 1 ≤ m → m ≤ K →
      B m ≤ (C_step / (N * (T / (K : ℝ)) ^ 3)) ^ (2 ^ (K + 1 - m)) * B (m - 1) + E₀ + ε) :
    let Q := C_step / (N * (T / (K : ℝ)) ^ 3)
    let P : ℕ := 2 ^ (K + 2)
    let θ_K : ℝ := (1 : ℝ) / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ)
    let K_M := ((K : ℝ) ^ 3 * C_step) ^ θ_K * (N * T ^ 3) ^ (-θ_K)
    let K_E := ((K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2))) ^ (1 / (P : ℝ))
    (B K) ^ (1 / (P : ℝ)) ≤
      K_M * L₂ + ((K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) * E₀) ^ (1 / (P : ℝ)) +
      (K_M + K_E) * ε ^ (1 / (P : ℝ)) := by
  intro Q P θ_K K_M K_E
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hKM_pos : 0 < K_M := by dsimp only [K_M]; positivity
  let B₀ : ℝ := L₂ ^ P + ε
  have hdyad (a b : ℕ) (hab : a + 1 ≤ b) : 2 ^ a + (2 ^ b - 2 ^ (a + 1)) = 2 ^ b - 2 ^ a := by
    have h1 : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
    have h2 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    omega
  have hunroll : ∀ k, k ≤ K →
      B k ≤ Q ^ (2 ^ (K + 1) - 2 ^ (K + 1 - k)) * B₀ +
        (∑ j ∈ Finset.range k, Q ^ (2 ^ (K - j) - 2 ^ (K + 1 - k))) * (E₀ + ε) := by
    intro k; induction k with
    | zero => intro _; simp [hB0, B₀, P]
    | succ k ih =>
      intro hk
      have hmul := mul_le_mul_of_nonneg_left (ih (by omega))
        (pow_nonneg hQ_pos.le (2 ^ (K + 1 - (k + 1))))
      have hpow_main : Q ^ (2 ^ (K + 1 - (k + 1))) * Q ^ (2 ^ (K + 1) - 2 ^ (K + 1 - k)) =
          Q ^ (2 ^ (K + 1) - 2 ^ (K + 1 - (k + 1))) := by
        rw [← pow_add, show K + 1 - (k + 1) = K - k by omega,
          show K + 1 - k = (K - k) + 1 by omega, hdyad _ _ (by omega)]
      have hsum_step :
          Q ^ (2 ^ (K + 1 - (k + 1))) *
              (∑ j ∈ Finset.range k, Q ^ (2 ^ (K - j) - 2 ^ (K + 1 - k))) + 1 =
            ∑ j ∈ Finset.range (k + 1), Q ^ (2 ^ (K - j) - 2 ^ (K + 1 - (k + 1))) := by
        rw [Finset.sum_range_succ, Finset.mul_sum,
          show Q ^ (2 ^ (K - k) - 2 ^ (K + 1 - (k + 1))) = 1 by
            rw [show K + 1 - (k + 1) = K - k by omega, Nat.sub_self, pow_zero]]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [← pow_add, show K + 1 - (k + 1) = K - k by omega,
          show K + 1 - k = (K - k) + 1 by omega, hdyad _ _ (by omega)]
      have hstep : B (k + 1) ≤ Q ^ (2 ^ (K + 1 - (k + 1))) * B k + E₀ + ε := by
        simpa only [Nat.add_sub_cancel] using hB_step (k + 1) (by omega) hk
      have h1 : Q ^ (2 ^ (K + 1 - (k + 1))) *
            (Q ^ (2 ^ (K + 1) - 2 ^ (K + 1 - k)) * B₀ +
              (∑ j ∈ Finset.range k, Q ^ (2 ^ (K - j) - 2 ^ (K + 1 - k))) * (E₀ + ε)) + E₀ + ε =
          (Q ^ (2 ^ (K + 1 - (k + 1))) * Q ^ (2 ^ (K + 1) - 2 ^ (K + 1 - k))) * B₀ +
            (Q ^ (2 ^ (K + 1 - (k + 1))) *
              (∑ j ∈ Finset.range k, Q ^ (2 ^ (K - j) - 2 ^ (K + 1 - k))) + 1) * (E₀ + ε) := by
        ring
      rw [hpow_main, hsum_step] at h1; linarith
  have hQ_pow_le (e : ℕ) (he : e ≤ 2 ^ (K + 1) - 2) : Q ^ e ≤ 1 + Q ^ (2 ^ (K + 1) - 2) := by
    rcases le_total Q 1 with hQ1 | hQ1
    · exact (pow_le_one₀ hQ_pos.le hQ1).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hQ1 he).trans (le_add_of_nonneg_left zero_le_one)
  have hBK_le : B K ≤ Q ^ (2 ^ (K + 1) - 2) * B₀ +
      (K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) * (E₀ + ε) := by
    have hK_unroll := hunroll K le_rfl
    rw [show K + 1 - K = 1 by omega, pow_one] at hK_unroll
    have hsum_le : ∑ j ∈ Finset.range K, Q ^ (2 ^ (K - j) - 2) ≤
        (K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) :=
      (Finset.sum_le_sum fun j _ ↦ hQ_pow_le _
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 2)).trans_eq
        (by simp; ring)
    linarith [mul_le_mul_of_nonneg_right hsum_le (add_nonneg hE₀ hε.le)]
  have hmoser_main : (Q ^ (2 ^ (K + 1) - 2) * B₀) ^ (1 / (P : ℝ)) ≤
      K_M * (L₂ + ε ^ (1 / (P : ℝ))) := by
    let A : Fin (K + 2) → ℝ := fun j ↦
      if j.val = 0 then 0 else Q ^ (2 ^ (K + 1) - 2 ^ (K + 2 - j.val)) * B₀
    have hdy := moser_dyadic_iteration (A := A) hK hN hT hC
      (fun j ↦ by dsimp only [A]; split_ifs <;> positivity) fun m hm1 hmK ↦ by
        change A ⟨m + 1, by omega⟩ ≤ Q ^ (2 ^ (K + 1 - m)) * A ⟨m, by omega⟩
        have hm0 : m ≠ 0 := by omega
        simp only [A, Nat.succ_ne_zero, hm0, ↓reduceIte, ← mul_assoc, ← pow_add]
        refine le_of_eq (congrArg (fun e ↦ Q ^ e * B₀) ?_)
        rw [show K + 2 - (m + 1) = K + 1 - m by omega,
          show K + 2 - m = (K + 1 - m) + 1 by omega, hdyad _ _ (by omega)]
    rw [show A ⟨1, by omega⟩ = B₀ by
        simp only [A, one_ne_zero, ↓reduceIte, show K + 2 - 1 = K + 1 by omega, Nat.sub_self,
          pow_zero, one_mul],
      show A ⟨K + 1, by omega⟩ = Q ^ (2 ^ (K + 1) - 2) * B₀ by
        simp only [A, Nat.succ_ne_zero, ↓reduceIte, show K + 2 - (K + 1) = 1 by omega, pow_one]]
      at hdy
    have hB0_rpow : B₀ ^ (1 / (P : ℝ)) ≤ L₂ + ε ^ (1 / (P : ℝ)) := by
      have h1 := rpow_inv_nat_add_le hP1 (pow_nonneg hL₂ P) hε.le
      rwa [show (L₂ ^ P) ^ (1 / (P : ℝ)) = L₂ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL₂, mul_one_div_cancel hPpos.ne',
          Real.rpow_one]] at h1
    exact hdy.trans (mul_le_mul_of_nonneg_left hB0_rpow hKM_pos.le)
  have h1 := Real.rpow_le_rpow hBK_nn hBK_le (by positivity : (0 : ℝ) ≤ 1 / (P : ℝ))
  have h2 := rpow_inv_nat_add_le hP1
    (u := Q ^ (2 ^ (K + 1) - 2) * B₀)
    (v := (K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) * (E₀ + ε)) (by positivity) (by positivity)
  have h3 : ((K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) * (E₀ + ε)) ^ (1 / (P : ℝ)) ≤
      ((K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) * E₀) ^ (1 / (P : ℝ)) +
      K_E * ε ^ (1 / (P : ℝ)) := by
    rw [mul_add]
    exact (rpow_inv_nat_add_le hP1 (u := (K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) * E₀)
      (v := (K : ℝ) * (1 + Q ^ (2 ^ (K + 1) - 2)) * ε) (by positivity) (by positivity)).trans_eq
      (by rw [Real.mul_rpow (by positivity) hε.le])
  linarith

/-- **General `(q, s)` coupled-OU Markov-to-CDF comparison**: for any discretization `M ≥ 1`,
any moment exponents `q, s ≥ 1`, and any time `T > 0`, an upper bound `B > 0` on the terminal
coupled moment `E[Φ_{q, s}(λ(H_M) - λ(W_M))]` implies two-sided CDF comparison between the
OU-evolved Gaussian ensemble at time `T` and GOE with error `B ^ (1 / (2 * q * s)) / η`. -/
public theorem coupledOU_markov_cdf_bound {N M q s : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hs : 1 ≤ s)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j)
    {T B : ℝ} (hT0 : 0 < T) (hB : 0 < B)
    (hInt : Integrable (fun ω ↦ dysonMomentPow q s (fun j ↦
      realSortedEigenvalues (coupledOUH T M M ω) j -
        realSortedEigenvalues (coupledOUW T M M ω) j)) (coupledOUMeasure S₀ M))
    (hΦ : ∫ ω, dysonMomentPow q s (fun j ↦
      realSortedEigenvalues (coupledOUH T M M ω) j -
        realSortedEigenvalues (coupledOUW T M M ω) j) ∂coupledOUMeasure S₀ M ≤ B)
    (i : Fin N) (x η : ℝ) (hη : 0 < η) :
    (gaussEnsembleMeasure (ouVarianceMatrix S₀ T)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) i ≤ x} ≤
      (gaussianMatrixMeasure N).real
        {g | realSortedEigenvalues (goeScaledMatrix N g) i ≤ x + η} +
      B ^ (1 / ((2 * q * s : ℕ) : ℝ)) / η ∧
    (gaussianMatrixMeasure N).real
        {g | realSortedEigenvalues (goeScaledMatrix N g) i ≤ x - η} ≤
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ T)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) i ≤ x} +
      B ^ (1 / ((2 * q * s : ℕ) : ℝ)) / η := by
  let μ := coupledOUMeasure S₀ M; let p : ℕ := 2 * q * s; have hp : 1 ≤ p := by dsimp [p]; nlinarith
  let f_diff : CoupledOUSpace N M → ℝ := fun ω ↦
    realSortedEigenvalues (coupledOUH T M M ω) i - realSortedEigenvalues (coupledOUW T M M ω) i
  have hf_m : Measurable f_diff :=
    ((measurable_pi_apply i).comp ((measurable_realSortedEigenvalues N).comp
      (measurable_coupledOUH T M M))).sub
    ((measurable_pi_apply i).comp ((measurable_realSortedEigenvalues N).comp
      (measurable_coupledOUW T M M)))
  have hf_abs_m : Measurable (fun ω ↦ |f_diff ω|) := continuous_abs.measurable.comp hf_m
  have hpt (ω : CoupledOUSpace N M) : |f_diff ω| ^ p ≤
      dysonMomentPow q s (fun j ↦ realSortedEigenvalues (coupledOUH T M M ω) j -
        realSortedEigenvalues (coupledOUW T M M ω) j) := by
    rw [dysonMomentPow_def, show |f_diff ω| ^ p = (|f_diff ω| ^ (2 * q)) ^ s by
      dsimp [p]; rw [pow_mul]]
    refine pow_le_pow_left₀ (by positivity) ?_ s
    rw [show |f_diff ω| ^ (2 * q) = (f_diff ω) ^ (2 * q) by rw [pow_mul, sq_abs, ← pow_mul]]
    exact Finset.single_le_sum
      (f := fun j ↦ (realSortedEigenvalues (coupledOUH T M M ω) j -
        realSortedEigenvalues (coupledOUW T M M ω) j) ^ (2 * q))
      (fun j _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i)
  have hfp_int : Integrable (fun ω ↦ |f_diff ω| ^ p) μ :=
    hInt.mono' (hf_abs_m.pow_const p).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  have hf1_int : Integrable (fun ω ↦ |f_diff ω|) μ :=
    (hfp_int.add (integrable_const 1)).mono' hf_abs_m.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; change |f_diff ω| ≤ |f_diff ω| ^ p + 1
      rcases le_total (|f_diff ω|) 1 with h1 | h1
      · linarith [pow_nonneg (abs_nonneg (f_diff ω)) p]
      · linarith [le_self_pow₀ h1 (by omega : p ≠ 0)])
  have hL1 : ∫ ω, |f_diff ω| ∂μ ≤ B ^ (1 / (p : ℝ)) :=
    integral_abs_le_rpow_inv_nat hp hB hf1_int hfp_int ((integral_mono hfp_int hInt hpt).trans hΦ)
  have hmarkov : μ.real {ω | η < |f_diff ω|} ≤ B ^ (1 / (p : ℝ)) / η := by
    have hm_le : η * μ.real {ω | η < |f_diff ω|} ≤ ∫ ω, |f_diff ω| ∂μ :=
      (by rw [setIntegral_const, smul_eq_mul, mul_comm] : η * μ.real _ = _).trans_le
        ((setIntegral_mono_on (integrable_const _).integrableOn hf1_int.integrableOn
          (measurableSet_lt measurable_const hf_abs_m) fun _ hω ↦ hω.le).trans
          (setIntegral_le_integral hf1_int (.of_forall fun _ ↦ abs_nonneg _)))
    exact ((le_div_iff₀' hη).mpr hm_le).trans (div_le_div_of_nonneg_right hL1 hη.le)
  let S_y (y : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) := {A | realSortedEigenvalues A i ≤ y}
  have hSy_m (y : ℝ) : MeasurableSet (S_y y) :=
    measurableSet_le ((measurable_pi_apply i).comp (measurable_realSortedEigenvalues N))
      measurable_const
  have hlawH (y : ℝ) : μ.real {ω | realSortedEigenvalues (coupledOUH T M M ω) i ≤ y} =
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ T)).real
        {z | realSortedEigenvalues (symmRealMatrixOfCoords z) i ≤ y} := by
    change μ.real (coupledOUH T M M ⁻¹' S_y y) = _
    rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUH T M M) (hSy_m y),
      law_coupledOUH hS₀ hT0.le hM M le_rfl, mul_div_cancel₀ T (Nat.cast_pos.mpr hM).ne',
      Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable (hSy_m y),
      ← measureReal_def]; rfl
  have hlawW (y : ℝ) : μ.real {ω | realSortedEigenvalues (coupledOUW T M M ω) i ≤ y} =
      (gaussianMatrixMeasure N).real {g | realSortedEigenvalues (goeScaledMatrix N g) i ≤ y} := by
    change μ.real (coupledOUW T M M ⁻¹' S_y y) = _
    rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUW T M M) (hSy_m y),
      law_coupledOUW S₀ hT0.le hM M le_rfl,
      Measure.map_apply (measurable_goeScaledMatrix N) (hSy_m y), ← measureReal_def]; rfl
  refine ⟨?_, ?_⟩
  · rw [← hlawH x, ← hlawW (x + η)]
    have hsub : {ω | realSortedEigenvalues (coupledOUH T M M ω) i ≤ x} ⊆
        {ω | realSortedEigenvalues (coupledOUW T M M ω) i ≤ x + η} ∪
        {ω | η < |f_diff ω|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hnot
      dsimp only [f_diff] at hnot; linarith [(abs_le.mp hnot.2).1]
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  · rw [← hlawW (x - η), ← hlawH x]
    have hsub : {ω | realSortedEigenvalues (coupledOUW T M M ω) i ≤ x - η} ⊆
        {ω | realSortedEigenvalues (coupledOUH T M M ω) i ≤ x} ∪
        {ω | η < |f_diff ω|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hnot
      dsimp only [f_diff] at hnot; linarith [(abs_le.mp hnot.2).2]
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-! ### 4. Five-Stage (`K = 5`) Instantiation and Discrete Dyson Edge Relaxation -/

private lemma moser_stage_advance {N m L : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    (hL : 1 ≤ L) {S₀ : Matrix (Fin N) (Fin N) ℝ} {b T C_gap ρ M_256 p_bad ε : ℝ}
    {B_prev drift Z_max δ_err : ℝ}
    (hb : 0 < b) (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hC : 0 < C_gap) (hρ0 : 0 < ρ)
    (hε : 0 < ε) (hBprev : 0 < B_prev) (hdrift : 0 < drift)
    (hZmax1 : 1 ≤ Z_max) (hZ_le_max : B_prev + drift ≤ Z_max) (hδ_nn : 0 ≤ δ_err)
    (hcross : ρ * (Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)))) ^ 2 ≤
      dysonCrossoverConst C_gap * T ^ 2)
    (hh_T20 : T / ((5 * L : ℕ) : ℝ) ≤ T / 20)
    (hh_κmax : T / ((5 * L : ℕ) : ℝ) *
      (32 * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)) ≤ 1)
    (hδ_cap : δ_err ≤ min (ε / 4)
      (min ((min 1 (ε / 4)) ^ 2 * (dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_max) / 2)
        ((ε / 4) * (dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)) / 2)))
    (hQ_drift : (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ (2 ^ (6 - m)) * drift ≤ ε / 2)
    (hprev : ∫ ω, dysonMomentPow (2 ^ (m - 1)) (2 ^ (7 - m)) (fun j ↦
      realSortedEigenvalues (coupledOUH T (5 * L) ((m - 1) * L) ω) j -
        realSortedEigenvalues (coupledOUW T (5 * L) ((m - 1) * L) ω) j)
      ∂coupledOUMeasure S₀ (5 * L) ≤ B_prev)
    (hstep_m : ∀ j < L,
      let M := 5 * L; let h := T / (M : ℝ); let μ := coupledOUMeasure S₀ M
      let q : ℕ := 2 ^ m; let s : ℕ := 2 ^ (6 - m); let α := 1 / (3 * (s : ℝ))
      let Z_bd := B_prev + drift
      let κ := (s : ℝ) * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
      let γ := (s : ℝ) * dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α
      let B := (2 / (N : ℝ)) ^ s * Z_bd + (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad)
      let Φ_k := ∫ ω, dysonMomentPow q s (fun j' ↦
        realSortedEigenvalues (coupledOUH T M ((m - 1) * L + j) ω) j' -
          realSortedEigenvalues (coupledOUW T M ((m - 1) * L + j) ω) j') ∂μ
      let Φ_s := ∫ ω, dysonMomentPow q s (fun j' ↦
        realSortedEigenvalues (coupledOUH T M ((m - 1) * L + j + 1) ω) j' -
          realSortedEigenvalues (coupledOUW T M ((m - 1) * L + j + 1) ω) j') ∂μ
      let u := max 0 (Φ_k - B)
      Φ_s ≤ Φ_k - h * min (κ * u) (γ * u ^ (1 + α)) + h * δ_err) :
    ∫ ω, dysonMomentPow (2 ^ m) (2 ^ (6 - m)) (fun j' ↦
      realSortedEigenvalues (coupledOUH T (5 * L) (m * L) ω) j' -
        realSortedEigenvalues (coupledOUW T (5 * L) (m * L) ω) j')
      ∂coupledOUMeasure S₀ (5 * L) ≤
      (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ (2 ^ (6 - m)) * B_prev +
        (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad) + ε := by
  let M : ℕ := 5 * L; have hM : 1 ≤ M := by omega
  let h : ℝ := T / (M : ℝ); have hh0 : 0 < h := div_pos hT0 (Nat.cast_pos.mpr hM)
  have hh1 : h ≤ 1 := by linarith
  let Z_bd : ℝ := B_prev + drift; have hZ_bd : 0 < Z_bd := add_pos hBprev hdrift
  let s : ℕ := 2 ^ (6 - m); let α : ℝ := 1 / (3 * (s : ℝ))
  let κ : ℝ := (s : ℝ) * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
  let γ : ℝ := (s : ℝ) * dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α
  let κ_min : ℝ := dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
  let γ_min : ℝ := dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_max
  let e4 : ℝ := min 1 (ε / 4)
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hs1' : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
  have hs32 : s ≤ 32 := (Nat.pow_le_pow_right (by norm_num) (by omega : 6 - m ≤ 5)).trans_eq
    (by norm_num)
  have hκ_min : 0 < κ_min := by dsimp only [κ_min]; have := dysonKappaConst_pos hC; positivity
  have hγ_min : 0 < γ_min := by dsimp only [γ_min]; have := dysonGammaConst_pos hC; positivity
  have he4_pos : 0 < e4 := lt_min zero_lt_one (by positivity)
  have hhκ : h * κ ≤ 1 := by
    have hκ_le : κ ≤ 32 * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2) := by
      have hs32' : (s : ℝ) ≤ 32 := by exact_mod_cast hs32
      have := dysonKappaConst_pos hC; dsimp only [κ]; gcongr
    exact (mul_le_mul_of_nonneg_left hκ_le hh0.le).trans hh_κmax
  let f : ℕ → ℝ := fun j ↦ ∫ ω, dysonMomentPow (2 ^ m) (2 ^ (6 - m)) (fun j' ↦
    realSortedEigenvalues (coupledOUH T M ((m - 1) * L + j) ω) j' -
      realSortedEigenvalues (coupledOUW T M ((m - 1) * L + j) ω) j') ∂coupledOUMeasure S₀ M
  have hf0 : f 0 ≤ Z_bd := by
    have hqs_prev : 2 * 2 ^ (m - 1) * 2 ^ (7 - m) = 128 := by
      rw [mul_assoc, ← pow_add, show m - 1 + (7 - m) = 6 by omega]; norm_num
    have hqs_curr : 2 * 2 ^ m * 2 ^ (6 - m) = 128 := by
      rw [mul_assoc, ← pow_add, show m + (6 - m) = 6 by omega]; norm_num
    have hkm : (m - 1) * L ≤ M := Nat.mul_le_mul_right L (by omega)
    obtain ⟨hi_prev, _⟩ := dysonMomentPow_coupledOU_integrable hqs_prev hb hS₀ hT0.le hM hkm
    obtain ⟨hi_curr, _⟩ := dysonMomentPow_coupledOU_integrable hqs_curr hb hS₀ hT0.le hM hkm
    have hle_prev : f 0 ≤ ∫ ω, dysonMomentPow (2 ^ (m - 1)) (2 ^ (7 - m)) (fun j' ↦
        realSortedEigenvalues (coupledOUH T M ((m - 1) * L) ω) j' -
          realSortedEigenvalues (coupledOUW T M ((m - 1) * L) ω) j') ∂coupledOUMeasure S₀ M := by
      dsimp only [f]; rw [add_zero]
      exact integral_mono hi_curr hi_prev fun ω ↦ by
        rw [show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', show m - 1 + 1 = m by omega],
          show 2 ^ (7 - m) = 2 * 2 ^ (6 - m) by rw [← pow_succ', show 6 - m + 1 = 7 - m by omega]]
        exact dysonMomentPow_le_prev _
    dsimp only [Z_bd]; linarith
  have hrec : ∀ j < L, f (j + 1) ≤ f j -
      h * min (κ * max 0 (f j - ((2 / (N : ℝ)) ^ s * Z_bd +
          (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad))))
        (γ * (max 0 (f j - ((2 / (N : ℝ)) ^ s * Z_bd +
          (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad)))) ^ (1 + α)) + h * δ_err := fun j hj ↦ by
    simpa only [f, show (m - 1) * L + (j + 1) = (m - 1) * L + j + 1 by omega] using hstep_m j hj
  have hsub := moser_subinterval_riccati_bound (K := 5) (s := s)
    (E_bad := (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad))
    hN (by norm_num) hs1 hL hT0 (by norm_num; linarith) hC hρ0 (by positivity) hZ_bd hδ_nn
    (by rw [dysonCrossoverConst_def] at hcross; convert hcross using 4; norm_num)
    (by convert hh_T20 using 2; norm_num) hhκ hf0 hrec
  have hα1 : α ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 3 * (s : ℝ))).mpr (by linarith)
  have hκ_ge : κ_min ≤ κ := by
    have := mul_le_mul_of_nonneg_right hs1' hκ_min.le; dsimp only [κ_min, κ] at this ⊢; linarith
  have hγ_ge : γ_min ≤ γ := by
    have hZa : Z_bd ^ α ≤ Z_max :=
      (Real.rpow_le_rpow hZ_bd.le hZ_le_max (by dsimp only [α]; positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hZmax1 hα1).trans_eq (Real.rpow_one _))
    dsimp only [γ_min, γ]
    have h1 := div_le_div_of_nonneg_left (a := dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3))
      (by have := dysonGammaConst_pos hC; positivity) (Real.rpow_pos_of_pos hZ_bd _) hZa
    have h2 : 0 ≤ dysonGammaConst C_gap * ((N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α) := by
      have := dysonGammaConst_pos hC; positivity
    rw [mul_div_assoc, mul_div_assoc] at h1 ⊢; nlinarith
  have ht1 : 2 * δ_err / κ ≤ ε / 4 := by
    have h1 : δ_err ≤ (ε / 4) * κ_min / 2 :=
      hδ_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc 2 * δ_err / κ ≤ ((ε / 4) * κ_min) / κ_min :=
          div_le_div₀ (by positivity) (by linarith) hκ_min hκ_ge
      _ = ε / 4 := mul_div_cancel_right₀ _ hκ_min.ne'
  have ht2 : (2 * δ_err / γ) ^ (1 / (1 + α)) ≤ ε / 4 := by
    have h1 : δ_err ≤ e4 ^ 2 * γ_min / 2 :=
      hδ_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hbase : 2 * δ_err / γ ≤ e4 ^ 2 := by
      calc 2 * δ_err / γ ≤ (e4 ^ 2 * γ_min) / γ_min :=
            div_le_div₀ (by positivity) (by linarith) hγ_min hγ_ge
        _ = e4 ^ 2 := mul_div_cancel_right₀ _ hγ_min.ne'
    have hexp_ge : (1 : ℝ) / 2 ≤ 1 / (1 + α) :=
      one_div_le_one_div_of_le (by dsimp only [α]; positivity) (by linarith)
    calc (2 * δ_err / γ) ^ (1 / (1 + α))
        ≤ (e4 ^ 2) ^ (1 / (1 + α)) :=
          Real.rpow_le_rpow
            (by dsimp only [γ]; have := dysonGammaConst_pos hC; positivity)
            hbase (by dsimp only [α]; positivity)
      _ ≤ (e4 ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (pow_pos he4_pos 2)
            (pow_le_one₀ he4_pos.le (min_le_left _ _)) hexp_ge
      _ = e4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul he4_pos.le]; norm_num
      _ ≤ ε / 4 := min_le_right _ _
  have ht3 : h * δ_err ≤ ε / 4 :=
    (mul_le_mul hh1 (hδ_cap.trans (min_le_left _ _)) hδ_nn zero_le_one).trans_eq (one_mul _)
  have hmax : max ((2 * δ_err / γ) ^ (1 / (1 + α))) (2 * δ_err / κ) ≤ ε / 4 := max_le ht2 ht1
  have hfL : f L = ∫ ω, dysonMomentPow (2 ^ m) (2 ^ (6 - m)) (fun j' ↦
      realSortedEigenvalues (coupledOUH T M (m * L) ω) j' -
        realSortedEigenvalues (coupledOUW T M (m * L) ω) j') ∂coupledOUMeasure S₀ M := by
    have heq : (m - 1) * L + L = m * L := by
      rw [show (m - 1) * L + L = (m - 1 + 1) * L by ring, Nat.sub_add_cancel hm1]
    simp only [f, heq]
  have hZ_eq : (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ s * Z_bd =
      (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ s * B_prev +
      (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ s * drift := by dsimp only [Z_bd]; ring
  rw [← hfL]; simp only [Nat.cast_ofNat] at hsub
  dsimp only [s, α, κ, γ, h, M] at hmax ht3 hZ_eq hsub
  linarith only [hsub, hZ_eq, hQ_drift, hmax, ht3]

private lemma coupledOU_five_stage_bound {N : ℕ} (hN : 2 ≤ N)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS₀ : ∀ i j : Fin N, a ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T C_gap ρ M_256 p_bad L₂ ε : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hC : 0 < C_gap) (hρ0 : 0 < ρ) (hρC : ρ ≤ C_gap) (hM256 : 0 ≤ M_256)
    (_hpbad : 0 ≤ p_bad) (hL₂ : 0 ≤ L₂) (hε : 0 < ε)
    (hcross : ρ * (Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)))) ^ 2 ≤
      dysonCrossoverConst C_gap * T ^ 2)
    (hMomH : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256
        ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ M_256)
    (hMomW : ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N ≤ M_256)
    (hRigH : ∀ t ∈ Set.Icc 0 T,
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real
        {x | symmRealMatrixOfCoords x ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad)
    (hRigW : (gaussianMatrixMeasure N).real
      {g | goeScaledMatrix N g ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad)
    (hInit : ∫ p : (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ),
      dysonMomentPow 1 64 (fun i ↦
        realSortedEigenvalues (symmRealMatrixOfCoords p.1) i -
          realSortedEigenvalues (goeScaledMatrix N p.2) i)
      ∂((gaussEnsembleMeasure S₀).prod (gaussianMatrixMeasure N)) ≤ L₂ ^ 128) :
    let Q := dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)
    let K_M := dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
      T ^ (-(3 : ℝ) / 2 + 3 / 64)
    let K_E := (5 * (1 + Q ^ 62)) ^ ((1 : ℝ) / 128)
    ∃ (M : ℕ) (_ : 1 ≤ M) (B₅ : ℝ) (_ : 0 < B₅),
      (∫ ω, dysonMomentPow 32 2 (fun j ↦
        realSortedEigenvalues (coupledOUH T M M ω) j -
          realSortedEigenvalues (coupledOUW T M M ω) j) ∂coupledOUMeasure S₀ M ≤ B₅) ∧
      B₅ ^ ((1 : ℝ) / 128) ≤ K_M * L₂ + dysonBadErrTerm C_gap N T M_256 p_bad +
        (K_M + K_E) * ε ^ ((1 : ℝ) / 128) := by
  intro Q K_M K_E
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hS₀_nn : ∀ i' j' : Fin N, 0 ≤ S₀ i' j' ∧ S₀ i' j' ≤ b := fun i' j' ↦
    ⟨ha.le.trans (hS₀ i' j').1, (hS₀ i' j').2⟩
  obtain ⟨h₀_m, hh₀_m, C_m, hCm, hstep_m⟩ :=
    coupledOU_step_error_bound (θ := (3 : ℝ) / 10) (η := (1 : ℝ) / 20)
      hN ha hab hS₀ hT0 hT1 hM256 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hMomH hMomW
  obtain ⟨h₀_n, hh₀_n, C_n, hCn, hstep_n⟩ :=
    coupledOU_step_moment_le (η := (1 : ℝ) / 20) hN ha hab hS₀ hT0 hT1 hC hρ0 hρC hM256
      (by norm_num) (by norm_num) hMomH hMomW hRigH hRigW
  have hQ_pos : 0 < Q := by dsimp only [Q]; have := dysonStepConst_pos hC; positivity
  let E₀ : ℝ := (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad)
  have hE₀_nn : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hQ_pow_le (k : ℕ) (hk : k ≤ 62) : Q ^ k ≤ 1 + Q ^ 62 := by
    rcases le_total Q 1 with hQ1 | hQ1
    · exact (pow_le_one₀ hQ_pos.le hQ1).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hQ1 hk).trans (le_add_of_nonneg_left zero_le_one)
  let B₀ : ℝ := L₂ ^ 128 + ε; let B₁ : ℝ := Q ^ 32 * B₀ + E₀ + ε
  let B₂ : ℝ := Q ^ 16 * B₁ + E₀ + ε; let B₃ : ℝ := Q ^ 8 * B₂ + E₀ + ε
  let B₄ : ℝ := Q ^ 4 * B₃ + E₀ + ε; let B₅ : ℝ := Q ^ 2 * B₄ + E₀ + ε
  have hB₀ : 0 < B₀ := by positivity
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hB₃ : 0 < B₃ := by positivity
  have hB₄ : 0 < B₄ := by positivity
  have hB₅ : 0 < B₅ := by positivity
  let drift : ℝ := ε / (2 * (1 + Q ^ 62)); have hdrift_pos : 0 < drift := by positivity
  let Z_max : ℝ := max 1 (max (B₀ + drift) (max (B₁ + drift) (max (B₂ + drift)
    (max (B₃ + drift) (B₄ + drift)))))
  have hZ_max_ge1 : 1 ≤ Z_max := le_max_left _ _
  let κ_max : ℝ := 32 * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
  let κ_min : ℝ := dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
  let γ_min : ℝ := dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_max
  have hκ_max : 0 < κ_max := by dsimp only [κ_max]; have := dysonKappaConst_pos hC; positivity
  have hκ_min : 0 < κ_min := by dsimp only [κ_min]; have := dysonKappaConst_pos hC; positivity
  have hγ_min : 0 < γ_min := by dsimp only [γ_min]; have := dysonGammaConst_pos hC; positivity
  let η_cap : ℝ := min (ε / 4) (min ((min 1 (ε / 4)) ^ 2 * γ_min / 2) ((ε / 4) * κ_min / 2))
  have hη_cap : 0 < η_cap := lt_min (by positivity) (lt_min (by
    have : 0 < min 1 (ε / 4) := lt_min zero_lt_one (by positivity); positivity) (by positivity))
  let h_req : ℝ := min (min h₀_m h₀_n) (min (min (T / 20) (1 / κ_max))
    (min ((drift / (T * C_m)) ^ (20 : ℕ)) ((η_cap / C_n) ^ (20 : ℕ))))
  have hh_req : 0 < h_req := lt_min (lt_min hh₀_m hh₀_n)
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (T / (5 * h_req))
  let L : ℕ := max 1 L₀; have hL : 1 ≤ L := le_max_left _ _
  let M : ℕ := 5 * L; have hM : 1 ≤ M := by omega
  let h : ℝ := T / (M : ℝ); have hh0 : 0 < h := div_pos hT0 (Nat.cast_pos.mpr hM)
  have hh_le_req : h ≤ h_req := by
    have hL_gt : T / (5 * h_req) < (L : ℝ) :=
      lt_of_lt_of_le hL₀ (by exact_mod_cast le_max_right 1 L₀)
    have hM_gt : T / h_req < (M : ℝ) := by
      dsimp only [M]; push_cast; rw [div_lt_iff₀ (by positivity)] at hL_gt
      rw [div_lt_iff₀ hh_req]; linarith
    dsimp only [h]; rw [div_le_iff₀ (Nat.cast_pos.mpr hM)]
    rw [div_lt_iff₀ hh_req] at hM_gt; linarith
  have hh_le_m : h ≤ h₀_m := hh_le_req.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh_le_n : h ≤ h₀_n := hh_le_req.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh_le_T20 : h ≤ T / 20 :=
    hh_le_req.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hh_le_κmax : h * κ_max ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (hh_le_req.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      hκ_max.le).trans_eq (one_div_mul_cancel hκ_max.ne')
  have hh_drift : T * C_m * h ^ ((1 : ℝ) / 20) ≤ drift := by
    have h2 := Real.rpow_le_rpow hh0.le
      (hh_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hδ_err_le : C_n * h ^ ((1 : ℝ) / 20) ≤ η_cap := by
    have h2 := Real.rpow_le_rpow hh0.le
      (hh_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2
    exact (mul_le_mul_of_nonneg_left h2 hCn.le).trans_eq (mul_div_cancel₀ _ hCn.ne')
  let μ := coupledOUMeasure S₀ M
  let Φ (m k : ℕ) : ℝ := ∫ ω, dysonMomentPow (2 ^ m) (2 ^ (6 - m)) (fun j ↦
    realSortedEigenvalues (coupledOUH T M k ω) j -
      realSortedEigenvalues (coupledOUW T M k ω) j) ∂μ
  have hmono (m : ℕ) (hm5 : m ≤ 5) (k₀ : ℕ) :
      ∀ j, k₀ + j ≤ M → Φ m (k₀ + j) ≤ Φ m k₀ + (j : ℝ) * h * (C_m * h ^ ((1 : ℝ) / 20)) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hqs : 2 * 2 ^ m * 2 ^ (6 - m) = 128 := by
        rw [mul_assoc, ← pow_add, show m + (6 - m) = 6 by omega]; norm_num
      obtain ⟨_, _, _, _, _, hstep1, _⟩ := hstep_m M hM hh_le_m (2 ^ m) (2 ^ (6 - m))
        Nat.one_le_two_pow Nat.one_le_two_pow hqs (k₀ + j) (by omega)
      have hih := ih (by omega)
      rw [show k₀ + (j + 1) = k₀ + j + 1 by omega, Nat.cast_add, Nat.cast_one,
        show ((j : ℝ) + 1) * h * (C_m * h ^ ((1 : ℝ) / 20)) =
          (j : ℝ) * h * (C_m * h ^ ((1 : ℝ) / 20)) + h * (C_m * h ^ ((1 : ℝ) / 20)) by ring]
      dsimp only [Φ, μ, h] at hih ⊢; linarith only [hstep1, hih]
  have hΦ0 : Φ 0 0 ≤ B₀ := by
    let proj : CoupledOUSpace N M → (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) := fun ω ↦ (ω.1, ω.2.1)
    have hproj_m : Measurable proj := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hlaw : μ.map proj = (gaussEnsembleMeasure S₀).prod (gaussianMatrixMeasure N) := by
      dsimp only [μ]; rw [coupledOUMeasure_def]
      change Measure.map (Prod.map id Prod.fst) _ = _
      rw [← Measure.map_prod_map (gaussEnsembleMeasure S₀)
        ((gaussianMatrixMeasure N).prod (Measure.pi fun _ : Fin M ↦ gaussianMatrixMeasure N))
        measurable_id measurable_fst, Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]
    let g0 : (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) → ℝ := fun p ↦
      dysonMomentPow 1 64 (fun j ↦ realSortedEigenvalues (symmRealMatrixOfCoords p.1) j -
        realSortedEigenvalues (goeScaledMatrix N p.2) j)
    have hg0_m : Measurable g0 := by
      dsimp only [g0]; simp_rw [dysonMomentPow_def]
      exact (Finset.measurable_sum _ fun j _ ↦
        ((((measurable_pi_apply j).comp ((measurable_realSortedEigenvalues N).comp
          ((continuous_symmRealMatrixOfCoords N).measurable.comp measurable_fst))).sub
        ((measurable_pi_apply j).comp ((measurable_realSortedEigenvalues N).comp
          ((measurable_goeScaledMatrix N).comp measurable_snd)))).pow_const 2)).pow_const 64
    have h0_eq : Φ 0 0 = ∫ p, g0 p ∂((gaussEnsembleMeasure S₀).prod (gaussianMatrixMeasure N)) := by
      rw [← hlaw, integral_map hproj_m.aemeasurable hg0_m.aestronglyMeasurable]
      simp only [Φ, g0, proj, pow_zero, Nat.sub_zero, show (2 : ℕ) ^ 6 = 64 by norm_num,
        coupledOUH_zero, coupledOUW_zero]
    rw [h0_eq]; dsimp only [B₀, g0]; linarith
  have hrun (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) {B_prev : ℝ} (hBp : 0 < B_prev)
      (hZmax_le : B_prev + drift ≤ Z_max) (hprev : Φ (m - 1) ((m - 1) * L) ≤ B_prev) :
      Φ m (m * L) ≤ Q ^ (2 ^ (6 - m)) * B_prev + E₀ + ε := by
    have hidx (j : ℕ) (hj : j < L) : (m - 1) * L + j < M := by
      have hle : (m - 1) * L + L ≤ 5 * L := by
        rw [show (m - 1) * L + L = (m - 1 + 1) * L by ring, Nat.sub_add_cancel hm1]
        exact Nat.mul_le_mul_right L hm5
      dsimp only [M]; omega
    have hZ_all : ∀ j < L, ∫ ω, dysonMomentPow (2 ^ (m - 1)) (2 ^ (7 - m)) (fun j' ↦
        realSortedEigenvalues (coupledOUH T (5 * L) ((m - 1) * L + j) ω) j' -
          realSortedEigenvalues (coupledOUW T (5 * L) ((m - 1) * L + j) ω) j')
        ∂coupledOUMeasure S₀ (5 * L) ≤ B_prev + drift := fun j hj ↦ by
      have hm_step := hmono (m - 1) (by omega) ((m - 1) * L) j (hidx j hj).le
      have hjl : (j : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ M) : (j : ℝ) ≤ (M : ℝ))
          (by positivity)).trans_eq (mul_div_cancel₀ T (Nat.cast_pos.mpr hM).ne')
      have hdrift_j : (j : ℝ) * h * (C_m * h ^ ((1 : ℝ) / 20)) ≤ drift := by
        have := mul_le_mul_of_nonneg_right hjl (show 0 ≤ C_m * h ^ ((1 : ℝ) / 20) by positivity)
        linarith
      have hbd : Φ (m - 1) ((m - 1) * L + j) ≤ B_prev + drift := by
        linarith only [hm_step, hprev, hdrift_j]
      simpa only [Φ, μ, M, show 6 - (m - 1) = 7 - m by omega] using hbd
    have hQ_drift : Q ^ (2 ^ (6 - m)) * drift ≤ ε / 2 := by
      have hs62 : 2 ^ (6 - m) ≤ 62 := by
        have : 2 ^ (6 - m) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      exact (mul_le_mul_of_nonneg_right (hQ_pow_le _ hs62) hdrift_pos.le).trans_eq
        (by dsimp only [drift]; field_simp [show (1 + Q ^ 62 : ℝ) ≠ 0 by positivity])
    exact moser_stage_advance hN hm1 hm5 hL hb hS₀_nn hT0 hT1 hC hρ0 hε hBp hdrift_pos
      hZ_max_ge1 hZmax_le (by positivity) hcross hh_le_T20 hh_le_κmax hδ_err_le hQ_drift
      (by simpa only [Φ, μ, M, show 6 - (m - 1) = 7 - m by omega] using hprev) fun j hj ↦
      hstep_n M hM hh_le_n m hm1 hm5 ((m - 1) * L + j) (hidx j hj) (add_pos hBp hdrift_pos)
        (hZ_all j hj)
  have hΦ1 : Φ 1 (1 * L) ≤ B₁ :=
    hrun 1 (by omega) (by omega) hB₀ (le_max_of_le_right (le_max_left _ _)) (by simpa using hΦ0)
  have hΦ2 : Φ 2 (2 * L) ≤ B₂ := hrun 2 (by omega) (by omega) hB₁
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hΦ1
  have hΦ3 : Φ 3 (3 * L) ≤ B₃ := hrun 3 (by omega) (by omega) hB₂
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) hΦ2
  have hΦ4 : Φ 4 (4 * L) ≤ B₄ := hrun 4 (by omega) (by omega) hB₃
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))) hΦ3
  have hΦ5 : Φ 5 M ≤ B₅ := hrun 5 (by omega) (by omega) hB₄
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))) hΦ4
  let Bseq : ℕ → ℝ
    | 0 => B₀ | 1 => B₁ | 2 => B₂ | 3 => B₃ | 4 => B₄ | _ => B₅
  have hchain := moser_dyadic_affine_chain (K := 5) (N := (N : ℝ)) (T := T)
    (C_step := dysonStepConst C_gap) (E₀ := E₀) (L₂ := L₂) (ε := ε) (B := Bseq)
    (by norm_num) (by positivity) hT0 (dysonStepConst_pos hC) hE₀_nn hL₂ hε hB₅.le
    (by dsimp only [Bseq, B₀]; norm_num)
    (fun m hm1 hm5 ↦ by
      interval_cases m <;> dsimp only [Bseq, B₁, B₂, B₃, B₄, B₅, Q] <;> norm_num)
  have hKM_eq : (((5 : ℕ) : ℝ) ^ 3 * dysonStepConst C_gap) ^
        ((1 : ℝ) / 2 - 1 / ((2 ^ (5 + 1) : ℕ) : ℝ)) *
      ((N : ℝ) * T ^ 3) ^ (-((1 : ℝ) / 2 - 1 / ((2 ^ (5 + 1) : ℕ) : ℝ))) = K_M := by
    dsimp only [K_M]
    rw [dysonMoserConst_def, Real.mul_rpow (Nat.cast_nonneg N) (by positivity),
      ← Real.rpow_natCast T 3, ← Real.rpow_mul hT0.le]
    norm_num; ring
  have hchain' : B₅ ^ ((1 : ℝ) / 128) ≤ K_M * L₂ + dysonBadErrTerm C_gap N T M_256 p_bad +
      (K_M + K_E) * ε ^ ((1 : ℝ) / 128) := by
    dsimp only at hchain; rw [hKM_eq] at hchain
    have hKE : (((5 : ℕ) : ℝ) * (1 + (dysonStepConst C_gap /
          ((N : ℝ) * (T / ((5 : ℕ) : ℝ)) ^ 3)) ^ (2 ^ (5 + 1) - 2))) ^
        (1 / ((2 ^ (5 + 2) : ℕ) : ℝ)) = K_E := by dsimp only [K_E, Q]; norm_num
    have hBad : (((5 : ℕ) : ℝ) * (1 + (dysonStepConst C_gap /
          ((N : ℝ) * (T / ((5 : ℕ) : ℝ)) ^ 3)) ^ (2 ^ (5 + 1) - 2)) * E₀) ^
        (1 / ((2 ^ (5 + 2) : ℕ) : ℝ)) = dysonBadErrTerm C_gap N T M_256 p_bad := by
      rw [dysonBadErrTerm_def]; dsimp only [E₀]; norm_num
    rw [hKE, hBad] at hchain
    simpa only [Bseq, show (1 : ℝ) / ((2 ^ (5 + 2) : ℕ) : ℝ) = (1 : ℝ) / 128 by norm_num]
      using hchain
  refine ⟨M, hM, B₅, hB₅, by simpa only [Φ, μ, show (2 : ℕ) ^ 5 = 32 by norm_num,
    show (2 : ℕ) ^ (6 - 5) = 2 by norm_num] using hΦ5, hchain'⟩

/-- **Five-stage discrete Dyson edge relaxation theorem**: instantiating
`coupledOU_step_moment_le`, `moser_subinterval_riccati_bound`, `moser_dyadic_affine_chain`, and
`coupledOU_markov_cdf_bound` at `K = 5` (`2^(K + 2) = 128`, `256`-th operator-norm moments,
`0 < T ≤ 1`), under edge rigidity with failure probability `p_bad`, initial `L^128`
eigenvalue-profile bound `L₂`, and the Moser crossover condition
`ρ (log max(1, N ρ^(3/2)))^2 ≤ dysonCrossoverConst C_gap * T^2`, every eigenvalue `λ_i` (in
particular the top edge `i = 0`) of the OU-evolved Gaussian ensemble at time `T` satisfies
two-sided CDF comparison against GOE with explicit
`O(N^(-1/2 + 1/64) T^(-3/2 + 3/64) L₂ + dysonBadErrTerm)` error. -/
public theorem discrete_dyson_edge_relaxation {N : ℕ} (hN : 2 ≤ N)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS₀ : ∀ i j : Fin N, a ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T C_gap ρ M_256 p_bad L₂ : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hC : 0 < C_gap) (hρ0 : 0 < ρ) (hρC : ρ ≤ C_gap) (hM256 : 0 ≤ M_256)
    (hpbad : 0 ≤ p_bad) (hL₂ : 0 ≤ L₂)
    (hcross : ρ * (Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)))) ^ 2 ≤
      dysonCrossoverConst C_gap * T ^ 2)
    (hMomH : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256
        ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ M_256)
    (hMomW : ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N ≤ M_256)
    (hRigH : ∀ t ∈ Set.Icc 0 T,
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real
        {x | symmRealMatrixOfCoords x ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad)
    (hRigW : (gaussianMatrixMeasure N).real
      {g | goeScaledMatrix N g ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad)
    (hInit : ∫ p : (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ),
      dysonMomentPow 1 64 (fun i ↦
        realSortedEigenvalues (symmRealMatrixOfCoords p.1) i -
          realSortedEigenvalues (goeScaledMatrix N p.2) i)
      ∂((gaussEnsembleMeasure S₀).prod (gaussianMatrixMeasure N)) ≤ L₂ ^ 128)
    (i : Fin N) (x η : ℝ) (hη : 0 < η) :
    let err := (dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
        T ^ (-(3 : ℝ) / 2 + 3 / 64) * L₂ +
      dysonBadErrTerm C_gap N T M_256 p_bad) / η
    (gaussEnsembleMeasure (ouVarianceMatrix S₀ T)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) i ≤ x} ≤
      (gaussianMatrixMeasure N).real
        {g | realSortedEigenvalues (goeScaledMatrix N g) i ≤ x + η} + err ∧
    (gaussianMatrixMeasure N).real
        {g | realSortedEigenvalues (goeScaledMatrix N g) i ≤ x - η} ≤
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ T)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) i ≤ x} + err := by
  intro err
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hS₀_nn : ∀ i' j' : Fin N, 0 ≤ S₀ i' j' ∧ S₀ i' j' ≤ b := fun i' j' ↦
    ⟨ha.le.trans (hS₀ i' j').1, (hS₀ i' j').2⟩
  let Q : ℝ := dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)
  let K_M : ℝ := dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
    T ^ (-(3 : ℝ) / 2 + 3 / 64)
  let K_E : ℝ := (5 * (1 + Q ^ 62)) ^ ((1 : ℝ) / 128)
  have hQ_pos : 0 < Q := by dsimp only [Q]; have := dysonStepConst_pos hC; positivity
  have hKM_pos : 0 < K_M := by dsimp only [K_M]; have := dysonMoserConst_pos hC; positivity
  have hKE_pos : 0 < K_E := by dsimp only [K_E]; positivity
  have h_eps (ε_goal : ℝ) (hε_goal : 0 < ε_goal) :
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ T)).real
          {y | realSortedEigenvalues (symmRealMatrixOfCoords y) i ≤ x} ≤
        (gaussianMatrixMeasure N).real
          {g | realSortedEigenvalues (goeScaledMatrix N g) i ≤ x + η} + err + ε_goal ∧
      (gaussianMatrixMeasure N).real
          {g | realSortedEigenvalues (goeScaledMatrix N g) i ≤ x - η} ≤
        (gaussEnsembleMeasure (ouVarianceMatrix S₀ T)).real
          {y | realSortedEigenvalues (symmRealMatrixOfCoords y) i ≤ x} + err + ε_goal := by
    let ε : ℝ := (ε_goal * η / (K_M + K_E)) ^ (128 : ℕ)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hε_rpow : (K_M + K_E) * ε ^ ((1 : ℝ) / 128) / η = ε_goal := by
      have h1 : ε ^ ((1 : ℝ) / 128) = ε_goal * η / (K_M + K_E) := by
        dsimp only [ε]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h1]; field_simp [(add_pos hKM_pos hKE_pos).ne', hη.ne']
    obtain ⟨M, hM, B₅, hB₅, hΦ5, hB5_rpow⟩ := coupledOU_five_stage_bound hN ha hab hS₀ hT0 hT1 hC
      hρ0 hρC hM256 hpbad hL₂ hε hcross hMomH hMomW hRigH hRigW hInit
    obtain ⟨hΦ5_int, _⟩ := dysonMomentPow_coupledOU_integrable (q := 32) (s := 2) (by norm_num)
      hb hS₀_nn hT0.le hM le_rfl
    obtain ⟨hcdf1, hcdf2⟩ := coupledOU_markov_cdf_bound (q := 32) (s := 2) hM (by norm_num)
      (by norm_num) (fun i' j' ↦ (hS₀_nn i' j').1) hT0 hB₅ hΦ5_int hΦ5 i x η hη
    have herr_le : B₅ ^ (1 / ((2 * 32 * 2 : ℕ) : ℝ)) / η ≤ err + ε_goal := by
      rw [show (1 : ℝ) / ((2 * 32 * 2 : ℕ) : ℝ) = (1 : ℝ) / 128 by norm_num]
      calc B₅ ^ ((1 : ℝ) / 128) / η
          ≤ (K_M * L₂ + dysonBadErrTerm C_gap N T M_256 p_bad +
              (K_M + K_E) * ε ^ ((1 : ℝ) / 128)) / η :=
            div_le_div_of_nonneg_right hB5_rpow hη.le
        _ = err + ε_goal := by rw [add_div, hε_rpow]
    exact ⟨by linarith, by linarith⟩
  exact ⟨le_of_forall_pos_le_add fun ε hε ↦ (h_eps ε hε).1,
    le_of_forall_pos_le_add fun ε hε ↦ (h_eps ε hε).2⟩

end PaperLib.Probability.RandomMatrixUniversality
