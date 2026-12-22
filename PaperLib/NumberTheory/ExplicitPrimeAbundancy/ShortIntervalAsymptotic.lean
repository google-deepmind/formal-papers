module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyZeroDensity
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment

/-!
# Proof of Heath-Brown's Short-Interval Prime Asymptotic for `7/12 < θ ≤ 1`

This module proves `Nat.heathBrownShortIntervalPrimeAsymptotic_aux`, establishing
`Nat.HeathBrownShortIntervalPrimeAsymptotic`: for every `θ ∈ (7/12, 1]` and `ε > 0`,
`# {p ∈ (⌊x⌋, ⌊x + y⌋] : p prime} = (1 + O(ε)) y / log x` uniformly for `x^θ ≤ y ≤ x` and
sufficiently large `x`.

The proof combines:
1. The truncated explicit formula for `ψ(x₂) - ψ(x₁)` (`ZetaExplicitFormula`).
2. The Vinogradov–Korobov zero-free region (`ZetaZeroFree`).
3. Huxley's zero-density estimate `N(σ, T) ≪ T^((12/5)(1 - σ)) (log T)^B` (`HuxleyZeroDensity`).
4. Chebyshev's `|ψ(x) - θ(x)| ≤ 2 √x log x` and partial summation over primes in `(x, x + y]`.
-/

open Finset

namespace Nat

/-- `Chebyshev.psi` is invariant under replacing `u` by `⌊u⌋₊ + 1/2`. -/
private lemma psi_floor_add_half_eq (u : ℝ) :
    Chebyshev.psi ((Nat.floor u : ℝ) + 1 / 2) = Chebyshev.psi u := by
  have hfl : Nat.floor ((Nat.floor u : ℝ) + 1 / 2) = Nat.floor u := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  simp only [Chebyshev.psi, hfl]

/-- Elementary decay bound: for any `a > 0`, `γ > 0`, `B : ℝ`, and `ε > 0`, there exists `X₁ ≥ 3`
such that `(Real.log x)^B * exp(-a * (Real.log x)^γ) ≤ ε` for all `x ≥ X₁`. -/
private lemma exists_log_rpow_mul_exp_neg_rpow_le {a γ B ε : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ X₁ : ℝ, 3 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (Real.log x) ^ B * Real.exp (-a * (Real.log x) ^ γ) ≤ ε := by
  set k : ℕ := Nat.ceil (B / γ) + 1
  have hkγ : B + γ ≤ (k : ℝ) * γ := by
    have h1 : B / γ ≤ (Nat.ceil (B / γ) : ℝ) := Nat.le_ceil _
    have h2 : B ≤ (Nat.ceil (B / γ) : ℝ) * γ := (div_le_iff₀ hγ).mp h1
    dsimp only [k]; push_cast; nlinarith
  set M : ℝ := (k.factorial : ℝ) / a ^ k
  have hM_pos : 0 < M := _root_.div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos ha k)
  set U₀ : ℝ := max 2 ((M / ε) ^ (1 / γ) + 1)
  have hU₀_ge2 : 2 ≤ U₀ := le_max_left _ _
  refine ⟨Real.exp U₀, by linarith [Real.add_one_le_exp U₀], fun x hx ↦ ?_⟩
  set u : ℝ := Real.log x
  have hu_ge : U₀ ≤ u := by
    have h1 := Real.log_le_log (Real.exp_pos U₀) hx
    rwa [Real.log_exp] at h1
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hexp_le : Real.exp (-a * u ^ γ) ≤ M * u ^ (-((k : ℝ) * γ)) := by
    have harg_nn : 0 ≤ a * u ^ γ := by positivity
    have hpow := Real.pow_div_factorial_le_exp (a * u ^ γ) harg_nn k
    rw [mul_pow, ← Real.rpow_natCast (u ^ γ), ← Real.rpow_mul hu_pos.le, mul_comm γ (k : ℝ)] at hpow
    rw [show -a * u ^ γ = -(a * u ^ γ) by ring, Real.exp_neg, Real.rpow_neg hu_pos.le,
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    rw [show M = (k.factorial : ℝ) / a ^ k from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos ha k)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    linarith
  have hu_pow_le : u ^ B * u ^ (-((k : ℝ) * γ)) ≤ u ^ (-γ) := by
    rw [← Real.rpow_add hu_pos]
    exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
  have hM_uγ : M * u ^ (-γ) ≤ ε := by
    have h1 : (M / ε) ^ (1 / γ) ≤ u := by
      have : (M / ε) ^ (1 / γ) + 1 ≤ U₀ := le_max_right _ _
      linarith
    have h2 : M / ε ≤ u ^ γ := by
      calc M / ε = ((M / ε) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
        _ ≤ u ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ.le
    rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact (div_le_iff₀ hε).mp h2 |> fun h ↦ by linarith
  calc u ^ B * Real.exp (-a * u ^ γ)
      ≤ u ^ B * (M * u ^ (-((k : ℝ) * γ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = M * (u ^ B * u ^ (-((k : ℝ) * γ))) := by ring
    _ ≤ M * u ^ (-γ) := mul_le_mul_of_nonneg_left hu_pow_le hM_pos.le
    _ ≤ ε := hM_uγ

/-- Zero-sum decay for `7/12 < θ ≤ 1`: combining Vinogradov's zero-free region and Huxley's
zero-density estimate shows `∑_{|γ| ≤ T'} m(ρ) * x₁^(ρ.re - 1) ≤ ε` uniformly for `x^θ ≤ y ≤ x`
when `T = max 3 ((x / y) * (Real.log x)^3)` and `T ≤ T' ≤ T + 1`. -/
private lemma exists_zero_sum_le_of_theta {θ ε : ℝ} (hθ_gt : 7 / 12 < θ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, Real.exp 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      let T : ℝ := max 3 ((x / y) * (Real.log x) ^ 3)
      ∀ T' : ℝ, T ≤ T' → T' ≤ T + 1 →
        let x₁ : ℝ := (Nat.floor x : ℝ) + 1 / 2
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) ≤ ε := by
  classical
  obtain ⟨C₀, hC₀, hzero⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  obtain ⟨c_zf, α, hc_zf, hα_pos, hα_lt1, hzf⟩ := RiemannZeta.exists_vinogradov_zero_free_region
  obtain ⟨C_hd, B, hC_hd, hB_nn, hhd⟩ := RiemannZeta.exists_huxley_zero_density
  set η : ℝ := (1 - (12 / 5 : ℝ) * (1 - θ)) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  set c₁ : ℝ := c_zf / (2 : ℝ) ^ α
  have hc₁_pos : 0 < c₁ := by positivity
  -- Thresholds from `exists_log_rpow_mul_exp_neg_rpow_le`:
  -- (1) `2^(17/5) * (log x)^(36/5) * x^(-η) ≤ 1`
  obtain ⟨X₁, _, hX₁⟩ := exists_log_rpow_mul_exp_neg_rpow_le hη_pos zero_lt_one
    (B := (36 / 5 : ℝ)) (ε := ((2 : ℝ) ^ (17 / 5 : ℝ))⁻¹) (by positivity)
  -- (2) `(log x)^3 * x^(-1) ≤ 1/4` (gives `T' + 3 ≤ x^2`)
  obtain ⟨X₂, _, hX₂⟩ := exists_log_rpow_mul_exp_neg_rpow_le zero_lt_one zero_lt_one
    (B := (3 : ℝ)) (ε := (1 / 4 : ℝ)) (by norm_num)
  -- (3) Left-half zero sum `≤ ε/2`: `4 * √2 * C₀ * (log x)^4 * x^(1/2 - θ) ≤ ε/2`
  have hθ_half : 0 < θ - 1 / 2 := by linarith
  obtain ⟨X₃, _, hX₃⟩ := exists_log_rpow_mul_exp_neg_rpow_le hθ_half zero_lt_one
    (B := (4 : ℝ)) (ε := (ε / 2) / (4 * Real.sqrt 2 * C₀)) (by positivity)
  -- (4) Right-half zero sum `≤ ε/2`:
  -- `6 * C_hd * 2^B * (log x)^(B + 1) * exp(-η * c₁ * (log x)^(1 - α)) ≤ ε/2`
  have h1ma_pos : 0 < 1 - α := by linarith
  obtain ⟨X₄, _, hX₄⟩ := exists_log_rpow_mul_exp_neg_rpow_le (mul_pos hη_pos hc₁_pos)
    h1ma_pos (B := B + 1) (ε := (ε / 2) / (6 * C_hd * (2 : ℝ) ^ B)) (by positivity)
  -- (5) Zero-free strip width `δ = c₁ / (log x)^α ≤ 1/2`
  set U_zf : ℝ := max 4 ((2 * c₁) ^ (1 / α) + 1)
  set X₀ : ℝ := max (Real.exp U_zf) (max (max X₁ X₂) (max X₃ X₄))
  have hX₀_exp4 : Real.exp 4 ≤ X₀ :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨X₀, hX₀_exp4, ?_⟩
  intro x hx y hy_lo hy_hi T T' hT'_lo hT'_hi x₁
  have hx_expU : Real.exp U_zf ≤ x := (le_max_left _ _).trans hx
  have hx_X₁ : X₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((le_max_right _ _).trans hx)
  have hx_X₂ : X₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((le_max_right _ _).trans hx)
  have hx_X₃ : X₃ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hx)
  have hx_X₄ : X₄ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hx)
  have hlogx_geU : U_zf ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos U_zf) hx_expU; rwa [Real.log_exp] at h
  have hlogx_ge4 : 4 ≤ Real.log x := (le_max_left _ _).trans hlogx_geU
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_ge10 : 10 ≤ x := by
    have h1 : Real.exp 4 ≤ x := hX₀_exp4.trans hx
    have h4 : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
      have h1e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1e 4
      have hex : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; congr 1; norm_num
      linarith
    linarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos θ) hy_lo
  -- Basic bounds on `x₁` and `T'`.
  have hx₁_lo : x / 2 ≤ x₁ := by
    have h := Nat.sub_one_lt_floor x
    dsimp only [x₁]; linarith
  have hx₁_hi : x₁ ≤ 2 * x := by
    have h := Nat.floor_le hx_pos.le
    dsimp only [x₁]; linarith
  have hx₁_ge2 : 2 ≤ x₁ := by linarith
  have hx₁_pos : 0 < x₁ := by linarith
  have hT_eq : T = (x / y) * (Real.log x) ^ 3 := by
    have hxy_ge1 : 1 ≤ x / y := (one_le_div hy_pos).mpr hy_hi
    have hlog3_ge : 3 ≤ (Real.log x) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hlogx_ge4 3
      norm_num at h; linarith
    have hge3 : 3 ≤ (x / y) * (Real.log x) ^ 3 := by nlinarith only [hxy_ge1, hlog3_ge]
    exact max_eq_right hge3
  have hT_ge3 : 3 ≤ T := le_max_left _ _
  have hT'_ge3 : 3 ≤ T' := hT_ge3.trans hT'_lo
  have hT'_pos : 0 < T' := by linarith
  have hT'_le : T' ≤ 2 * x ^ (1 - θ) * (Real.log x) ^ 3 := by
    have hxy_le : x / y ≤ x ^ (1 - θ) := by
      rw [div_le_iff₀ hy_pos]
      calc x = x ^ (1 - θ) * x ^ θ := by
            rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ x ^ (1 - θ) * y := mul_le_mul_of_nonneg_left hy_lo (by positivity)
    have hT_le : T ≤ x ^ (1 - θ) * (Real.log x) ^ 3 := by
      rw [hT_eq]; exact mul_le_mul_of_nonneg_right hxy_le (by positivity)
    linarith
  have hT'3_le_x2 : T' + 3 ≤ x ^ (2 : ℕ) := by
    have hlog3_x : (Real.log x) ^ 3 * x ^ (-1 : ℝ) ≤ 1 / 4 := by
      have h := hX₂ x hx_X₂
      rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        neg_one_mul, Real.exp_neg, Real.exp_log hx_pos] at h
      rwa [Real.rpow_neg_one]
    have hx_1mθ : x ^ (1 - θ) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hT'_x2 : 2 * x ^ (1 - θ) * (Real.log x) ^ 3 ≤ x ^ (2 : ℕ) / 2 := by
      have h1 : (Real.log x) ^ 3 ≤ x / 4 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hx_pos] at hlog3_x
        linarith
      calc 2 * x ^ (1 - θ) * (Real.log x) ^ 3
          ≤ 2 * x * (x / 4) := by gcongr
        _ = x ^ (2 : ℕ) / 2 := by ring
    nlinarith only [hT'_le, hT'_x2, hx_ge10]
  have hlogT'3 : Real.log (T' + 3) ≤ 2 * Real.log x := by
    calc Real.log (T' + 3) ≤ Real.log (x ^ (2 : ℕ)) := Real.log_le_log (by positivity) hT'3_le_x2
      _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; rfl
  have hlogT' : Real.log T' ≤ 2 * Real.log x :=
    (Real.log_le_log hT'_pos (by linarith)).trans hlogT'3
  -- Core ratio bound: `T'^(12/5) / x₁ ≤ x^(-η)`.
  have hratio : T' ^ (12 / 5 : ℝ) / x₁ ≤ x ^ (-η) := by
    have h1 := hX₁ x hx_X₁
    rw [Real.rpow_one] at h1
    have hexp_η : Real.exp (-η * Real.log x) = x ^ (-η) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
    rw [hexp_η] at h1
    have hmul1 : (2 : ℝ) ^ (17 / 5 : ℝ) * (Real.log x) ^ (36 / 5 : ℝ) * x ^ (-η) ≤ 1 := by
      rw [mul_assoc]
      have hle := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (17 / 5 : ℝ))
      rwa [mul_inv_cancel₀ (by positivity)] at hle
    have hT'pow : T' ^ (12 / 5 : ℝ) ≤
        (2 : ℝ) ^ (12 / 5 : ℝ) * x ^ ((12 / 5 : ℝ) * (1 - θ)) * (Real.log x) ^ (36 / 5 : ℝ) := by
      calc T' ^ (12 / 5 : ℝ)
          ≤ (2 * x ^ (1 - θ) * (Real.log x) ^ 3) ^ (12 / 5 : ℝ) :=
            Real.rpow_le_rpow hT'_pos.le hT'_le (by norm_num)
        _ = (2 * x ^ (1 - θ)) ^ (12 / 5 : ℝ) * ((Real.log x) ^ (3 : ℕ)) ^ (12 / 5 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (12 / 5 : ℝ) * (x ^ (1 - θ)) ^ (12 / 5 : ℝ) *
              ((Real.log x) ^ (3 : ℕ)) ^ (12 / 5 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ = (2 : ℝ) ^ (12 / 5 : ℝ) * x ^ ((12 / 5 : ℝ) * (1 - θ)) *
              (Real.log x) ^ (36 / 5 : ℝ) := by
            rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast (Real.log x),
              ← Real.rpow_mul hlogx_pos.le]
            congr 1
            · congr 2; ring
            · congr 1; norm_num
    have h2pow : (2 : ℝ) ^ (12 / 5 : ℝ) * 2 = (2 : ℝ) ^ (17 / 5 : ℝ) := by
      rw [show (17 / 5 : ℝ) = 12 / 5 + 1 by norm_num, Real.rpow_add_one two_ne_zero]
    have hxpow : x ^ ((12 / 5 : ℝ) * (1 - θ)) / x = x ^ (-η) * x ^ (-η) := by
      rw [← Real.rpow_add hx_pos, show x ^ ((12 / 5 : ℝ) * (1 - θ)) / x =
        x ^ ((12 / 5 : ℝ) * (1 - θ) - 1) by
          rw [Real.rpow_sub hx_pos, Real.rpow_one]]
      congr 1; dsimp only [η]; ring
    calc T' ^ (12 / 5 : ℝ) / x₁
        ≤ T' ^ (12 / 5 : ℝ) / (x / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx₁_lo
      _ = 2 * T' ^ (12 / 5 : ℝ) / x := by ring
      _ ≤ 2 * ((2 : ℝ) ^ (12 / 5 : ℝ) * x ^ ((12 / 5 : ℝ) * (1 - θ)) *
            (Real.log x) ^ (36 / 5 : ℝ)) / x := by gcongr
      _ = ((2 : ℝ) ^ (12 / 5 : ℝ) * 2) * (Real.log x) ^ (36 / 5 : ℝ) *
            (x ^ ((12 / 5 : ℝ) * (1 - θ)) / x) := by ring
      _ = ((2 : ℝ) ^ (17 / 5 : ℝ) * (Real.log x) ^ (36 / 5 : ℝ) * x ^ (-η)) * x ^ (-η) := by
          rw [h2pow, hxpow]; ring
      _ ≤ 1 * x ^ (-η) := mul_le_mul_of_nonneg_right hmul1 (by positivity)
      _ = x ^ (-η) := one_mul _
  -- Split `zetaZerosInBox 0 T'` into `Z_L` (`ρ.re < 1/2`) and `Z_R` (`1/2 ≤ ρ.re`).
  set Z : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set Z_L : Finset ℂ := Z.filter fun ρ ↦ ρ.re < 1 / 2
  set Z_R : Finset ℂ := Z.filter fun ρ ↦ ¬ ρ.re < 1 / 2
  have hZ_split : ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) =
      (∑ ρ ∈ Z_L, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)) +
      ∑ ρ ∈ Z_R, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) := by
    simpa [Z_L, Z_R] using (Finset.sum_filter_add_sum_filter_not Z (fun ρ ↦ ρ.re < 1 / 2)
      (fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1))).symm
  -- Bound the left half `Z_L` by `ε / 2`.
  have hZL_bd : ∑ ρ ∈ Z_L, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) ≤ ε / 2 := by
    have hx₁_half : x₁ ^ (-1 / 2 : ℝ) ≤ Real.sqrt 2 * x ^ (-1 / 2 : ℝ) := by
      have h2sq : ((2 : ℝ)⁻¹) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
        rw [Real.inv_rpow (by norm_num), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), inv_inv, ← Real.sqrt_eq_rpow]
      calc x₁ ^ (-1 / 2 : ℝ) ≤ (x / 2) ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hx₁_lo (by norm_num)
        _ = (x * (2 : ℝ)⁻¹) ^ (-1 / 2 : ℝ) := by rw [div_eq_mul_inv]
        _ = x ^ (-1 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ (-1 / 2 : ℝ) :=
            Real.mul_rpow hx_pos.le (by positivity)
        _ = Real.sqrt 2 * x ^ (-1 / 2 : ℝ) := by rw [h2sq, mul_comm]
    have hsum_ord : ∑ ρ ∈ Z_L, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        (RiemannZeta.zetaZeroCount 0 T' : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ Z)
    have hX₃_bd : 4 * Real.sqrt 2 * C₀ * (Real.log x) ^ 4 * x ^ (1 / 2 - θ) ≤ ε / 2 := by
      have h := hX₃ x hx_X₃
      have hlog4 : (Real.log x) ^ (4 : ℝ) = (Real.log x) ^ (4 : ℕ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [Real.rpow_one, hlog4] at h
      have hexp : Real.exp (-(θ - 1 / 2) * Real.log x) = x ^ (1 / 2 - θ) := by
        rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
      rw [hexp] at h
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 2 * C₀)
      rw [mul_div_cancel₀ _ (by positivity), ← mul_assoc] at hmul
      exact hmul
    calc ∑ ρ ∈ Z_L, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)
        ≤ ∑ ρ ∈ Z_L, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (-1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hlt : ρ.re < 1 / 2 := (Finset.mem_filter.mp hρ).2
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ Z_L, (RiemannZeta.zetaZeroOrder ρ : ℝ)) * x₁ ^ (-1 / 2 : ℝ) :=
          (Finset.sum_mul ..).symm
      _ ≤ (C₀ * T' * Real.log T') * (Real.sqrt 2 * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul (hsum_ord.trans (hzero T' (by linarith))) hx₁_half (by positivity)
            (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ ≤ (C₀ * (2 * x ^ (1 - θ) * (Real.log x) ^ 3) * (2 * Real.log x)) *
            (Real.sqrt 2 * x ^ (-1 / 2 : ℝ)) := by
          gcongr
          exact Real.log_nonneg (by linarith)
      _ = 4 * Real.sqrt 2 * C₀ * (Real.log x) ^ 4 * (x ^ (1 - θ) * x ^ (-1 / 2 : ℝ)) := by ring
      _ = 4 * Real.sqrt 2 * C₀ * (Real.log x) ^ 4 * x ^ (1 / 2 - θ) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
      _ ≤ ε / 2 := hX₃_bd
  -- Bound the right half `Z_R` by `ε / 2` using Vinogradov zero-free region + Huxley density.
  set δ : ℝ := c₁ / (Real.log x) ^ α
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : (2 * c₁) ^ (1 / α) ≤ Real.log x := by
      have : (2 * c₁) ^ (1 / α) + 1 ≤ U_zf := le_max_right _ _
      linarith
    have h2 : 2 * c₁ ≤ (Real.log x) ^ α := by
      calc 2 * c₁ = ((2 * c₁) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        _ ≤ (Real.log x) ^ α := Real.rpow_le_rpow (by positivity) h1 hα_pos.le
    dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hZR_zf : ∀ ρ ∈ Z_R, (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1 - δ := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1
    refine ⟨not_lt.mp hρ.2, ?_⟩
    by_contra hge
    push Not at hge
    have hlog_im : Real.log (|ρ.im| + 3) ≤ 2 * Real.log x :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlogT'3
    have hpow_im : (Real.log (|ρ.im| + 3)) ^ α ≤ (2 : ℝ) ^ α * (Real.log x) ^ α := by
      calc (Real.log (|ρ.im| + 3)) ^ α
          ≤ (2 * Real.log x) ^ α :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg ρ.im])) hlog_im hα_pos.le
        _ = (2 : ℝ) ^ α * (Real.log x) ^ α := Real.mul_rpow (by norm_num) hlogx_pos.le
    have hδ_le_zf : δ ≤ c_zf / (Real.log (|ρ.im| + 3)) ^ α := by
      have hlog_im_pos : 0 < Real.log (|ρ.im| + 3) := Real.log_pos (by linarith [abs_nonneg ρ.im])
      dsimp only [δ, c₁]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left hpow_im hc_zf.le
    exact hzf ρ (by linarith) hζ
  -- Partition `[1/2, 1 - δ)` into `K = ⌈(1/2) * log x⌉₊` strips of width `h = 1 / log x`.
  set h : ℝ := (Real.log x)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr hlogx_pos
  set K : ℕ := Nat.ceil ((1 / 2 : ℝ) * Real.log x)
  have hK_le : (K : ℝ) ≤ Real.log x := by
    have h1 : (K : ℝ) < (1 / 2 : ℝ) * Real.log x + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let σ_k : ℕ → ℝ := fun k ↦ max (1 / 2 : ℝ) (1 - δ - ((k + 1 : ℕ) : ℝ) * h)
  let τ_k : ℕ → ℝ := fun k ↦ 1 - δ - (k : ℝ) * h
  let Zk : ℕ → Finset ℂ := fun k ↦ Z_R.filter fun ρ ↦ σ_k k ≤ ρ.re ∧ ρ.re ≤ τ_k k
  have hZR_cov : Z_R ⊆ (Finset.range K).biUnion Zk := by
    intro ρ hρ
    obtain ⟨hre_lo, hre_hi⟩ := hZR_zf ρ hρ
    set t : ℝ := (1 - δ - ρ.re) * Real.log x
    have ht_nn : 0 ≤ t := by dsimp only [t]; nlinarith only [hre_hi, hlogx_pos]
    have ht_lt_K : t < (K : ℝ) := by
      have h1 : 1 - δ - ρ.re < 1 / 2 := by linarith
      have h2 : t < (1 / 2 : ℝ) * Real.log x := by
        dsimp only [t]; exact mul_lt_mul_of_pos_right h1 hlogx_pos
      exact h2.trans_le (Nat.le_ceil _)
    set k : ℕ := Nat.floor t
    have hk_lt : k < K := by
      have h1 : (k : ℝ) < (K : ℝ) := (Nat.floor_le ht_nn).trans_lt ht_lt_K
      exact_mod_cast h1
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hρ, ?_, ?_⟩⟩
    · refine max_le hre_lo ?_
      have h1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
      have h2 : 1 - δ - ρ.re < ((k + 1 : ℕ) : ℝ) * h := by
        push_cast; dsimp only [h]; rw [← div_eq_mul_inv, lt_div_iff₀ hlogx_pos]; exact h1
      linarith
    · have h1 : (k : ℝ) ≤ t := Nat.floor_le ht_nn
      have h2 : (k : ℝ) * h ≤ 1 - δ - ρ.re := by
        dsimp only [h]; rw [← div_eq_mul_inv, div_le_iff₀ hlogx_pos]; exact h1
      dsimp only [τ_k]; linarith
  have hx₁_h_le : x₁ ^ h ≤ 6 := by
    have h1 : x₁ ^ h ≤ (2 * x) ^ h := Real.rpow_le_rpow hx₁_pos.le hx₁_hi hh_pos.le
    have h2 : (2 : ℝ) ^ h ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
        dsimp only [h]; rw [inv_le_one₀ hlogx_pos]; linarith)
    have h3 : x ^ h = Real.exp 1 := by
      dsimp only [h]; rw [Real.rpow_def_of_pos hx_pos, mul_inv_cancel₀ hlogx_pos.ne']
    have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc x₁ ^ h ≤ (2 * x) ^ h := h1
      _ = (2 : ℝ) ^ h * x ^ h := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ 2 * 3 := by rw [h3]; gcongr
      _ = 6 := by norm_num
  have hZk_bd : ∀ k ∈ Finset.range K,
      ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) ≤
        6 * C_hd * (2 : ℝ) ^ B * (Real.log x) ^ B *
          Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) := by
    intro k _
    have hσ_lo : (1 / 2 : ℝ) ≤ σ_k k := le_max_left _ _
    have hσ_le1 : σ_k k ≤ 1 := max_le (by norm_num) (by
      have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * h := by positivity
      linarith)
    have h1mσ_ge_δ : δ ≤ 1 - σ_k k := by
      have h1 : σ_k k ≤ 1 - δ := max_le (by linarith) (by
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * h := by positivity
        linarith)
      linarith
    have hτ_sub_σ : τ_k k - σ_k k ≤ h := by
      have h1 : 1 - δ - ((k + 1 : ℕ) : ℝ) * h ≤ σ_k k := le_max_right _ _
      dsimp only [τ_k]; push_cast at h1; linarith
    have hsub : Zk k ⊆ RiemannZeta.zetaZerosInBox (σ_k k) T' := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hζ, _, hre_hi, him⟩ :=
        RiemannZeta.mem_zetaZerosInBox.mp (Finset.filter_subset _ Z hρ.1)
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hρ.2.1, hre_hi, him⟩
    have hord_le : ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        (RiemannZeta.zetaZeroCount (σ_k k) T' : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have hhd_k := hhd T' hT'_ge3 (σ_k k) hσ_lo hσ_le1
    have hlogT'B : (Real.log T') ^ B ≤ (2 : ℝ) ^ B * (Real.log x) ^ B := by
      calc (Real.log T') ^ B
          ≤ (2 * Real.log x) ^ B := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogT' hB_nn
        _ = (2 : ℝ) ^ B * (Real.log x) ^ B := Real.mul_rpow (by norm_num) hlogx_pos.le
    have hratio_pow : T' ^ ((12 / 5 : ℝ) * (1 - σ_k k)) * x₁ ^ (σ_k k - 1) ≤
        Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) := by
      have heq1 : T' ^ ((12 / 5 : ℝ) * (1 - σ_k k)) * x₁ ^ (σ_k k - 1) =
          (T' ^ (12 / 5 : ℝ) / x₁) ^ (1 - σ_k k) := by
        rw [Real.div_rpow (by positivity) hx₁_pos.le, ← Real.rpow_mul hT'_pos.le,
          show σ_k k - 1 = -(1 - σ_k k) by ring, Real.rpow_neg hx₁_pos.le, ← div_eq_mul_inv]
      have heq2 : (x ^ (-η)) ^ (1 - σ_k k) = x ^ (-η * (1 - σ_k k)) := by
        rw [← Real.rpow_mul hx_pos.le]
      have hmono : x ^ (-η * (1 - σ_k k)) ≤ x ^ (-η * δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith only [hη_pos, h1mσ_ge_δ])
      have hexp_eq : x ^ (-η * δ) = Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) := by
        rw [Real.rpow_def_of_pos hx_pos]
        congr 1
        dsimp only [δ]
        have hpow_div : (Real.log x) / (Real.log x) ^ α = (Real.log x) ^ (1 - α) := by
          rw [Real.rpow_sub hlogx_pos, Real.rpow_one]
        calc Real.log x * (-η * (c₁ / (Real.log x) ^ α))
            = -η * c₁ * (Real.log x / (Real.log x) ^ α) := by ring
          _ = -η * c₁ * (Real.log x) ^ (1 - α) := by rw [hpow_div]
      calc T' ^ ((12 / 5 : ℝ) * (1 - σ_k k)) * x₁ ^ (σ_k k - 1)
          = (T' ^ (12 / 5 : ℝ) / x₁) ^ (1 - σ_k k) := heq1
        _ ≤ (x ^ (-η)) ^ (1 - σ_k k) := Real.rpow_le_rpow (by positivity) hratio (by linarith)
        _ = x ^ (-η * (1 - σ_k k)) := heq2
        _ ≤ x ^ (-η * δ) := hmono
        _ = Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) := hexp_eq
    calc ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)
        ≤ ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (6 * x₁ ^ (σ_k k - 1)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hρ_le : ρ.re ≤ τ_k k := (Finset.mem_filter.mp hρ).2.2
          have hpow_le : x₁ ^ (ρ.re - 1) ≤ 6 * x₁ ^ (σ_k k - 1) := by
            calc x₁ ^ (ρ.re - 1) ≤ x₁ ^ (h + (σ_k k - 1)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = x₁ ^ h * x₁ ^ (σ_k k - 1) := Real.rpow_add hx₁_pos h (σ_k k - 1)
              _ ≤ 6 * x₁ ^ (σ_k k - 1) := mul_le_mul_of_nonneg_right hx₁_h_le (by positivity)
          exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = 6 * (∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ)) * x₁ ^ (σ_k k - 1) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 6 * (C_hd * T' ^ ((12 / 5 : ℝ) * (1 - σ_k k)) * (Real.log T') ^ B) *
            x₁ ^ (σ_k k - 1) := by
          gcongr; exact hord_le.trans hhd_k
      _ = 6 * C_hd * (Real.log T') ^ B *
            (T' ^ ((12 / 5 : ℝ) * (1 - σ_k k)) * x₁ ^ (σ_k k - 1)) := by ring
      _ ≤ 6 * C_hd * ((2 : ℝ) ^ B * (Real.log x) ^ B) *
            Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) := by gcongr
      _ = 6 * C_hd * (2 : ℝ) ^ B * (Real.log x) ^ B *
            Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) := by ring
  have hZR_bd : ∑ ρ ∈ Z_R, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) ≤ ε / 2 := by
    have hX₄_bd : 6 * C_hd * (2 : ℝ) ^ B * (Real.log x) ^ (B + 1) *
        Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) ≤ ε / 2 := by
      have h := hX₄ x hx_X₄
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * C_hd * (2 : ℝ) ^ B)
      rw [mul_div_cancel₀ _ (by positivity), ← mul_assoc] at hmul
      have heq : -(η * c₁) * (Real.log x) ^ (1 - α) = -η * c₁ * (Real.log x) ^ (1 - α) := by ring
      rwa [heq] at hmul
    have hsum_cov : ∑ ρ ∈ Z_R, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) ≤
        ∑ k ∈ Finset.range K, ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) := by
      have h1 : ∑ k ∈ Finset.range K,
            ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) =
          ∑ ρ ∈ Z_R, ∑ k ∈ Finset.range K,
            if ρ ∈ Zk k then (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) else 0 := by
        have heq : ∀ k ∈ Finset.range K,
            ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) =
            ∑ ρ ∈ Z_R, if ρ ∈ Zk k then
              (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) else 0 := fun k _ ↦ by
          rw [← Finset.sum_filter]
          congr 1
          ext ρ
          simp only [Finset.mem_filter]
          exact ⟨fun hρ ↦ ⟨Finset.filter_subset _ Z_R hρ, hρ⟩, fun hρ ↦ hρ.2⟩
        rw [Finset.sum_congr rfl heq, Finset.sum_comm]
      rw [h1]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨k, hk, hρk⟩ := Finset.mem_biUnion.mp (hZR_cov hρ)
      calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)
          = if ρ ∈ Zk k then (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) else 0 := by
              simp only [hρk, ↓reduceIte]
        _ ≤ ∑ j ∈ Finset.range K, if ρ ∈ Zk j then
              (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) else 0 :=
            Finset.single_le_sum
              (f := fun j ↦ if ρ ∈ Zk j then
                (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) else 0)
              (fun j _ ↦ by split_ifs <;> positivity) hk
    calc ∑ ρ ∈ Z_R, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)
        ≤ ∑ _k ∈ Finset.range K,
            (6 * C_hd * (2 : ℝ) ^ B * (Real.log x) ^ B *
              Real.exp (-η * c₁ * (Real.log x) ^ (1 - α))) :=
          hsum_cov.trans (Finset.sum_le_sum hZk_bd)
      _ = (K : ℝ) * (6 * C_hd * (2 : ℝ) ^ B * (Real.log x) ^ B *
            Real.exp (-η * c₁ * (Real.log x) ^ (1 - α))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ Real.log x * (6 * C_hd * (2 : ℝ) ^ B * (Real.log x) ^ B *
            Real.exp (-η * c₁ * (Real.log x) ^ (1 - α))) := by gcongr
      _ = 6 * C_hd * (2 : ℝ) ^ B * (Real.log x) ^ (B + 1) *
            Real.exp (-η * c₁ * (Real.log x) ^ (1 - α)) := by
          rw [Real.rpow_add_one hlogx_pos.ne']; ring
      _ ≤ ε / 2 := hX₄_bd
  rw [hZ_split]
  linarith

/-- Uniform short-interval Chebyshev `θ` asymptotic for `7/12 < θ`: combines the explicit
formula, zero-sum decay (Vinogradov + Huxley), and Chebyshev's `|ψ - θ|` bound. -/
private lemma exists_abs_theta_add_sub_theta_sub_le_aux {θ ε₁ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hε₁ : 0 < ε₁) :
    ∃ X₀ : ℝ, Real.exp 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |Chebyshev.theta (x + y) - Chebyshev.theta x - y| ≤ ε₁ * y := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := RiemannZeta.exists_psi_sub_explicit_formula
  obtain ⟨X_z, hX_z_ge, hzero_sum⟩ := exists_zero_sum_le_of_theta hθ_gt (ε := ε₁ / 8)
    (by positivity)
  have hθ_half : 0 < θ - 1 / 2 := by linarith
  obtain ⟨X_A, _, hX_A⟩ := exists_log_rpow_mul_exp_neg_rpow_le hθ_half zero_lt_one
    (B := (1 : ℝ)) (ε := (ε₁ / 4) / 12) (by positivity)
  have hθ_pos : 0 < θ := by linarith
  obtain ⟨X_B, _, hX_B⟩ := exists_log_rpow_mul_exp_neg_rpow_le hθ_pos zero_lt_one
    (B := (3 : ℝ)) (ε := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨X_C, _, hX_C⟩ := exists_log_rpow_mul_exp_neg_rpow_le hθ_pos zero_lt_one
    (B := (1 : ℝ)) (ε := (ε₁ / 8) / (2 * C_exp + 1)) (by positivity)
  set U_D : ℝ := max 4 (96 * C_exp / ε₁)
  set X₀ : ℝ := max (max X_z (Real.exp U_D)) (max (max X_A X_B) X_C)
  have hX₀_ge : Real.exp 4 ≤ X₀ :=
    hX_z_ge.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨X₀, hX₀_ge, fun x hx y hy_lo hy_hi ↦ ?_⟩
  have hx_Xz : X_z ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_UD : Real.exp U_D ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_XA : X_A ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((le_max_right _ _).trans hx)
  have hx_XB : X_B ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((le_max_right _ _).trans hx)
  have hx_XC : X_C ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hlogx_geU : U_D ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos U_D) hx_UD; rwa [Real.log_exp] at h
  have hlogx_ge4 : 4 ≤ Real.log x := (le_max_left _ _).trans hlogx_geU
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_ge16 : 16 ≤ x := by
    have h1 : Real.exp 4 ≤ x := hX_z_ge.trans hx_Xz
    have h2 : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
      have h1e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1e 4
      have hex : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; congr 1; norm_num
      linarith
    linarith
  have hx_pos : 0 < x := by linarith
  have hy_ge1 : 1 ≤ y := (Real.one_le_rpow (by linarith) hθ_pos.le).trans hy_lo
  have hy_pos : 0 < y := by linarith
  -- Step 1: Apply truncated explicit formula on `m₁ = ⌊x⌋₊`, `m₂ = ⌊x + y⌋₊`.
  set T : ℝ := max 3 ((x / y) * (Real.log x) ^ 3)
  have hT_eq : T = (x / y) * (Real.log x) ^ 3 := by
    have hxy_ge1 : 1 ≤ x / y := (one_le_div hy_pos).mpr hy_hi
    have hlog3_ge : 3 ≤ (Real.log x) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hlogx_ge4 3
      norm_num at h; linarith
    exact max_eq_right (by nlinarith only [hxy_ge1, hlog3_ge])
  have hT_ge2 : 2 ≤ T := by linarith [le_max_left (3 : ℝ) ((x / y) * (Real.log x) ^ 3)]
  obtain ⟨T', hT'_lo, hT'_hi, hpsi_diff⟩ := hexp T hT_ge2
  set m₁ : ℕ := Nat.floor x
  set m₂ : ℕ := Nat.floor (x + y)
  have hm₁_ge2 : 2 ≤ m₁ := Nat.le_floor (by norm_num; linarith)
  have hm₁_le_m₂ : m₁ ≤ m₂ := Nat.floor_le_floor (by linarith)
  have hT1_le_m₁ : T + 1 ≤ (m₁ : ℝ) := by
    have hB := hX_B x hx_XB
    rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hB
    have hexp_θ : Real.exp (-θ * Real.log x) = x ^ (-θ) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
    rw [hexp_θ] at hB
    have hT_le : T ≤ x / 4 := by
      have hxy : x / y ≤ x * x ^ (-θ) := by
        rw [div_le_iff₀ hy_pos, mul_assoc]
        have h1 : x ^ (-θ) * y ≥ 1 := by
          have := mul_le_mul_of_nonneg_left hy_lo (by positivity : (0 : ℝ) ≤ x ^ (-θ))
          rwa [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero] at this
        nlinarith only [hx_pos, h1]
      calc T = (x / y) * (Real.log x) ^ 3 := hT_eq
        _ ≤ (x * x ^ (-θ)) * (Real.log x) ^ 3 := by gcongr
        _ = x * ((Real.log x) ^ 3 * x ^ (-θ)) := by ring
        _ ≤ x * (1 / 4) := by gcongr
        _ = x / 4 := by ring
    have hm₁_lo : x - 1 < (m₁ : ℝ) := Nat.sub_one_lt_floor x
    linarith only [hT_le, hm₁_lo, hx_ge16]
  have hformula := hpsi_diff m₁ m₂ hm₁_ge2 hm₁_le_m₂ hT1_le_m₁
  set x₁ : ℝ := (m₁ : ℝ) + 1 / 2
  set x₂ : ℝ := (m₂ : ℝ) + 1 / 2
  -- Relate `ψ(x₂) - ψ(x₁)` to `ψ(x + y) - ψ(x)` and bound `(x₂ - x₁) - y`.
  have hpsi_eq : Chebyshev.psi x₂ - Chebyshev.psi x₁ =
      Chebyshev.psi (x + y) - Chebyshev.psi x := by
    rw [psi_floor_add_half_eq (x + y), psi_floor_add_half_eq x]
  have hx₂_sub_x₁ : |(x₂ - x₁) - y| ≤ 1 := by
    have h1 : (m₁ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have h2 : x - 1 < (m₁ : ℝ) := Nat.sub_one_lt_floor x
    have h3 : (m₂ : ℝ) ≤ x + y := Nat.floor_le (by linarith)
    have h4 : x + y - 1 < (m₂ : ℝ) := Nat.sub_one_lt_floor (x + y)
    dsimp only [x₁, x₂]
    exact abs_le.mpr ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
  have hx₂_sub_le : x₂ - x₁ ≤ 2 * y := by
    have := (abs_le.mp hx₂_sub_x₁).2; linarith only [this, hy_ge1]
  have hx₂_le_3x : x₂ ≤ 3 * x := by
    have h3 : (m₂ : ℝ) ≤ x + y := Nat.floor_le (by linarith)
    dsimp only [x₂]; linarith only [h3, hy_hi, hx_ge16]
  have hlogx₂_le : Real.log x₂ ≤ 2 * Real.log x := by
    have h1 : x₂ ≤ x ^ (2 : ℕ) := by nlinarith only [hx₂_le_3x, hx_ge16]
    have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; positivity
    calc Real.log x₂ ≤ Real.log (x ^ (2 : ℕ)) := Real.log_le_log hx₂_pos h1
      _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; rfl
  -- Step 2: Bound each error term in `|θ(x + y) - θ(x) - y| ≤ ε₁ * y`.
  have hzero_bd : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) ≤ ε₁ / 8 :=
    hzero_sum x hx_Xz y hy_lo hy_hi T' hT'_lo hT'_hi
  have hterm_zero : (x₂ - x₁) * (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)) ≤ (ε₁ / 4) * y := by
    have hsum_nn : 0 ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ (2 * y) * (ε₁ / 8) := mul_le_mul hx₂_sub_le hzero_bd hsum_nn (by positivity)
      _ = (ε₁ / 4) * y := by ring
  have hterm_perron : C_exp * (x₂ * (Real.log x₂) ^ 2 / T) ≤ (ε₁ / 8) * y := by
    have hU : 96 * C_exp / ε₁ ≤ Real.log x := (le_max_right _ _).trans hlogx_geU
    have h12 : 12 * C_exp / Real.log x ≤ ε₁ / 8 := by
      rw [div_le_iff₀ hlogx_pos]
      have := (div_le_iff₀ hε₁).mp hU
      linarith only [this]
    have hlogx₂_nn : 0 ≤ Real.log x₂ := Real.log_nonneg (by
      have : (2 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₁_ge2.trans hm₁_le_m₂
      dsimp only [x₂]; linarith only [this])
    calc C_exp * (x₂ * (Real.log x₂) ^ 2 / T)
        ≤ C_exp * ((3 * x) * (2 * Real.log x) ^ 2 / ((x / y) * (Real.log x) ^ 3)) := by
          rw [hT_eq]; gcongr
      _ = (12 * C_exp / Real.log x) * y := by
          field_simp [hx_pos.ne', hy_pos.ne', hlogx_pos.ne']; ring
      _ ≤ (ε₁ / 8) * y := mul_le_mul_of_nonneg_right h12 hy_pos.le
  have hterm_small : C_exp * Real.log x₂ + 1 ≤ (ε₁ / 8) * y := by
    have hC := hX_C x hx_XC
    rw [Real.rpow_one] at hC
    have hexp_θ : Real.exp (-θ * Real.log x) = x ^ (-θ) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
    rw [hexp_θ] at hC
    have hmul := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ 2 * C_exp + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    have h1 : (2 * C_exp + 1) * Real.log x ≤ (ε₁ / 8) * x ^ θ := by
      have := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ x ^ θ)
      have hcancel : x ^ (-θ) * x ^ θ = 1 := by
        rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
      have hre : (2 * C_exp + 1) * (Real.log x * x ^ (-θ)) * x ^ θ =
          (2 * C_exp + 1) * Real.log x := by
        calc _ = (2 * C_exp + 1) * Real.log x * (x ^ (-θ) * x ^ θ) := by ring
          _ = (2 * C_exp + 1) * Real.log x := by rw [hcancel, mul_one]
      rw [hre] at this; exact this
    have h2 : C_exp * Real.log x₂ + 1 ≤ (2 * C_exp + 1) * Real.log x := by
      nlinarith only [hC_exp, hlogx₂_le, hlogx_ge4]
    have h3 : (ε₁ / 8) * x ^ θ ≤ (ε₁ / 8) * y := mul_le_mul_of_nonneg_left hy_lo (by positivity)
    linarith only [h1, h2, h3]
  have hpsi_theta_err : |(Chebyshev.psi (x + y) - Chebyshev.psi x) -
      (Chebyshev.theta (x + y) - Chebyshev.theta x)| ≤ (ε₁ / 4) * y := by
    have h1 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith only [hx_ge16, hy_pos] :
      1 ≤ x + y)
    have h2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith only [hx_ge16] : 1 ≤ x)
    have htri : |(Chebyshev.psi (x + y) - Chebyshev.psi x) -
        (Chebyshev.theta (x + y) - Chebyshev.theta x)| ≤
        |Chebyshev.psi (x + y) - Chebyshev.theta (x + y)| +
          |Chebyshev.psi x - Chebyshev.theta x| := by
      have hid : (Chebyshev.psi (x + y) - Chebyshev.psi x) -
          (Chebyshev.theta (x + y) - Chebyshev.theta x) =
          (Chebyshev.psi (x + y) - Chebyshev.theta (x + y)) -
          (Chebyshev.psi x - Chebyshev.theta x) := by ring
      rw [hid]; exact abs_sub _ _
    have hsqrt_xy : Real.sqrt (x + y) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt (x + y) ≤ Real.sqrt (4 * x) :=
            Real.sqrt_le_sqrt (by linarith only [hy_hi, hx_pos])
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hlog_xy : Real.log (x + y) ≤ 2 * Real.log x := by
      have h1' : x + y ≤ x ^ (2 : ℕ) := by nlinarith only [hy_hi, hx_ge16]
      calc Real.log (x + y) ≤ Real.log (x ^ (2 : ℕ)) :=
            Real.log_le_log (by linarith only [hx_pos, hy_pos]) h1'
        _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; rfl
    have hA := hX_A x hx_XA
    rw [Real.rpow_one] at hA
    have hexp_h : Real.exp (-(θ - 1 / 2) * Real.log x) = Real.sqrt x * x ^ (-θ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, Real.rpow_def_of_pos hx_pos]
      congr 1; ring
    rw [hexp_h] at hA
    have hmulA := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 12)
    rw [mul_div_cancel₀ _ (by norm_num)] at hmulA
    have h12_le : 12 * Real.sqrt x * Real.log x ≤ (ε₁ / 4) * y := by
      have h1' := mul_le_mul_of_nonneg_right hmulA (by positivity : (0 : ℝ) ≤ x ^ θ)
      have hcancel : x ^ (-θ) * x ^ θ = 1 := by
        rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
      have hre : 12 * (Real.log x * (Real.sqrt x * x ^ (-θ))) * x ^ θ =
          12 * Real.sqrt x * Real.log x := by
        calc _ = 12 * Real.sqrt x * Real.log x * (x ^ (-θ) * x ^ θ) := by ring
          _ = 12 * Real.sqrt x * Real.log x := by rw [hcancel, mul_one]
      rw [hre] at h1'
      have h2' : (ε₁ / 4) * x ^ θ ≤ (ε₁ / 4) * y :=
        mul_le_mul_of_nonneg_left hy_lo (by positivity)
      linarith only [h1', h2']
    have hsum_bd : 2 * Real.sqrt (x + y) * Real.log (x + y) + 2 * Real.sqrt x * Real.log x ≤
        12 * Real.sqrt x * Real.log x := by
      have h1' : 2 * Real.sqrt (x + y) * Real.log (x + y) ≤ 8 * Real.sqrt x * Real.log x := by
        have hnn : 0 ≤ Real.log (x + y) := Real.log_nonneg (by linarith only [hx_ge16, hy_pos])
        calc 2 * Real.sqrt (x + y) * Real.log (x + y)
            ≤ 2 * (2 * Real.sqrt x) * (2 * Real.log x) := by gcongr
          _ = 8 * Real.sqrt x * Real.log x := by ring
      nlinarith only [h1', Real.sqrt_nonneg x, hlogx_pos]
    linarith only [htri, h1, h2, hsum_bd, h12_le]
  have hpsi_err : |Chebyshev.psi (x + y) - Chebyshev.psi x - y| ≤ (1 / 2) * ε₁ * y := by
    have htri : |Chebyshev.psi (x + y) - Chebyshev.psi x - y| ≤
        |Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁)| + |(x₂ - x₁) - y| := by
      rw [← hpsi_eq]
      have hid : Chebyshev.psi x₂ - Chebyshev.psi x₁ - y =
          (Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁)) + ((x₂ - x₁) - y) := by ring
      rw [hid]; exact abs_add_le _ _
    have hperron_sum : C_exp * (x₂ * (Real.log x₂) ^ 2 / T + Real.log x₂) + 1 ≤
        (ε₁ / 4) * y := by
      have hre : C_exp * (x₂ * (Real.log x₂) ^ 2 / T + Real.log x₂) + 1 =
          C_exp * (x₂ * (Real.log x₂) ^ 2 / T) + (C_exp * Real.log x₂ + 1) := by ring
      linarith only [hre, hterm_perron, hterm_small]
    linarith only [htri, hformula, hx₂_sub_x₁, hterm_zero, hperron_sum]
  have htri : |Chebyshev.theta (x + y) - Chebyshev.theta x - y| ≤
      |Chebyshev.psi (x + y) - Chebyshev.psi x - y| +
      |(Chebyshev.psi (x + y) - Chebyshev.psi x) -
        (Chebyshev.theta (x + y) - Chebyshev.theta x)| := by
    have hid : Chebyshev.theta (x + y) - Chebyshev.theta x - y =
        (Chebyshev.psi (x + y) - Chebyshev.psi x - y) -
        ((Chebyshev.psi (x + y) - Chebyshev.psi x) -
          (Chebyshev.theta (x + y) - Chebyshev.theta x)) := by ring
    rw [hid]; exact abs_sub _ _
  have hεy_nn : 0 ≤ ε₁ * y := mul_nonneg hε₁.le hy_pos.le
  linarith only [htri, hpsi_err, hpsi_theta_err, hεy_nn]

public section

/-- Complete proof under standard Lean axioms of Heath-Brown's short-interval prime asymptotic for
every
`θ ∈ (7/12, 1]` via the explicit formula, Vinogradov's zero-free region, and Huxley's zero-density
theorem. -/
theorem heathBrownShortIntervalPrimeAsymptotic_aux : HeathBrownShortIntervalPrimeAsymptotic := by
  intro θ hθ_gt _hθ_le ε hε
  set ε₁ : ℝ := min (ε / 3) 1
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_le : ε₁ ≤ ε / 3 := min_le_left _ _
  obtain ⟨X_θ, hX_θ_ge, htheta⟩ :=
    exists_abs_theta_add_sub_theta_sub_le_aux hθ_gt hε₁_pos
  set U_D : ℝ := max 4 (6 * Real.log 2 / ε)
  set X₀ : ℝ := max X_θ (Real.exp U_D)
  have hX₀_ge2 : 2 ≤ X₀ := by
    linarith [Real.add_one_le_exp 4, hX_θ_ge, le_max_left X_θ (Real.exp U_D)]
  refine ⟨X₀, hX₀_ge2, fun x hx y hy_lo hy_hi ↦ ?_⟩
  have hx_Xθ : X_θ ≤ x := (le_max_left _ _).trans hx
  have hx_UD : Real.exp U_D ≤ x := (le_max_right _ _).trans hx
  have hlogx_geU : U_D ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos U_D) hx_UD; rwa [Real.log_exp] at h
  have hlogx_ge4 : 4 ≤ Real.log x := (le_max_left _ _).trans hlogx_geU
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith [hX₀_ge2.trans hx]
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos θ) hy_lo
  -- Bridge `θ(x + y) - θ(x)` to `# {p ∈ (⌊x⌋, ⌊x + y⌋] : p prime}`.
  set P : Finset ℕ := (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
  set S : ℝ := ∑ p ∈ P, Real.log (p : ℝ)
  have hS_eq : S = Chebyshev.theta (x + y) - Chebyshev.theta x :=
    sum_log_primes_Ioc_floor_eq_theta_sub x hy_pos.le
  have hS_err : |S - y| ≤ ε₁ * y := by
    rw [hS_eq]; exact htheta x hx_Xθ y hy_lo hy_hi
  have hS_lo : (P.card : ℝ) * Real.log x ≤ S := by
    calc (P.card : ℝ) * Real.log x = ∑ _p ∈ P, Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          obtain ⟨_, hxp, _⟩ := (mem_primes_Ioc_floor_iff hx_pos.le hy_pos.le).mp hp
          exact Real.log_le_log hx_pos hxp.le
  have hS_hi : S ≤ (P.card : ℝ) * (Real.log x + Real.log 2) := by
    calc S ≤ ∑ _p ∈ P, (Real.log x + Real.log 2) := Finset.sum_le_sum fun p hp ↦ by
          obtain ⟨_, hxp, hpxy⟩ := (mem_primes_Ioc_floor_iff hx_pos.le hy_pos.le).mp hp
          have hp_le : (p : ℝ) ≤ 2 * x := by linarith
          calc Real.log (p : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hp_le
            _ = Real.log x + Real.log 2 := by rw [Real.log_mul two_ne_zero hx_pos.ne', add_comm]
      _ = (P.card : ℝ) * (Real.log x + Real.log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlog2_le : 2 * Real.log 2 / Real.log x ≤ ε / 3 := by
    have hU : 6 * Real.log 2 / ε ≤ Real.log x := (le_max_right _ _).trans hlogx_geU
    rw [div_le_iff₀ hlogx_pos]
    have := (div_le_iff₀ hε).mp hU
    linarith only [this]
  have hP_upper : (P.card : ℝ) - y / Real.log x ≤ ε * (y / Real.log x) := by
    have hS_ub : S ≤ y + ε₁ * y := by linarith only [(abs_le.mp hS_err).2]
    have hP_le : (P.card : ℝ) ≤ (y + ε₁ * y) / Real.log x :=
      (le_div_iff₀ hlogx_pos).mpr (hS_lo.trans hS_ub)
    have hdiff : (y + ε₁ * y) / Real.log x - y / Real.log x = ε₁ * (y / Real.log x) := by
      field_simp [hlogx_pos.ne']; ring
    have hquot_nn : 0 ≤ y / Real.log x := by positivity
    nlinarith only [hP_le, hdiff, hε₁_le, hε, hquot_nn]
  have hP_lower : -(ε * (y / Real.log x)) ≤ (P.card : ℝ) - y / Real.log x := by
    have hS_lb : y - ε₁ * y ≤ S := by linarith only [(abs_le.mp hS_err).1]
    have hS_ub : S ≤ 2 * y := by nlinarith only [(abs_le.mp hS_err).2, hε₁_le1, hy_pos]
    have hP_le_S : (P.card : ℝ) ≤ S / Real.log x := (le_div_iff₀ hlogx_pos).mpr hS_lo
    have hP_log2 : (P.card : ℝ) * Real.log 2 ≤ (2 * Real.log 2 / Real.log x) * y := by
      have h1 : (P.card : ℝ) * Real.log 2 ≤ (S / Real.log x) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hP_le_S (Real.log_nonneg one_le_two)
      have h2 : (S / Real.log x) * Real.log 2 ≤ (2 * y / Real.log x) * Real.log 2 := by
        gcongr
      have h3 : (2 * y / Real.log x) * Real.log 2 = (2 * Real.log 2 / Real.log x) * y := by ring
      linarith only [h1, h2, h3]
    have hS_hi' : S ≤ (P.card : ℝ) * Real.log x + (P.card : ℝ) * Real.log 2 := by
      rwa [mul_add] at hS_hi
    have hP_logx : y - ε₁ * y - (2 * Real.log 2 / Real.log x) * y ≤ (P.card : ℝ) * Real.log x := by
      linarith only [hS_lb, hS_hi', hP_log2]
    have hdiv : (y - ε₁ * y - (2 * Real.log 2 / Real.log x) * y) / Real.log x ≤ (P.card : ℝ) :=
      (div_le_iff₀ hlogx_pos).mpr hP_logx
    have hrew : (y - ε₁ * y - (2 * Real.log 2 / Real.log x) * y) / Real.log x =
        y / Real.log x - (ε₁ + 2 * Real.log 2 / Real.log x) * (y / Real.log x) := by
      field_simp [hlogx_pos.ne']; ring
    have hquot_nn : 0 ≤ y / Real.log x := by positivity
    rw [hrew] at hdiv
    nlinarith only [hdiv, hε₁_le, hlog2_le, hε, hquot_nn]
  exact abs_le.mpr ⟨hP_lower, hP_upper⟩

end

end Nat
