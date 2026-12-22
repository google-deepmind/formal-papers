module

public import PaperLib.NumberTheory.LFunctions.DirichletBlaschke
public import PaperLib.NumberTheory.LFunctions.PostnikovBounds
public import PaperLib.NumberTheory.LFunctions.RichertStripBound

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.MulChar.Duality
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.OddPrimePower.Quadratic

/-!
# Zero-Free Region for Prime-Power Dirichlet $L$-Functions

Combines the unconditional Postnikov–Korobov character sum estimate (`PostnikovBounds`) and
Richert strip bounds (`RichertStripBound`) with the Dirichlet 3-4-1 trigonometric inequality and
Blaschke–Borel–Carathéodory–Landau machinery (`DirichletBlaschke`), together with the
classification of primitive quadratic prime-power characters (`OddPrimePower.Quadratic` and
`Dyadic.Quadratic`), to prove an unconditional Korobov–Vinogradov-type zero-free region for all
nonprincipal Dirichlet characters modulo `p ^ γ` without exceptional zeros.

## Main declarations

* `DirichletCharacter.exists_primitive_primePow_zero_free_nonreal_or_im_ge`: uniform
  Korobov–Vinogradov zero-free region `σ > 1 - A₁ / ((log H)^(2/3) * (log log H)^(1/3))` for
  every primitive nonprincipal character `χ` of conductor `p ^ γ`, valid for all `t ∈ ℝ` when
  `χ ^ 2 ≠ 1` and for `|t| ≥ 1` when `χ ^ 2 = 1`.
* `DirichletCharacter.exists_primePow_zero_free_region_of_hasPrimePowCharSumBound`: conditional
  zero-free region for all nonprincipal characters modulo `q = p ^ γ` (`γ ≥ γ₀`) given
  `HasPrimePowCharSumBound p`.
* `DirichletCharacter.hasPrimePowCharSumBound_of_prime`: unconditional proof of
  `HasPrimePowCharSumBound p` for every prime `p`.
* `DirichletCharacter.exists_norm_LFunction_le_richert_primePow`: unconditional Richert vertical
  strip bound on `7 / 8 ≤ s.re ≤ 2` for primitive characters modulo `p ^ γ` (`γ ≥ 1`).
* `DirichletCharacter.exists_primePow_zero_free_region`: unconditional prime-power zero-free
  region `σ > 1 - A₀ / ((log q)^(2/3) * (log log q)^(1/3))`, `|t| ≤ exp((log q)^(7/8))` without
  exceptional zeros for all nonprincipal characters modulo `q = p ^ γ` (`γ ≥ γ₀(p)`).
-/

@[expose] public section

open Complex Real Filter Finset Metric
open scoped Topology

namespace DirichletCharacter

/-! ### Section 1: Uniform ball bounds from Richert strip bounds -/

private lemma richert_ball_factor_ge_one {B H R : ℝ} (hB : 0 ≤ B) (hH : 16 ≤ H) (hR : 0 ≤ R) :
    (1 : ℝ) ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) ∧ (1 : ℝ) ≤ Real.log (4 * H) := by
  refine ⟨Real.one_le_rpow (by linarith) (by positivity), ?_⟩
  have h1 : Real.exp 1 ≤ 4 * H := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (4 * H) := Real.log_le_log (Real.exp_pos 1) h1

private lemma le_richert_ball_const {x B H R : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hH : 16 ≤ H)
    (hR : 0 ≤ R) :
    x ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  obtain ⟨hpow, hlog⟩ := richert_ball_factor_ge_one hB hH hR
  calc x ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := le_mul_of_one_le_right hx hpow
    _ ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) :=
        le_mul_of_one_le_right (mul_nonneg hx (by linarith)) hlog

/-- Richert ball bound for any primitive character `ψ` modulo `p ^ k` (`1 ≤ k ≤ γ`) on
`closedBall (1 + η + t₀ * I) R` with `|t₀| ≤ 2 * |t|`. -/
private lemma richert_ball_bound_prim {p γ k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {ψ : DirichletCharacter ℂ (p ^ k)} (hψ : ψ.IsPrimitive) (hk1 : 1 ≤ k) (hkγ : k ≤ γ)
    {B₁ C₁ H₁ B C_R H₁_max H R η t t₀ : ℝ}
    (hB₁_pos : 0 < B₁) (hB_ge1 : B₁ ≤ B) (hCR_ge1 : C₁ ≤ C_R)
    (hH₁_le : H₁ ≤ H₁_max) (hH₁_nn : 0 ≤ H₁_max)
    (hCR_small : 2 * (H₁_max + 2) ^ 2 + 8 * H₁_max + 20 ≤ C_R)
    (hH16 : 16 ≤ H) (hH_pg : ((p ^ γ : ℕ) : ℝ) ≤ H) (hH_t : |t| + 3 ≤ H)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16) (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (ht₀ : |t₀| ≤ 2 * |t|)
    (hrich_χ : ∀ (k' : ℕ) [NeZero (p ^ k')] (ψ' : DirichletCharacter ℂ (p ^ k')),
      ψ'.IsPrimitive → 1 ≤ k' → ∀ (z : ℂ),
        (7 / 8 : ℝ) ≤ z.re → z.re ≤ 2 →
        let Hz : ℝ := max ((p ^ k' : ℕ) : ℝ) (|z.im| + 3)
        H₁ ≤ Hz →
        ‖ψ'.LFunction z‖ ≤ C₁ * Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz) :
    ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
      ‖ψ.LFunction z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  intro z hz
  set c₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - c₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    have := Complex.abs_re_le_norm (z - c₀)
    simpa only [c₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using this.trans hdist
  have him_d : |z.im - t₀| ≤ R := by
    have := Complex.abs_im_le_norm (z - c₀)
    simpa only [c₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using this.trans hdist
  have hz_lo : (7 / 8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have hz_im : |z.im| ≤ 2 * |t| + 1 := by
    have h1 := abs_sub_abs_le_abs_sub z.im t₀
    linarith [(abs_le.mp him_d).2]
  set Hz : ℝ := max ((p ^ k : ℕ) : ℝ) (|z.im| + 3)
  have hHz_ge3 : (3 : ℝ) ≤ Hz := le_trans (by linarith [abs_nonneg z.im]) (le_max_right _ _)
  have hHz_le : Hz ≤ 4 * H := by
    dsimp only [Hz]
    refine max_le ?_ ?_
    · have h1 : ((p ^ k : ℕ) : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right hp.pos hkγ
      linarith
    · linarith [abs_nonneg t]
  by_cases hHz_big : H₁ ≤ Hz
  · have hbd := hrich_χ k ψ hψ hk1 z hz_lo hz_hi hHz_big
    have h1m_le : max 0 (1 - z.re) ≤ R := max_le hR_pos.le (by linarith [(abs_le.mp hre_d).1])
    have hexp_le : B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B * R ^ (3 / 2 : ℝ) :=
      mul_le_mul hB_ge1 (Real.rpow_le_rpow (le_max_left _ _) h1m_le (by norm_num))
        (by positivity) (by linarith)
    have hpow_le : Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤
        (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
      calc Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ))
          ≤ (4 * H) ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow (by linarith) hHz_le (by positivity)
        _ ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    have hlog_le : Real.log Hz ≤ Real.log (4 * H) := Real.log_le_log (by linarith) hHz_le
    have hCR_nn : 0 ≤ C_R := by nlinarith
    calc ‖ψ.LFunction z‖
        ≤ C₁ * Hz ^ (B₁ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz := hbd
      _ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
          have h4H_nn : 0 ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
            Real.rpow_nonneg (by linarith) _
          have hlogHz_nn : 0 ≤ Real.log Hz := Real.log_nonneg (by linarith)
          gcongr
  · push Not at hHz_big
    have hψ_ne1 : ψ ≠ 1 := by
      intro h1
      have hcond : ψ.conductor = 1 := by rw [h1]; exact conductor_one
      have hpk : p ^ k = 1 := by rw [← hψ, hcond]
      have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      omega
    have hbd := ψ.norm_LFunction_le_level_mul_norm_div_re hψ_ne1 (by linarith)
    have hpk_le : ((p ^ k : ℕ) : ℝ) ≤ H₁_max :=
      ((le_max_left _ _).trans hHz_big.le).trans hH₁_le
    have hznorm : ‖z‖ ≤ H₁_max + 2 := by
      have htri := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz_hi⟩
      have him : |z.im| ≤ H₁_max := by
        have : |z.im| + 3 ≤ H₁ := (le_max_right _ _).trans hHz_big.le
        linarith
      linarith
    have hsmall : ((p ^ k : ℕ) : ℝ) * ‖z‖ / z.re ≤ C_R := by
      have h1 : ((p ^ k : ℕ) : ℝ) * ‖z‖ / z.re ≤ H₁_max * (H₁_max + 2) / (7 / 8 : ℝ) :=
        div_le_div₀ (mul_nonneg hH₁_nn (by linarith))
          (mul_le_mul hpk_le hznorm (norm_nonneg _) hH₁_nn) (by norm_num) hz_lo
      have h2 : H₁_max * (H₁_max + 2) / (7 / 8 : ℝ) ≤ 2 * (H₁_max + 2) ^ 2 := by nlinarith
      linarith
    calc ‖ψ.LFunction z‖ ≤ ((p ^ k : ℕ) : ℝ) * ‖z‖ / z.re := hbd
      _ ≤ C_R := hsmall
      _ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) :=
          le_richert_ball_const (by nlinarith) (by linarith) hH16 hR_pos.le

/-- Richert ball bound for `riemannZeta` on `closedBall (1 + η + 2t * I) R` with `1 ≤ |t|`. -/
private lemma richert_ball_bound_zeta
    {B₂ C₂ H₁' B C_R H₁_max H R η t : ℝ}
    (hB₂_pos : 0 < B₂) (hB_ge2 : B₂ ≤ B) (hCR_ge2 : C₂ ≤ C_R)
    (hH₁'_le : H₁' ≤ H₁_max) (hH₁_nn : 0 ≤ H₁_max)
    (hCR_small : 2 * (H₁_max + 2) ^ 2 + 8 * H₁_max + 20 ≤ C_R)
    (hH16 : 16 ≤ H) (hH_t : |t| + 3 ≤ H) (ht1 : 1 ≤ |t|)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16) (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hrich_ζ : ∀ z : ℂ, (7 / 8 : ℝ) ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      let Hz : ℝ := |z.im| + 3
      H₁' ≤ Hz →
      ‖riemannZeta z‖ ≤ C₂ * Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz) :
    ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  intro z hz
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
  have hdist : ‖z - s₂‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    have := Complex.abs_re_le_norm (z - s₂)
    simpa only [s₂, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using this.trans hdist
  have him_d : |z.im - 2 * t| ≤ R := by
    have := Complex.abs_im_le_norm (z - s₂)
    simpa only [s₂, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using this.trans hdist
  have hz_lo : (7 / 8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have h2t : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hz_im1 : 1 ≤ |z.im| := by
    have h1 := abs_sub_abs_le_abs_sub (2 * t) z.im
    rw [abs_sub_comm] at h1
    linarith [(abs_le.mp him_d).2]
  set Hz : ℝ := |z.im| + 3
  have hHz_le : Hz ≤ 4 * H := by
    have h1 := abs_sub_abs_le_abs_sub z.im (2 * t)
    dsimp only [Hz]; linarith [(abs_le.mp him_d).2, abs_nonneg t]
  by_cases hHz_big : H₁' ≤ Hz
  · have hbd := hrich_ζ z hz_lo hz_hi hz_im1 hHz_big
    have h1m_le : max 0 (1 - z.re) ≤ R := max_le hR_pos.le (by linarith [(abs_le.mp hre_d).1])
    have hexp_le : B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B * R ^ (3 / 2 : ℝ) :=
      mul_le_mul hB_ge2 (Real.rpow_le_rpow (le_max_left _ _) h1m_le (by norm_num))
        (by positivity) (by linarith)
    have hpow_le : Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤
        (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
      calc Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ))
          ≤ (4 * H) ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
              (by positivity)
        _ ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    have hlog_le : Real.log Hz ≤ Real.log (4 * H) :=
      Real.log_le_log (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
    have hCR_nn : 0 ≤ C_R := by nlinarith
    calc ‖riemannZeta z‖
        ≤ C₂ * Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz := hbd
      _ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
          have h4H_nn : 0 ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
            Real.rpow_nonneg (by linarith) _
          have hlogHz_nn : 0 ≤ Real.log Hz :=
            Real.log_nonneg (by dsimp only [Hz]; linarith [abs_nonneg z.im])
          gcongr
  · push Not at hHz_big
    have hem := RiemannZeta.norm_riemannZeta_sub_sum_le (N := 1) le_rfl (by linarith)
      (by intro h0; rw [h0, abs_zero] at hz_im1; linarith)
    simp only [Icc_self, sum_singleton, Nat.cast_one, Complex.one_cpow, Real.one_rpow] at hem
    have hznorm : ‖z‖ ≤ H₁_max + 2 := by
      have htri := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz_hi⟩
      have him : |z.im| ≤ H₁_max := by linarith
      linarith
    have htri := norm_add_le (riemannZeta z - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    have h1div : (1 : ℝ) / |z.im| ≤ 1 := div_le_one_of_le₀ hz_im1 (by linarith)
    have h2div : ‖z‖ / z.re ≤ 2 * (H₁_max + 2) := by
      have : ‖z‖ / z.re ≤ (H₁_max + 2) / (7 / 8 : ℝ) :=
        div_le_div₀ (by linarith) hznorm (by norm_num) hz_lo
      linarith
    have hsmall : ‖riemannZeta z‖ ≤ C_R := by nlinarith
    calc ‖riemannZeta z‖ ≤ C_R := hsmall
      _ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) :=
          le_richert_ball_const (by nlinarith) (by linarith) hH16 hR_pos.le

/-! ### Section 2: Parameterized 3-4-1 + Blaschke contradiction -/

/-- Given explicit disk radius `R`, shift `η`, bound `M ≥ 2`, and ball bounds for `χ` and
`χ ^ 2` (or `riemannZeta` when `χ ^ 2 = 1`), any zero `s` of `χ.LFunction` satisfies
`1 - s.re > (1 / 13) * η`. -/
private lemma zero_free_primitive_of_params {p γ : ℕ} (hp : p.Prime) [NeZero (p ^ γ)]
    {χ : DirichletCharacter ℂ (p ^ γ)} (hχ : χ.IsPrimitive) (hγ : 1 ≤ γ)
    {C₀ K₀ C_R B H R η M : ℝ} {s : ℂ}
    (hCR1 : 1 ≤ C_R) (hH16 : 16 ≤ H)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le_R8 : η ≤ R / 8) (hM_ge2 : 2 ≤ M)
    (hM_eq : M = (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hK₀_ge : 3 * C₀ + Real.log p / ((p : ℝ) - 1) ≤ K₀)
    (hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η))
    (hpole : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀)
    (hball_prim : ∀ (k : ℕ) [NeZero (p ^ k)] (ψ : DirichletCharacter ℂ (p ^ k)),
      ψ.IsPrimitive → 1 ≤ k → k ≤ γ →
      ∀ (t₀ : ℝ), |t₀| ≤ 2 * |s.im| →
      ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
        ‖ψ.LFunction z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hball_ζ : 1 ≤ |s.im| →
      ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * I) R,
        ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hcase : χ ^ 2 ≠ 1 ∨ 1 ≤ |s.im|) (h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η) :
    χ.LFunction s ≠ 0 := by
  intro hL0
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hcond : χ.conductor = 1 := by rw [h1]; exact conductor_one
    have hpg : p ^ γ = 1 := by rw [← hχ, hcond]
    have : 2 ≤ p ^ γ := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  by_cases hs_ge1 : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ_ne1) hs_ge1 hL0
  push Not at hs_ge1
  have hη_half : η ≤ 1 / 2 := by linarith
  set β : ℝ := s.re
  set t : ℝ := s.im
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
  have hs₁_re : s₁.re = 1 + η := by simp [s₁]
  have hs₂_re : s₂.re = 1 + η := by simp [s₂]
  have hbd1 := neg_re_logDeriv_LFunction_le_of_ball_bound hχ_ne1 (s₀ := s₁)
    (by linarith) hR_pos hM_ge2 (by
      rw [hM_eq]
      exact richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₁_re
        (inv_norm_LFunction_le χ (by linarith))
        (hball_prim γ χ hχ hγ le_rfl t (by linarith [abs_nonneg t])))
  have hs₁_sub : s₁ - s = ((1 + η - β : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, β, t]
  have hdist_s : ‖s₁ - s‖ = 1 + η - β := by
    rw [hs₁_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hη_pos, hs_ge1])]
  have hs_mem : s ∈ dirichletZerosInClosedBall χ s₁ (R / 2) := by
    refine (mem_dirichletZerosInClosedBall hχ_ne1).mpr ⟨?_, hL0⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdist_s]
    linarith only [h1mβ_le, hη_le_R8, hη_pos]
  have hterm_s : 15 / (16 * (1 + η - β)) ≤
      (dirichletZeroOrder χ s : ℝ) *
        ((1 + η - s.re) / ‖s₁ - s‖ ^ 2 - (1 + η - s.re) / R ^ 2) := by
    have hord : (1 : ℝ) ≤ dirichletZeroOrder χ s := by
      exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hχ_ne1 hL0
    rw [hdist_s]
    have hx_pos : 0 < 1 + η - β := by linarith only [hη_pos, hs_ge1]
    have hx_le : 1 + η - β ≤ R / 4 := by linarith only [h1mβ_le, hη_le_R8, hη_pos]
    have h1 : 15 / (16 * (1 + η - β)) ≤
        (1 + η - β) / (1 + η - β) ^ 2 - (1 + η - β) / R ^ 2 := by
      have hsq : 16 * (1 + η - β) ^ 2 ≤ R ^ 2 := by nlinarith
      have hdiv : (1 + η - β) / R ^ 2 ≤ 1 / (16 * (1 + η - β)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by linarith only [hx_pos])]; linarith
      have hsimp : (1 + η - β) / (1 + η - β) ^ 2 = 1 / (1 + η - β) := by
        rw [sq]; field_simp [hx_pos.ne']
      rw [hsimp]
      have hdiff : 1 / (1 + η - β) - 1 / (16 * (1 + η - β)) = 15 / (16 * (1 + η - β)) := by
        field_simp [hx_pos.ne']; ring
      linarith only [hdiv, hdiff]
    exact h1.trans (le_mul_of_one_le_left
      ((div_nonneg (by norm_num) (by linarith only [hx_pos])).trans h1) hord)
  have hsingle : 15 / (16 * (1 + η - β)) ≤
      ∑ r ∈ dirichletZerosInClosedBall χ s₁ (R / 2),
        (dirichletZeroOrder χ r : ℝ) *
          ((1 + η - r.re) / ‖s₁ - r‖ ^ 2 - (1 + η - r.re) / R ^ 2) :=
    hterm_s.trans (single_le_sum (fun r hr ↦ dirichlet_blaschke_term_nonneg hχ_ne1 hη_pos hR_pos hr)
      hs_mem)
  rw [hs₁_re] at hbd1
  have h1_bd : -(logDeriv χ.LFunction s₁).re ≤
      8 * Real.log M / R - 15 / (16 * (1 + η - β)) := by linarith only [hbd1, hsingle]
  have h2_bd : -(logDeriv (χ ^ 2).LFunction s₂).re ≤
      8 * Real.log M / R + Real.log p / ((p : ℝ) - 1) := by
    by_cases hsq : χ ^ 2 = 1
    · have him1 : 1 ≤ |t| := hcase.resolve_left (not_not.mpr hsq)
      have hs₂_im : 1 ≤ |s₂.im| := by
        have : s₂.im = 2 * t := by simp [s₂]
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hbdζ := neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₂) (by linarith) hs₂_im
        hR_pos (by linarith) hM_ge2 (by
          rw [hM_eq]
          exact richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₂_re
            (inv_norm_riemannZeta_le (by linarith)) (hball_ζ him1))
      rw [hs₂_re] at hbdζ
      have hnn := sum_nonneg fun r hr ↦ zeta_blaschke_term_nonneg (t₀ := 2 * t) hη_pos hR_pos hr
      have hstep := neg_re_logDeriv_sq_eq_one_le hp hsq hγ (s := s₂) (by linarith)
      linarith
    · obtain ⟨k, _, ψ, hk1, hkγ, hψ_prim, hψ_ne1, hL_eq⟩ :=
        exists_primitive_primePow_LFunction_eq hp hsq
      have hbd2 := neg_re_logDeriv_LFunction_le_of_ball_bound hψ_ne1 (s₀ := s₂)
        (by linarith) hR_pos hM_ge2 (by
          rw [hM_eq]
          exact richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₂_re
            (inv_norm_LFunction_le ψ (by linarith))
            (hball_prim k ψ hψ_prim hk1 hkγ (2 * t)
              (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])))
      rw [hs₂_re] at hbd2
      have hnn := sum_nonneg fun r hr ↦
        dirichlet_blaschke_term_nonneg hψ_ne1 (t₀ := 2 * t) hη_pos hR_pos hr
      have hld_eq : logDeriv (χ ^ 2).LFunction s₂ = logDeriv ψ.LFunction s₂ := by
        rw [show (χ ^ 2).LFunction = ψ.LFunction from funext hL_eq]
      rw [hld_eq]
      have hlogp_nn : 0 ≤ Real.log p / ((p : ℝ) - 1) := by
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        exact div_nonneg (Real.log_nonneg hp1.le) (by linarith)
      linarith
  have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₀ := by
    simpa only [add_sub_cancel_left] using
      hpole (1 + η) (by linarith only [hη_pos]) (by linarith only [hη_half])
  have h341 := three_four_one_logDeriv_LFunction_nonneg χ (σ := 1 + η) (by linarith only [hη_pos]) t
  have hcomb : 15 / (4 * (1 + η - β)) ≤ 13 / (4 * η) := by
    have h4 : 4 * (15 / (16 * (1 + η - β))) = 15 / (4 * (1 + η - β)) := by
      have hx : 1 + η - β ≠ 0 := by linarith only [hη_pos, hs_ge1]
      field_simp [hx]; ring
    have h3 : 3 * (1 / η) + 1 / (4 * η) = 13 / (4 * η) := by
      field_simp [hη_pos.ne']; ring
    have h5 : 40 * Real.log M / R = 4 * (8 * Real.log M / R) + 8 * Real.log M / R := by ring
    linarith only [h0_bd, h1_bd, h2_bd, h341, hkey, hK₀_ge, h4, h3, h5]
  rw [div_le_div_iff₀ (by linarith only [hη_pos, hs_ge1]) (by linarith only [hη_pos])] at hcomb
  linarith only [hcomb, h1mβ_le, hη_pos]

/-! ### Section 3: Korobov–Vinogradov zero-free region for primitive prime-power characters -/

/-- **Korobov–Vinogradov zero-free region for primitive prime-power characters**:
assuming `HasPrimePowCharSumBound p`, there exist constants `A₁ > 0` and `H₂ ≥ 16` (depending
only on `p`) such that for every `γ ≥ 1`, every primitive `χ : DirichletCharacter ℂ (p ^ γ)`,
and every `s : ℂ` with `H := max ((p ^ γ : ℕ) : ℝ) (|s.im| + 3) ≥ H₂`:
if either `χ ^ 2 ≠ 1` or `1 ≤ |s.im|`, and
`1 - A₁ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) < s.re`,
then `χ.LFunction s ≠ 0`. -/
theorem exists_primitive_primePow_zero_free_nonreal_or_im_ge
    (p : ℕ) (hp : p.Prime) (hsum : HasPrimePowCharSumBound p) :
    ∃ A₁ > (0 : ℝ), ∃ H₂ : ℝ, 16 ≤ H₂ ∧
      ∀ (γ : ℕ) [NeZero (p ^ γ)] (χ : DirichletCharacter ℂ (p ^ γ)),
        χ.IsPrimitive → 1 ≤ γ →
        ∀ (s : ℂ), let H : ℝ := max ((p ^ γ : ℕ) : ℝ) (|s.im| + 3)
        H₂ ≤ H → (χ ^ 2 ≠ 1 ∨ 1 ≤ |s.im|) →
        1 - A₁ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) < s.re →
        χ.LFunction s ≠ 0 := by
  obtain ⟨B₁, hB₁, C₁, _, H₁, hH₁, hrich_χ⟩ :=
    exists_norm_LFunction_le_richert_of_hasPrimePowCharSumBound p hp hsum
  obtain ⟨B₂, hB₂, C₂, _, H₁', hH₁', hrich_ζ⟩ :=
    exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound p hsum
  obtain ⟨C₀, _, hpole⟩ := exists_neg_re_logDeriv_zeta_real_le
  set B : ℝ := max 1 (max B₁ B₂)
  set H₁_max : ℝ := max H₁ H₁'
  set C_R : ℝ := max (max 1 (max C₁ C₂)) (2 * (H₁_max + 2) ^ 2 + 8 * H₁_max + 20)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge1 : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_ge2 : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hCR1 : 1 ≤ C_R := (le_max_left _ _).trans (le_max_left _ _)
  have hCR_ge1 : C₁ ≤ C_R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCR_ge2 : C₂ ≤ C_R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCR_small : 2 * (H₁_max + 2) ^ 2 + 8 * H₁_max + 20 ≤ C_R := le_max_right _ _
  have hH₁_nn : 0 ≤ H₁_max := by linarith [le_max_left H₁ H₁']
  set K₀ : ℝ := 3 * C₀ + Real.log p / ((p : ℝ) - 1) + 1
  set c_r : ℝ := B ^ (-(2 / 3 : ℝ))
  have hcr_pos : 0 < c_r := by positivity
  have hBcr : B * c_r ^ (3 / 2 : ℝ) = 1 := by
    dsimp only [c_r]
    rw [← Real.rpow_mul (by linarith), show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    exact mul_inv_cancel₀ (by linarith)
  set c_η : ℝ := c_r / 2000
  have hcη_pos : 0 < c_η := by positivity
  set A₁ : ℝ := c_η / 13
  have hA₁_pos : 0 < A₁ := by positivity
  have hev : ∀ᶠ H : ℝ in atTop,
      max H₁_max 16 ≤ H ∧
      (16 : ℝ) ≤ Real.log H ∧
      (2 : ℝ) ≤ Real.log (Real.log H) ∧
      c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 ∧
      Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4 ≤ Real.log (Real.log H) ∧
      K₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
    have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hLL_top : Tendsto (fun H : ℝ ↦ Real.log (Real.log H)) atTop atTop :=
      Real.tendsto_log_atTop.comp hL_top
    have hratio0 : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
      rw [Real.rpow_one]
    have hR_small : ∀ᶠ H : ℝ in atTop,
        c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
      have hpow0 : Tendsto (fun L : ℝ ↦ (Real.log L / L) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) 0 :=
          Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))
        simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
          hc.tendsto.comp hratio0
      filter_upwards [(hpow0.comp hL_top).eventually (ge_mem_nhds (by positivity :
        (0 : ℝ) < 1 / (16 * c_r)))] with H hH
      have hH' : (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / (16 * c_r) := hH
      calc c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ)
          ≤ c_r * (1 / (16 * c_r)) := mul_le_mul_of_nonneg_left hH' hcr_pos.le
        _ = 1 / 16 := by field_simp [hcr_pos.ne']
    have hK_ev : ∀ᶠ H : ℝ in atTop,
        K₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
      have hpow_top : Tendsto (fun L : ℝ ↦ L ^ (2 / 3 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      filter_upwards [(hpow_top.comp hL_top).eventually_ge_atTop (K₀ * c_r / 20),
        hL_top.eventually_ge_atTop (0 : ℝ),
        hLL_top.eventually_ge_atTop (1 : ℝ)] with H hLpow hL_nn hLL1
      have hLpow' : K₀ * c_r / 20 ≤ (Real.log H) ^ (2 / 3 : ℝ) := hLpow
      have hLL13 : (1 : ℝ) ≤ (Real.log (Real.log H)) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow hLL1 (by norm_num)
      have h1 : K₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) / c_r) := by
        rw [← mul_div_assoc, le_div_iff₀ hcr_pos]; linarith
      have h2 : (Real.log H) ^ (2 / 3 : ℝ) / c_r ≤
          (Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r := by
        rw [mul_div_right_comm]
        exact le_mul_of_one_le_right (div_nonneg (Real.rpow_nonneg hL_nn _) hcr_pos.le) hLL13
      linarith
    filter_upwards [eventually_ge_atTop (max H₁_max 16),
      hL_top.eventually_ge_atTop (16 : ℝ),
      hLL_top.eventually_ge_atTop (2 : ℝ),
      hR_small,
      hLL_top.eventually_ge_atTop (Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4),
      hK_ev] with H h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rcases eventually_atTop.mp hev with ⟨H₂_raw, hH₂_raw⟩
  set H₂ : ℝ := max H₂_raw 16
  refine ⟨A₁, hA₁_pos, H₂, le_max_right _ _, ?_⟩
  intro γ _ χ hχ hγ s H hH_ge hcase hre_lo
  rcases hH₂_raw H ((le_max_left _ _).trans hH_ge) with
    ⟨hH_max, hL16, hLL2, hR_16, hlog_dom, hK_bd⟩
  have hH16 : 16 ≤ H := (le_max_right _ _).trans hH_max
  have hHpos : 0 < H := by linarith
  set L : ℝ := Real.log H
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  set R : ℝ := c_r * (LL / L) ^ (2 / 3 : ℝ)
  set η : ℝ := c_η / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le_R8 : η ≤ R / 8 := by
    have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hLL_div : (LL / L) ^ (2 / 3 : ℝ) = LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) :=
      Real.div_rpow hLL_pos.le hL_pos.le _
    have hLL_ge1 : (1 : ℝ) ≤ LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hLL_pos]; norm_num; linarith
    have h1 : 1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) ≤ (LL / L) ^ (2 / 3 : ℝ) := by
      rw [hLL_div, div_le_div_iff₀ (by positivity) hL23_pos]
      have : L ^ (2 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * (LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) :=
        le_mul_of_one_le_right hL23_pos.le hLL_ge1
      linarith
    calc η = (c_r / 2000) * (1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) := by
          dsimp only [η, c_η]; ring
      _ ≤ (c_r / 2000) * (LL / L) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (c_r / 8) * (LL / L) ^ (2 / 3 : ℝ) := by gcongr; norm_num
      _ = R / 8 := by dsimp only [R]; ring
  have hη_half : η ≤ 1 / 2 := by linarith
  have h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η := by
    have : A₁ / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) = (1 / 13 : ℝ) * η := by
      dsimp only [A₁, η]; ring
    linarith
  set M : ℝ := (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H)
  have hM_ge2 : 2 ≤ M := by
    have h1 : 2 ≤ 2 * C_R / η := by rw [le_div_iff₀ hη_pos]; nlinarith
    exact h1.trans (le_richert_ball_const (by linarith) (by linarith) hH16 hR_pos.le)
  have hBR32 : B * R ^ (3 / 2 : ℝ) = LL / L := by
    have h1 : ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = LL / L := by
      rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc B * R ^ (3 / 2 : ℝ)
        = B * (c_r ^ (3 / 2 : ℝ) * ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
          dsimp only [R]; rw [Real.mul_rpow hcr_pos.le (by positivity)]
      _ = (B * c_r ^ (3 / 2 : ℝ)) * (LL / L) := by rw [h1]; ring
      _ = LL / L := by rw [hBcr, one_mul]
  have hlogM_le : Real.log M ≤ 5 * LL := by
    have h4H_pos : 0 < 4 * H := by positivity
    have hlog4H_pos : 0 < Real.log (4 * H) := Real.log_pos (by linarith)
    have hlog4H_le : Real.log (4 * H) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hHpos.ne']
      have h4L : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog_log4H : Real.log (Real.log (4 * H)) ≤ Real.log 2 + LL :=
      calc Real.log (Real.log (4 * H)) ≤ Real.log (2 * L) := Real.log_le_log hlog4H_pos hlog4H_le
        _ = Real.log 2 + LL := Real.log_mul (by norm_num) hL_pos.ne'
    have hlog_invη : Real.log (2 * C_R / η) ≤ Real.log (2 * C_R / c_η) + LL := by
      have hrew : 2 * C_R / η = (2 * C_R / c_η) * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
        dsimp only [η]; field_simp [hcη_pos.ne']
      rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hLL_le_L' : LL ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
      have hpow_le : L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L :=
        calc L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLL_pos.le hLL_le_L' (by norm_num))
                (by positivity)
          _ = L ^ (1 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
          _ = L := Real.rpow_one L
      linarith [Real.log_le_log (by positivity) hpow_le]
    have hterm2 : (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) ≤ 2 * LL := by
      rw [hBR32]
      calc (LL / L) * Real.log (4 * H) ≤ (LL / L) * (2 * L) :=
            mul_le_mul_of_nonneg_left hlog4H_le (by positivity)
        _ = 2 * LL := by field_simp [hL_pos.ne']
    dsimp only [M]
    rw [Real.log_mul (by positivity) hlog4H_pos.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos h4H_pos _).ne',
      Real.log_rpow h4H_pos]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set T_term : ℝ := L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) / c_r
  have hlogM_div : 40 * Real.log M / R ≤ 200 * T_term := by
    have hR_rew : R = c_r * LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
      dsimp only [R]; rw [Real.div_rpow hLL_pos.le hL_pos.le]; ring
    have hLL_div : LL / LL ^ (2 / 3 : ℝ) = LL ^ (1 / 3 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hLL_pos _).ne', ← Real.rpow_add hLL_pos]; norm_num
    calc 40 * Real.log M / R ≤ 40 * (5 * LL) / R :=
          div_le_div_of_nonneg_right (by linarith) hR_pos.le
      _ = 200 * (L ^ (2 / 3 : ℝ) * (LL / LL ^ (2 / 3 : ℝ)) / c_r) := by
          rw [hR_rew]
          have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          have hLL23 : LL ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
          field_simp [hcr_pos.ne', hL23, hLL23]; ring
      _ = 200 * T_term := by rw [hLL_div]
  have h1_4η : 1 / (4 * η) = 500 * T_term := by
    dsimp only [η, c_η, T_term]
    have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hLL13 : LL ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
    field_simp [hcr_pos.ne', hL23, hLL13]; ring
  have hT_nn : 0 ≤ T_term := by positivity
  have hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η) := by linarith
  exact zero_free_primitive_of_params hp hχ hγ hCR1 hH16 hR_pos hR_16 hη_pos hη_le_R8 hM_ge2 rfl
    (by dsimp only [K₀]; linarith) hkey hpole
    (fun k _ ψ hψ hk1 hkγ t₀ ht₀ ↦
      richert_ball_bound_prim hp hψ hk1 hkγ hB₁ hB_ge1 hCR_ge1 (le_max_left _ _) hH₁_nn hCR_small
        hH16 (le_max_left _ _) (le_max_right _ _) hR_pos hR_16 hη_pos hη_half ht₀ hrich_χ)
    (fun him1 ↦
      richert_ball_bound_zeta hB₂ hB_ge2 hCR_ge2 (le_max_right _ _) hH₁_nn hCR_small
        hH16 (le_max_right _ _) him1 hR_pos hR_16 hη_pos hη_half hrich_ζ)
    hcase h1mβ_le

/-! ### Section 4: Finite-box zero-free margin for fixed characters -/

/-- For any single nonprincipal character `χ` mod `q` and any height `T ≥ 0`, there exists
`0 < δ ≤ 1 / 2` such that `χ.LFunction s ≠ 0` whenever `|s.im| ≤ T` and `1 - δ ≤ s.re`. -/
private lemma exists_zero_free_on_box_of_char {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → χ.LFunction s ≠ 0 := by
  set S : Finset ℂ := dirichletZeroFinset χ (-T) T
  rcases S.eq_empty_or_nonempty with hE | hnonempty
  · refine ⟨1 / 2, by norm_num, le_rfl, fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h1 h0
    · have hmem : s ∈ S := (mem_dirichletZeroFinset hne).mpr
        ⟨h0, by linarith, by linarith, (abs_le.mp him).1, (abs_le.mp him).2⟩
      rw [hE] at hmem; exact Finset.notMem_empty s hmem
  · set M : Finset ℝ := S.image (fun ρ ↦ 1 - ρ.re)
    have hMne : M.Nonempty := hnonempty.image _
    set m : ℝ := M.min' hMne
    have hm_pos : 0 < m := by
      rcases mem_image.mp (M.min'_mem hMne) with ⟨ρ, hρ, hEq⟩
      have hlt := ((mem_dirichletZeroFinset hne).mp hρ).2.2.1
      linarith
    refine ⟨min (1 / 2) (m / 2), by positivity, min_le_left _ _, fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h1 h0
    · have hmem : s ∈ S := (mem_dirichletZeroFinset hne).mpr
        ⟨h0, by linarith [min_le_left (1 / 2 : ℝ) (m / 2)], by linarith,
          (abs_le.mp him).1, (abs_le.mp him).2⟩
      have hm_le : m ≤ 1 - s.re := M.min'_le _ (mem_image.mpr ⟨s, hmem, rfl⟩)
      linarith [min_le_right (1 / 2 : ℝ) (m / 2)]

/-- For a fixed modulus `q ≥ 1` and height `T`, there exists a single `0 < δ ≤ 1 / 2` such that
`χ.LFunction s ≠ 0` for every nonprincipal `χ : DirichletCharacter ℂ q` and every `s` with
`|s.im| ≤ T` and `1 - δ ≤ s.re`. -/
private lemma exists_zero_free_on_box_mod (q : ℕ) [NeZero q] (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → χ.LFunction s ≠ 0 := by
  classical
  let _ : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun χ ↦ χ ≠ 1)
  have hne_mem : ∀ {χ : DirichletCharacter ℂ q}, χ ∈ nonprinc → χ ≠ 1 := fun hχ ↦
    (Finset.mem_filter.mp hχ).2
  choose δf hδ_pos _ hδ_zf using fun χ : {χ : DirichletCharacter ℂ q // χ ≠ 1} ↦
    exists_zero_free_on_box_of_char χ.val χ.property T
  set vals : Finset ℝ :=
    insert (1 / 2 : ℝ) (nonprinc.attach.image fun χ ↦ δf ⟨χ.val, hne_mem χ.property⟩)
  have hvals_ne : vals.Nonempty := insert_nonempty _ _
  set δ : ℝ := vals.min' hvals_ne
  have hδ_gt0 : 0 < δ := by
    have hmem := vals.min'_mem hvals_ne
    rcases mem_insert.mp hmem with h12 | himg
    · linarith
    · rcases mem_image.mp himg with ⟨χ, _, hEq⟩
      dsimp only [δ]; rw [← hEq]; exact hδ_pos _
  have hδ_le12 : δ ≤ 1 / 2 := vals.min'_le _ (mem_insert_self _ _)
  refine ⟨δ, hδ_gt0, hδ_le12, fun χ hne s him hre ↦ ?_⟩
  have hχ_mem : χ ∈ nonprinc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hδ_le : δ ≤ δf ⟨χ, hne⟩ := by
    refine vals.min'_le _ (mem_insert_of_mem ?_)
    exact mem_image.mpr ⟨⟨χ, hχ_mem⟩, Finset.mem_attach _ _, rfl⟩
  exact hδ_zf ⟨χ, hne⟩ s him (by linarith)

/-- Uniform finite-box zero-free margin across all prime powers `p ^ k` with `1 ≤ k ≤ K`
and height `T`. -/
private lemma exists_zero_free_on_box_primePow_le (p : ℕ) (hp : p.Prime) (K : ℕ) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (k : ℕ) [NeZero (p ^ k)], 1 ≤ k → k ≤ K →
        ∀ (χ : DirichletCharacter ℂ (p ^ k)), χ ≠ 1 →
          ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → χ.LFunction s ≠ 0 := by
  induction K with
  | zero =>
    exact ⟨1 / 2, by norm_num, le_rfl, fun k _ hk1 hk0 ↦ by omega⟩
  | succ K ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁_half, hzf₁⟩ := ih
    let _ : NeZero (p ^ (K + 1)) := ⟨pow_ne_zero (K + 1) hp.ne_zero⟩
    obtain ⟨δ₂, hδ₂_pos, _, hzf₂⟩ := exists_zero_free_on_box_mod (p ^ (K + 1)) T
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, (min_le_left _ _).trans hδ₁_half, ?_⟩
    intro k _ hk1 hkK χ hne s him hre
    by_cases hk : k ≤ K
    · exact hzf₁ k hk1 hk χ hne s him (by linarith [min_le_left δ₁ δ₂])
    · have hkeq : k = K + 1 := by omega
      subst hkeq
      exact hzf₂ χ hne s him (by linarith [min_le_right δ₁ δ₂])

/-- For any primitive character `χ` mod `p ^ k` with `χ ^ 2 = 1`, the exponent `k` satisfies
`k ≤ 3` (in fact `k = 1` if `p ≠ 2`, and `k ∈ {2, 3}` if `p = 2`). -/
private lemma le_three_of_isPrimitive_sq_eq_one {p k : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    k ≤ 3 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hfac := hχ.factorization_two_le_three_of_sq_eq_one hsq
    rwa [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfac
  · rcases conductor_eq_one_or_eq_prime_of_sq_eq_one hp hp2 χ hsq with h1 | hp_eq
    · rw [(isPrimitive_def χ).mp hχ] at h1
      have : k = 0 := by
        by_contra hk0
        have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk0 p)
        omega
      omega
    · rw [(isPrimitive_def χ).mp hχ] at hp_eq
      have : k = 1 := by
        have h1 : p ^ k = p ^ 1 := by simpa using hp_eq
        exact Nat.pow_right_injective hp.two_le h1
      omega

/-! ### Section 5: Master prime-power zero-free region without exceptional zeros -/

/-- **Prime-power zero-free region without exceptional zeros**:
given `HasPrimePowCharSumBound p` for a prime `p`, there exist constants `γ₀ ≥ 1` and
`0 < A₀ ≤ 1` (depending only on `p`) such that for every `γ ≥ γ₀`, every nonprincipal
Dirichlet character `χ` modulo `q = p ^ γ`, and every `s : ℂ` with
`1 - A₀ / ((Real.log q) ^ (2 / 3) * (Real.log (Real.log q)) ^ (1 / 3)) < s.re` and
`|s.im| ≤ Real.exp ((Real.log q) ^ (7 / 8))`, we have `χ.LFunction s ≠ 0`. -/
theorem exists_primePow_zero_free_region_of_hasPrimePowCharSumBound
    (p : ℕ) (hp : p.Prime) (hsum : HasPrimePowCharSumBound p) :
    ∃ γ₀ : ℕ, 1 ≤ γ₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ A₀ ≤ 1 ∧
      ∀ (γ : ℕ), γ₀ ≤ γ →
        let q : ℕ := p ^ γ
        let η_q : ℝ := A₀ / ((Real.log (q : ℝ)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (q : ℝ))) ^ (1 / 3 : ℝ))
        let T_q : ℝ := Real.exp ((Real.log (q : ℝ)) ^ (7 / 8 : ℝ))
        ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ s : ℂ, 1 - η_q < s.re → |s.im| ≤ T_q → χ.LFunction s ≠ 0 := by
  obtain ⟨A₁, hA₁_pos, H₂, hH₂, hzf_prim⟩ :=
    exists_primitive_primePow_zero_free_nonreal_or_im_ge p hp hsum
  set K_box : ℕ := max 3 ⌈H₂⌉₊
  obtain ⟨δ_box, hδ_pos, _, hzf_box⟩ :=
    exists_zero_free_on_box_primePow_le p hp K_box H₂
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hev : ∀ᶠ x : ℝ in atTop,
      max H₂ 16 ≤ x ∧
      (16 : ℝ) ≤ Real.log x ∧
      (1 : ℝ) ≤ Real.log (Real.log x) ∧
      Real.exp ((Real.log x) ^ (7 / 8 : ℝ)) + 3 ≤ x := by
    have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hLL_top : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
      Real.tendsto_log_atTop.comp hL_top
    have hTq_le : ∀ᶠ x : ℝ in atTop, Real.exp ((Real.log x) ^ (7 / 8 : ℝ)) + 3 ≤ x := by
      have hsub : ∀ᶠ L : ℝ in atTop, L ^ (7 / 8 : ℝ) + Real.log 2 ≤ L := by
        have h1 : Tendsto (fun L : ℝ ↦ L ^ (1 / 8 : ℝ)) atTop atTop :=
          tendsto_rpow_atTop (by norm_num)
        filter_upwards [h1.eventually_ge_atTop (2 : ℝ),
          eventually_ge_atTop (2 * Real.log 2 + 2)] with L hL18 hLbig
        have hLpos : 0 < L := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
          linarith
        have hL78 : L ^ (7 / 8 : ℝ) ≤ L / 2 := by
          have hmul : 2 * L ^ (7 / 8 : ℝ) ≤ L ^ (1 / 8 : ℝ) * L ^ (7 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hL18 (by positivity)
          have hsum_exp : L ^ (1 / 8 : ℝ) * L ^ (7 / 8 : ℝ) = L := by
            rw [← Real.rpow_add hLpos, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one]
          linarith
        linarith
      filter_upwards [hL_top.eventually hsub, eventually_ge_atTop (6 : ℝ)] with x hx hx6
      have hxpos : 0 < x := by linarith
      have hexp : Real.exp ((Real.log x) ^ (7 / 8 : ℝ)) ≤ x / 2 := by
        have h1 : Real.exp ((Real.log x) ^ (7 / 8 : ℝ) + Real.log 2) ≤ Real.exp (Real.log x) :=
          Real.exp_le_exp.mpr hx
        rw [Real.exp_add, Real.exp_log zero_lt_two, Real.exp_log hxpos] at h1
        linarith
      linarith
    filter_upwards [eventually_ge_atTop (max H₂ 16),
      hL_top.eventually_ge_atTop (16 : ℝ),
      hLL_top.eventually_ge_atTop (1 : ℝ),
      hTq_le] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases eventually_atTop.mp hev with ⟨X₀, hX₀⟩
  set γ₀ : ℕ := max 1 ⌈Real.log (max X₀ 16) / Real.log (p : ℝ)⌉₊
  set A₀ : ℝ := min 1 (min A₁ δ_box)
  have hA₀_pos : 0 < A₀ := lt_min zero_lt_one (lt_min hA₁_pos hδ_pos)
  refine ⟨γ₀, le_max_left _ _, A₀, hA₀_pos, min_le_left _ _, ?_⟩
  intro γ hγ q η_q T_q _ χ hne s hre him
  have hq_ge_X₀ : X₀ ≤ (q : ℝ) := by
    have hγ_ge : Real.log (max X₀ 16) / Real.log (p : ℝ) ≤ (γ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hγ)
    have hlog_le : Real.log (max X₀ 16) ≤ (γ : ℝ) * Real.log (p : ℝ) :=
      (div_le_iff₀ hlogp_pos).mp hγ_ge
    have h1 : max X₀ 16 ≤ (q : ℝ) :=
      calc max X₀ 16 = Real.exp (Real.log (max X₀ 16)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((γ : ℝ) * Real.log (p : ℝ)) := Real.exp_le_exp.mpr hlog_le
        _ = (p : ℝ) ^ γ := by rw [Real.exp_natCast_mul, Real.exp_log (by exact_mod_cast hp.pos)]
        _ = (q : ℝ) := by dsimp only [q]; norm_cast
    exact (le_max_left X₀ 16).trans h1
  rcases hX₀ (q : ℝ) hq_ge_X₀ with ⟨hq_max, hLq16, hLLq1, hTq_le_q⟩
  obtain ⟨k, _, ψ, hk1, hkγ, hψ_prim, hψ_ne1, hL_eq⟩ :=
    exists_primitive_primePow_LFunction_eq hp hne
  rw [hL_eq s]
  have hdenom_ge1 :
      (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (q : ℝ))) ^ (1 / 3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
      (Real.one_le_rpow hLLq1 (by norm_num))
  have hη_le_δ : η_q ≤ δ_box := by
    have hA₀_δ : A₀ ≤ δ_box := (min_le_right _ _).trans (min_le_right _ _)
    calc η_q ≤ A₀ / 1 := div_le_div_of_nonneg_left hA₀_pos.le zero_lt_one hdenom_ge1
      _ = A₀ := div_one A₀
      _ ≤ δ_box := hA₀_δ
  set H_s : ℝ := max ((p ^ k : ℕ) : ℝ) (|s.im| + 3)
  by_cases hHs_big : H₂ ≤ H_s
  · by_cases hquad_small : ψ ^ 2 = 1 ∧ |s.im| < 1
    · have hk3 : k ≤ 3 := le_three_of_isPrimitive_sq_eq_one hp hψ_prim hquad_small.1
      exact hzf_box k hk1 (hk3.trans (le_max_left _ _)) ψ hψ_ne1 s
        (by linarith) (by linarith)
    · have hcase : ψ ^ 2 ≠ 1 ∨ 1 ≤ |s.im| := by
        by_cases hsq : ψ ^ 2 = 1
        · right; by_contra hlt; push Not at hlt; exact hquad_small ⟨hsq, hlt⟩
        · exact Or.inl hsq
      have hHs_le_q : H_s ≤ (q : ℝ) := by
        dsimp only [H_s]
        refine max_le ?_ ?_
        · exact_mod_cast Nat.pow_le_pow_right hp.pos hkγ
        · linarith
      have hHs_ge16 : (16 : ℝ) ≤ H_s := hH₂.trans hHs_big
      have hLHs_pos : 0 < Real.log H_s := Real.log_pos (by linarith)
      have hLLHs_pos : 0 < Real.log (Real.log H_s) := by
        refine Real.log_pos ?_
        have h1 : Real.exp 1 < H_s := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log H_s := Real.log_lt_log (Real.exp_pos 1) h1
      have hlog_mono : Real.log H_s ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by linarith) hHs_le_q
      have hllog_mono : Real.log (Real.log H_s) ≤ Real.log (Real.log (q : ℝ)) :=
        Real.log_le_log hLHs_pos hlog_mono
      have hdenom_mono :
          (Real.log H_s) ^ (2 / 3 : ℝ) * (Real.log (Real.log H_s)) ^ (1 / 3 : ℝ) ≤
            (Real.log (q : ℝ)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (q : ℝ))) ^ (1 / 3 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hLHs_pos.le hlog_mono (by norm_num))
          (Real.rpow_le_rpow hLLHs_pos.le hllog_mono (by norm_num)) (by positivity) (by positivity)
      have hA₀_A₁ : A₀ ≤ A₁ := (min_le_right _ _).trans (min_le_left _ _)
      have hη_le : η_q ≤
          A₁ / ((Real.log H_s) ^ (2 / 3 : ℝ) * (Real.log (Real.log H_s)) ^ (1 / 3 : ℝ)) :=
        div_le_div₀ hA₁_pos.le hA₀_A₁ (by positivity) hdenom_mono
      exact hzf_prim k ψ hψ_prim hk1 s hHs_big hcase (by linarith)
  · push Not at hHs_big
    have hk_le : k ≤ K_box := by
      have hpk_lt : ((p ^ k : ℕ) : ℝ) < H₂ := lt_of_le_of_lt (le_max_left _ _) hHs_big
      have hk_lt_pk : k ≤ p ^ k :=
        le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp.two_le k)
      have hkr : (k : ℝ) ≤ H₂ :=
        (by exact_mod_cast hk_lt_pk : (k : ℝ) ≤ (p ^ k : ℕ)).trans hpk_lt.le
      have hk_ceil : k ≤ ⌈H₂⌉₊ := by
        have h1 : (k : ℝ) ≤ (⌈H₂⌉₊ : ℝ) := hkr.trans (Nat.le_ceil H₂)
        exact_mod_cast h1
      exact hk_ceil.trans (le_max_right 3 _)
    exact hzf_box k hk1 hk_le ψ hψ_ne1 s
      (by linarith [le_max_right ((p ^ k : ℕ) : ℝ) (|s.im| + 3)]) (by linarith)

/-! ### Section 7: Unconditional prime-power Richert strip bound and zero-free region -/

/-- Every prime `p` unconditionally satisfies `HasPrimePowCharSumBound p`. -/
theorem hasPrimePowCharSumBound_of_prime {p : ℕ} (hp : p.Prime) :
    HasPrimePowCharSumBound p :=
  exists_norm_sum_primePow_cpow_neg_I_le p hp

/-- **Unconditional Richert strip bound for prime-power Dirichlet $L$-functions**:
for any prime `p`, there exist constants `B > 0`, `C > 0`, and `H₁ ≥ 16` depending only on `p`
such that for every `γ ≥ 1`, every primitive character `χ : DirichletCharacter ℂ (p ^ γ)`, and
every `s : ℂ` with `7 / 8 ≤ s.re ≤ 2` and `H := max (p ^ γ) (|s.im| + 3) ≥ H₁`,
`‖χ.LFunction s‖ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2)) * Real.log H`. -/
theorem exists_norm_LFunction_le_richert_primePow {p : ℕ} (hp : p.Prime) :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ H₁ : ℝ, 16 ≤ H₁ ∧
      ∀ (γ : ℕ) [NeZero (p ^ γ)] (χ : DirichletCharacter ℂ (p ^ γ)),
        χ.IsPrimitive → 1 ≤ γ →
        ∀ (s : ℂ), let H : ℝ := max ((p ^ γ : ℕ) : ℝ) (|s.im| + 3)
        7 / 8 ≤ s.re → s.re ≤ 2 → H₁ ≤ H →
        ‖χ.LFunction s‖ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H := by
  obtain ⟨B, hB, C, hC, H₁, _, hbd⟩ :=
    exists_norm_LFunction_le_richert_of_hasPrimePowCharSumBound p hp
      (hasPrimePowCharSumBound_of_prime hp)
  exact ⟨B, hB, C, hC, max H₁ 16, le_max_right _ _,
    fun γ _ χ hprim hγ s hlo hhi hH ↦ hbd γ χ hprim hγ s hlo hhi ((le_max_left _ _).trans hH)⟩

/-- **Unconditional prime-power zero-free region without exceptional zeros**:
for every prime `p`, there exist constants `γ₀ ≥ 1` and `0 < A₀ ≤ 1` depending only on `p` such
that for every `γ ≥ γ₀`, every nonprincipal Dirichlet character `χ` modulo `q = p ^ γ`, and every
`s : ℂ` satisfying `1 - A₀ / ((log q)^(2/3) * (log log q)^(1/3)) < s.re` and
`|s.im| ≤ exp ((log q)^(7/8))`, we have `χ.LFunction s ≠ 0`. -/
theorem exists_primePow_zero_free_region {p : ℕ} (hp : p.Prime) :
    ∃ γ₀ : ℕ, 1 ≤ γ₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ A₀ ≤ 1 ∧
      ∀ (γ : ℕ), γ₀ ≤ γ →
        let q : ℕ := p ^ γ
        let η_q : ℝ := A₀ / ((Real.log (q : ℝ)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (q : ℝ))) ^ (1 / 3 : ℝ))
        let T_q : ℝ := Real.exp ((Real.log (q : ℝ)) ^ (7 / 8 : ℝ))
        ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ s : ℂ, 1 - η_q < s.re → |s.im| ≤ T_q → χ.LFunction s ≠ 0 :=
  exists_primePow_zero_free_region_of_hasPrimePowCharSumBound p hp
    (hasPrimePowCharSumBound_of_prime hp)

end DirichletCharacter
