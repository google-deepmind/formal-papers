module

public import PaperLib.NumberTheory.LFunctions.DirichletBounds
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PoleRemoved
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.SafeHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion

/-!
# Blaschke–Borel–Carathéodory–Landau Infrastructure for Dirichlet $L$-Functions

Provides the prime-power primitive-character reduction, the Dirichlet 3-4-1 trigonometric
inequality, upper bounds on `‖L(s, χ)⁻¹‖` and `-Re(ζ'/ζ(σ))`, and the
Blaschke–Borel–Carathéodory–Landau logarithmic-derivative bounds for nonprincipal Dirichlet
$L$-functions and `riemannZeta`.

## Main declarations

* `DirichletCharacter.LFunction_eq_LFunction_primitiveCharacter_of_primePow`: for a nonprincipal
  character `χ` modulo `p ^ γ`, `χ.LFunction s = χ.primitiveCharacter.LFunction s`.
* `DirichletCharacter.exists_primitive_primePow_LFunction_eq`: packages the inducing primitive
  character `ψ` modulo `p ^ k` (`1 ≤ k ≤ γ`) with `χ.LFunction = ψ.LFunction`.
* `DirichletCharacter.three_four_one_logDeriv_LFunction_nonneg`: the Dirichlet 3-4-1 inequality
  `0 ≤ 3 * (-logDeriv ζ(σ)).re + 4 * (-logDeriv L(σ + it, χ)).re + (-logDeriv L(σ + 2it, χ²)).re`.
* `DirichletCharacter.neg_re_logDeriv_LFunction_le_of_ball_bound`: Blaschke–Landau bound for a
  nonprincipal Dirichlet $L$-function on `closedBall s₀ R`.
* `DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound`: Blaschke–Landau bound for
  `riemannZeta` away from the pole `s = 1`.
* `DirichletCharacter.neg_re_logDeriv_sq_eq_one_le`: Euler-factor comparison between
  `(χ ^ 2).LFunction` and `riemannZeta` when `χ ^ 2 = 1` modulo `p ^ γ`.
-/

@[expose] public section

open Complex Real Filter Finset Metric
open scoped Topology ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open scoped LSeries.notation

namespace DirichletCharacter

/-! ### Section 1: Prime-power reduction, inverse bounds, and the 3-4-1 inequality -/

/-- For any prime `p`, `γ : ℕ`, and nonprincipal character `χ : DirichletCharacter ℂ (p ^ γ)`,
`χ.LFunction s = χ.primitiveCharacter.LFunction s` for all `s : ℂ`. -/
theorem LFunction_eq_LFunction_primitiveCharacter_of_primePow {p γ : ℕ} (hp : p.Prime)
    [NeZero (p ^ γ)] {χ : DirichletCharacter ℂ (p ^ γ)} [NeZero χ.conductor]
    (hne : χ ≠ 1) (s : ℂ) :
    χ.LFunction s = χ.primitiveCharacter.LFunction s := by
  have hdvd : χ.conductor ∣ p ^ γ := χ.conductor_dvd_level
  obtain ⟨k, hkγ, hcond⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_pos : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hcond
    have h1 : χ.primitiveCharacter = 1 := level_one' _ hcond
    have : χ = 1 := by
      rw [← changeLevel_primitiveCharacter (χ := χ), h1, changeLevel_one]
    exact hne this
  have hprim_ne1 : χ.primitiveCharacter ≠ 1 := by
    intro h1
    have : χ = 1 := by
      rw [← changeLevel_primitiveCharacter (χ := χ), h1, changeLevel_one]
    exact hne this
  have hL := LFunction_changeLevel hdvd χ.primitiveCharacter (s := s) (Or.inl hprim_ne1)
  rw [changeLevel_primitiveCharacter] at hL
  rw [hL]
  have hprod : ∏ r ∈ (p ^ γ).primeFactors,
      (1 - χ.primitiveCharacter r * (r : ℂ) ^ (-s)) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrp : r = p := by
      have h1 : r.Prime := Nat.prime_of_mem_primeFactors hr
      have h2 : r ∣ p ^ γ := Nat.dvd_of_mem_primeFactors hr
      exact (Nat.prime_dvd_prime_iff_eq h1 hp).mp (h1.dvd_of_dvd_pow h2)
    rw [hrp]
    have hpdvd : p ∣ χ.conductor := by
      rw [hcond]; exact dvd_pow_self p (by omega)
    have hzero : χ.primitiveCharacter p = 0 :=
      MulChar.map_nonunit _ fun hu ↦ (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hpdvd
    simp [hzero]
  rw [hprod, mul_one]

/-- Every nonprincipal Dirichlet character `χ` modulo `p ^ γ` has the same $L$-function as a
primitive nonprincipal Dirichlet character `ψ` modulo `p ^ k` with `1 ≤ k ≤ γ`. -/
theorem exists_primitive_primePow_LFunction_eq {p γ : ℕ} (hp : p.Prime) [NeZero (p ^ γ)]
    {χ : DirichletCharacter ℂ (p ^ γ)} (hne : χ ≠ 1) :
    ∃ (k : ℕ) (_ : NeZero (p ^ k)) (ψ : DirichletCharacter ℂ (p ^ k)),
      1 ≤ k ∧ k ≤ γ ∧ ψ.IsPrimitive ∧ ψ ≠ 1 ∧ ∀ s : ℂ, χ.LFunction s = ψ.LFunction s := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hdvd : χ.conductor ∣ p ^ γ := χ.conductor_dvd_level
  obtain ⟨k, hkγ, hcond⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk1 : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hcond
    have h1 : χ.primitiveCharacter = 1 := level_one' _ hcond
    have : χ = 1 := by
      rw [← changeLevel_primitiveCharacter (χ := χ), h1, changeLevel_one]
    exact hne this
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set ψ : DirichletCharacter ℂ (p ^ k) := changeLevel (by rw [hcond]) χ.primitiveCharacter
  have hψ_prim : ψ.IsPrimitive := by
    dsimp only [ψ]
    rw [isPrimitive_def, conductor_changeLevel,
      (isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive, hcond]
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    have hcond' : ψ.conductor = 1 := by rw [h1]; exact conductor_one
    have hpk : p ^ k = 1 := by rw [← hψ_prim, hcond']
    have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  refine ⟨k, inferInstance, ψ, hk1, hkγ, hψ_prim, hψ_ne1, fun s ↦ ?_⟩
  rw [LFunction_eq_LFunction_primitiveCharacter_of_primePow hp hne s]
  have hprim_ne1 : χ.primitiveCharacter ≠ 1 := by
    intro h1
    have : χ = 1 := by rw [← changeLevel_primitiveCharacter (χ := χ), h1, changeLevel_one]
    exact hne this
  have hL := LFunction_changeLevel (by rw [hcond] : χ.conductor ∣ p ^ k)
    χ.primitiveCharacter (s := s) (Or.inl hprim_ne1)
  change χ.primitiveCharacter.LFunction s =
    (changeLevel (by rw [hcond]) χ.primitiveCharacter).LFunction s
  rw [hL]
  have hprod : ∏ r ∈ (p ^ k).primeFactors,
      (1 - χ.primitiveCharacter r * (r : ℂ) ^ (-s)) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrp : r = p := by
      have h1 : r.Prime := Nat.prime_of_mem_primeFactors hr
      have h2 : r ∣ p ^ k := Nat.dvd_of_mem_primeFactors hr
      exact (Nat.prime_dvd_prime_iff_eq h1 hp).mp (h1.dvd_of_dvd_pow h2)
    rw [hrp]
    have hpdvd : p ∣ χ.conductor := by rw [hcond]; exact dvd_pow_self p (by omega)
    have hzero : χ.primitiveCharacter p = 0 :=
      MulChar.map_nonunit _ fun hu ↦ (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hpdvd
    simp [hzero]
  rw [hprod, mul_one]

/-- On `1 < s.re`, the inverse of `χ.LFunction s` satisfies
`‖(χ.LFunction s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)`. -/
theorem inv_norm_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(χ.LFunction s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsumm_f : LSeriesSummable (↗χ * ↗μ) s :=
    LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hmul : χ.LFunction s * L (↗χ * ↗μ) s = 1 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hinv : (χ.LFunction s)⁻¹ = L (↗χ * ↗μ) s := inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  have hsumm_re : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s.re) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hs
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗μ) s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ s.re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      have hf1 : ‖(↗χ * ↗μ) n‖ ≤ 1 := by
        simp only [Pi.mul_apply, norm_mul, Complex.norm_intCast]
        have hμ : |(μ n : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        exact (mul_le_mul (χ.norm_le_one _) hμ (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact div_le_div_of_nonneg_right hf1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hre_ne : (s.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hre_eq : ∑' n : ℕ, ((1 : ℝ) / (n : ℝ) ^ s.re) = (riemannZeta (s.re : ℂ)).re := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.re_tsum]
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Complex.zero_cpow hre_ne, Real.zero_rpow (by linarith : s.re ≠ 0)]
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    · have h1 := (LSeriesSummable_one_iff (s := (s.re : ℂ))).mpr (by simpa using hs)
      refine h1.congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, Complex.zero_cpow hre_ne]
      · simp [LSeries.term_of_ne_zero hn]
  calc ‖L (↗χ * ↗μ) s‖ ≤ ∑' n : ℕ, ‖LSeries.term (↗χ * ↗μ) s n‖ :=
        norm_tsum_le_tsum_norm hsumm_f.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s.re := hsumm_f.norm.tsum_le_tsum hterm_le hsumm_re
    _ = (riemannZeta (s.re : ℂ)).re := hre_eq
    _ ≤ ‖riemannZeta (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ 1 + 1 / (s.re - 1) := by
        simpa using
          RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (s.re : ℂ)) (by simpa using hs)

/-- On `1 < s.re`, the inverse of `riemannZeta s` satisfies
`‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)`. -/
theorem inv_norm_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have h1 := inv_norm_LFunction_le (1 : DirichletCharacter ℂ 1) hs
  rwa [LFunction_modOne_eq] at h1

/-- Pole upper bound for `-Re(ζ'/ζ(σ))` on `1 < σ ≤ 2`. -/
theorem exists_neg_re_logDeriv_zeta_real_le :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀ := by
  obtain ⟨C, _, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  refine ⟨max 1 (C * Real.log 2), le_max_left _ _, fun σ hσ1 hσ2 ↦ ?_⟩
  have hmem : (σ : ℂ) ∈ closedBall ((2 : ℂ) + ((0 : ℝ) : ℂ) * I) 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : (σ : ℂ) - ((2 : ℂ) + ((0 : ℝ) : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hne1 : (σ : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hζne : riemannZeta (σ : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simpa using hσ1.le)
  have hbd := hpf 0 (σ : ℂ) hmem hne1 hζne
  simp only [abs_zero, zero_add] at hbd
  set S := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((0 : ℝ) : ℂ) * I) 4
  have hsum_nn : 0 ≤ (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / ((σ : ℂ) - ρ)).re := by
    rw [Complex.re_sum]
    refine sum_nonneg fun ρ hρ ↦ ?_
    have hρ0 : riemannZeta₁ ρ = 0 := (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
    have hρ_re : ρ.re < 1 := by
      rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hρ0 with h | h
      · linarith
      · linarith [h.2]
    have hsub_re : 0 < ((σ : ℂ) - ρ).re := by simp; linarith
    have hre : ((RiemannZeta.zetaZeroOrder ρ : ℂ) / ((σ : ℂ) - ρ)).re =
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (((σ : ℂ) - ρ).re / ‖(σ : ℂ) - ρ‖ ^ 2) := by
      rw [div_eq_mul_inv, Complex.inv_def, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
    rw [hre]; positivity
  have hre_le : -(logDeriv riemannZeta (σ : ℂ) + ((σ : ℂ) - 1)⁻¹ -
      ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / ((σ : ℂ) - ρ)).re ≤ C * Real.log 2 :=
    (neg_re _ ▸ Complex.re_le_norm _).trans (by rw [norm_neg]; exact hbd)
  have hinv_re : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show ((σ : ℂ) - 1)⁻¹ = (((σ - 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, one_div]
  simp only [sub_re, add_re, hinv_re] at hre_le
  linarith [le_max_right (1 : ℝ) (C * Real.log 2)]

/-- **Dirichlet 3-4-1 trigonometric inequality**: for any Dirichlet character `χ` mod `q`,
`σ > 1`, and `t : ℝ`,
`0 ≤ 3 * (-logDeriv ζ(σ)).re + 4 * (-logDeriv L(σ + it, χ)).re + (-logDeriv L(σ + 2it, χ²)).re`. -/
theorem three_four_one_logDeriv_LFunction_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(logDeriv riemannZeta (σ : ℂ)).re) +
        4 * (-(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re) +
        (-(logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re) := by
  have hterm_re : ∀ (ψ : DirichletCharacter ℂ q) (y : ℝ) (n : ℕ),
      (LSeries.term (fun k : ℕ ↦ ψ k * (Λ k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n).re =
        if n = 0 then 0 else
          (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (ψ n * (n : ℂ) ^ (-(I * (y : ℂ)))).re := by
    intro ψ y n
    set s : ℂ := (σ : ℂ) + (y : ℂ) * I
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [hn, ↓reduceIte]
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
      have hsplit : (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (y : ℂ))) := by
        have hre : -s = (-σ : ℂ) + (-(I * (y : ℂ))) := by apply Complex.ext <;> simp [s]
        rw [hre, Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast,
          Complex.ofReal_cpow hn_pos.le, Complex.ofReal_neg]
      rw [hsplit]
      have hrew : ψ n * (Λ n : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (y : ℂ)))) =
          (((Λ n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * (ψ n * (n : ℂ) ^ (-(I * (y : ℂ)))) := by
        push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]
  have hrep_char : ∀ (ψ : DirichletCharacter ℂ q) (y : ℝ),
      -(logDeriv ψ.LFunction ((σ : ℂ) + (y : ℂ) * I)).re =
        ∑' n : ℕ, if n = 0 then 0 else
          (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (ψ n * (n : ℂ) ^ (-(I * (y : ℂ)))).re := by
    intro ψ y
    set s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hs : 1 < s.re := by simpa [s] using hσ
    have hlog := ψ.logDeriv_LFunction_eq_neg_LSeries hs
    have heq : -(logDeriv ψ.LFunction s) = LSeries (fun k : ℕ ↦ ψ k * (Λ k : ℂ)) s := by
      rw [hlog, neg_neg]; rfl
    rw [show -(logDeriv ψ.LFunction s).re = (-(logDeriv ψ.LFunction s)).re by simp, heq]
    have hsumm : Summable (LSeries.term (fun k : ℕ ↦ ψ k * (Λ k : ℂ)) s) :=
      LSeriesSummable_twist_vonMangoldt ψ hs
    rw [LSeries, Complex.re_tsum hsumm]
    exact tsum_congr (hterm_re ψ y)
  have hsumm_char : ∀ (ψ : DirichletCharacter ℂ q) (y : ℝ), Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (ψ n * (n : ℂ) ^ (-(I * (y : ℂ)))).re) := by
    intro ψ y
    have hs : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simpa using hσ
    exact (Complex.reCLM.summable (LSeriesSummable_twist_vonMangoldt ψ hs)).congr (hterm_re ψ y)
  have hrep_zeta : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ) := by
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have heq : -(logDeriv riemannZeta (σ : ℂ)) = LSeries (fun k : ℕ ↦ (Λ k : ℂ)) (σ : ℂ) := by
      rw [hL, logDeriv_apply]; ring
    rw [show -(logDeriv riemannZeta (σ : ℂ)).re = (-(logDeriv riemannZeta (σ : ℂ))).re by simp,
      heq]
    have hsumm := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    rw [LSeries, Complex.re_tsum hsumm]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [hn, ↓reduceIte]
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsumm_zeta : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ)) := by
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    refine (Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)).congr
      fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [hn, ↓reduceIte, Complex.reCLM_apply]
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrep_zeta, hrep_char χ t, hrep_char (χ ^ 2) (2 * t), ← tsum_mul_left, ← tsum_mul_left,
    ← (hsumm_zeta.mul_left 3).tsum_add ((hsumm_char χ t).mul_left 4),
    ← ((hsumm_zeta.mul_left 3).add ((hsumm_char χ t).mul_left 4)).tsum_add
      (hsumm_char (χ ^ 2) (2 * t))]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
    have hz2 : (χ ^ 2) n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) = z ^ 2 := by
      have hpow_char : (χ ^ 2) n = (χ n) ^ 2 := by
        simpa using MulChar.pow_apply' χ two_ne_zero (n : ZMod q)
      have hpow_n : (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) =
          ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
        rw [sq, ← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
      rw [hpow_char, hpow_n]; dsimp only [z]; ring
    rw [hz2]
    have hcoeff : 0 ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have htrig : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
      have hnorm : ‖z‖ ≤ 1 := by
        dsimp only [z]
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hre0 : (-(I * (t : ℂ))).re = 0 := by simp
        rw [hre0, Real.rpow_zero, mul_one]
        exact χ.norm_le_one _
      have hnorm_sq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith [norm_nonneg z]
      have hz2_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      rw [hz2_re]
      nlinarith [sq_nonneg (1 + z.re)]
    have hfac : 3 * ((Λ n : ℝ) * (n : ℝ) ^ (-σ)) +
        4 * ((Λ n : ℝ) * (n : ℝ) ^ (-σ) * z.re) +
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (z ^ 2).re =
        ((Λ n : ℝ) * (n : ℝ) ^ (-σ)) * (3 + 4 * z.re + (z ^ 2).re) := by ring
    rw [hfac]
    exact mul_nonneg hcoeff htrig

/-! ### Section 2: Blaschke–Borel–Carathéodory–Landau lemmas -/

private lemma logDeriv_finset_prod_pow {S : Finset ℂ} {f : ℂ → ℂ → ℂ} {m : ℂ → ℕ} {z : ℂ}
    (hne : ∀ ρ ∈ S, f ρ z ≠ 0) (hd : ∀ ρ ∈ S, DifferentiableAt ℂ (f ρ) z) :
    logDeriv (fun w ↦ ∏ ρ ∈ S, (f ρ w) ^ m ρ) z =
      ∑ ρ ∈ S, (m ρ : ℂ) * logDeriv (f ρ) z := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hfa : (f a z) ^ m a ≠ 0 := pow_ne_zero _ (hne a (mem_cons_self a s))
    have hfs : (∏ ρ ∈ s, (f ρ z) ^ m ρ) ≠ 0 :=
      prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hne ρ (mem_cons_of_mem hρ))
    have hda : DifferentiableAt ℂ (fun w ↦ (f a w) ^ m a) z :=
      (hd a (mem_cons_self a s)).pow _
    have hds : DifferentiableAt ℂ (fun w ↦ ∏ ρ ∈ s, (f ρ w) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ hρ ↦ (hd ρ (mem_cons_of_mem hρ)).pow _
    have hfn : (fun w ↦ ∏ ρ ∈ cons a s has, (f ρ w) ^ m ρ) =
        (fun w ↦ (f a w) ^ m a) * (fun w ↦ ∏ ρ ∈ s, (f ρ w) ^ m ρ) := by
      ext w; simp only [prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hfa hfs hda hds,
      ih (fun ρ hρ ↦ hne ρ (mem_cons_of_mem hρ)) (fun ρ hρ ↦ hd ρ (mem_cons_of_mem hρ)),
      sum_cons]
    congr 1
    rw [logDeriv_apply, logDeriv_apply]
    have hdp : HasDerivAt (fun w ↦ (f a w) ^ m a)
        ((m a : ℂ) * (f a z) ^ (m a - 1) * deriv (f a) z) z :=
      (hd a (mem_cons_self a s)).hasDerivAt.pow (m a)
    rw [hdp.deriv]
    rcases m a with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; rw [pow_succ]; field_simp [hne a (mem_cons_self a s)]

private lemma blaschke_factor_sphere_norm {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ sphere s₀ R) :
    ‖((R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)))‖ = ‖z - ρ‖ := by
  have hw : ‖z - s₀‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hww : (z - s₀) * conj (z - s₀) = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; rfl
  have hconj : conj (z - ρ) = conj (z - s₀) - conj (ρ - s₀) := by
    rw [← map_sub]; congr 1; ring
  have hid : (R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀) = (z - s₀) * conj (z - ρ) := by
    rw [← hww, hconj]; ring
  rw [hid, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, hw, Complex.norm_conj, inv_mul_cancel_left₀ hR.ne']

private lemma meromorphicOrderAt_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [prod_empty, notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]; rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; simp only [prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      ((Differentiable.fun_finsetProd fun ρ _ ↦
        (differentiable_id.sub_const ρ).pow (m ρ)).analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza; simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq,
            hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]; rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza; simp [has]
    · simp only [mem_cons, hza, false_or, ↓reduceIte, zero_add]

private lemma blaschke_logDeriv_eq {F g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℕ} {s₀ : ℂ} {R : ℝ}
    (hR_pos : 0 < R) (hF_diff : DifferentiableOn ℂ F (closedBall s₀ R))
    (hg_diff : DifferentiableOn ℂ g (closedBall s₀ R))
    (hs₀_notS : s₀ ∉ S) (hFs₀_ne : F s₀ ≠ 0) (hgs₀_ne : g s₀ ≠ 0)
    (hgp_eq : ∀ z ∈ closedBall s₀ R,
      g z * (∏ ρ ∈ S, (z - ρ) ^ m ρ) =
        F z * (∏ ρ ∈ S, ((R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))) ^ m ρ)) :
    logDeriv g s₀ =
      logDeriv F s₀ -
        ∑ ρ ∈ S, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ m ρ
  set fD : ℂ → ℂ → ℂ := fun ρ z ↦
    (R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))
  set D : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (fD ρ z) ^ m ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  have hD_diff : Differentiable ℂ D :=
    Differentiable.fun_finsetProd fun ρ _ ↦
      ((differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_id.sub_const s₀))).const_mul _ |>.pow _
  have hPs₀_ne : P s₀ ≠ 0 :=
    prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hs₀_notS (h ▸ hρ))
  have hfD_s₀ : ∀ ρ, fD ρ s₀ = (R : ℂ) := fun ρ ↦ by
    dsimp only [fD]
    simp [sq, inv_mul_cancel_left₀ (show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne')]
  have hDs₀_ne : D s₀ ≠ 0 :=
    prod_ne_zero_iff.mpr fun ρ _ ↦ pow_ne_zero _ (by rw [hfD_s₀]; exact_mod_cast hR_pos.ne')
  have hgp_nhds : (fun z ↦ g z * P z) =ᶠ[𝓝 s₀] (fun z ↦ F z * D z) := by
    filter_upwards [closedBall_mem_nhds s₀ hR_pos] with z hz using hgp_eq z hz
  have hld_eq : logDeriv (fun z ↦ g z * P z) s₀ = logDeriv (fun z ↦ F z * D z) s₀ := by
    rw [logDeriv_apply, logDeriv_apply, hgp_nhds.deriv_eq, hgp_nhds.eq_of_nhds]
  have hg_at : DifferentiableAt ℂ g s₀ :=
    (hg_diff.mono ball_subset_closedBall s₀ (mem_ball_self hR_pos)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hR_pos))
  have hF_at : DifferentiableAt ℂ F s₀ :=
    (hF_diff.mono ball_subset_closedBall s₀ (mem_ball_self hR_pos)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hR_pos))
  rw [show (fun z ↦ g z * P z) = g * P from rfl,
    show (fun z ↦ F z * D z) = F * D from rfl,
    logDeriv_mul s₀ hgs₀_ne hPs₀_ne hg_at (hP_diff s₀),
    logDeriv_mul s₀ hFs₀_ne hDs₀_ne hF_at (hD_diff s₀)] at hld_eq
  have hld_P : logDeriv P s₀ = ∑ ρ ∈ S, (m ρ : ℂ) * (s₀ - ρ)⁻¹ := by
    have h1 := logDeriv_finset_prod_pow (S := S) (f := fun ρ w ↦ w - ρ) (m := m) (z := s₀)
      (fun ρ hρ ↦ sub_ne_zero.mpr fun h ↦ hs₀_notS (h ▸ hρ))
      (fun ρ _ ↦ differentiableAt_id.sub_const ρ)
    refine h1.trans (sum_congr rfl fun ρ _ ↦ ?_)
    have hd1 : HasDerivAt (fun w : ℂ ↦ w - ρ) 1 s₀ := (hasDerivAt_id s₀).sub_const ρ
    rw [logDeriv_apply, hd1.deriv, one_div]
  have hld_D : logDeriv D s₀ = ∑ ρ ∈ S, (m ρ : ℂ) * (conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
    have h1 := logDeriv_finset_prod_pow (S := S) (f := fD) (m := m) (z := s₀)
      (fun ρ _ ↦ by rw [hfD_s₀]; exact_mod_cast hR_pos.ne')
      (fun ρ _ ↦ (((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (differentiableAt_id.sub_const s₀))).const_mul _))
    refine h1.trans (sum_congr rfl fun ρ _ ↦ ?_)
    have hhd : HasDerivAt (fD ρ) ((R : ℂ)⁻¹ * (-conj (ρ - s₀))) s₀ := by
      have hsub : HasDerivAt (fun w : ℂ ↦ w - s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
      have hmul : HasDerivAt (fun w : ℂ ↦ conj (ρ - s₀) * (w - s₀)) (conj (ρ - s₀)) s₀ := by
        simpa only [mul_one] using hsub.const_mul (conj (ρ - s₀))
      exact (hmul.const_sub ((R : ℂ) ^ 2)).const_mul (R : ℂ)⁻¹
    rw [logDeriv_apply, hhd.deriv, hfD_s₀,
      show -conj (ρ - s₀) = conj (s₀ - ρ) by rw [← map_neg, neg_sub]]
    congr 1; field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne']
  rw [hld_P, hld_D] at hld_eq
  have hsub_sum : (∑ ρ ∈ S, (m ρ : ℂ) * (s₀ - ρ)⁻¹) -
      (∑ ρ ∈ S, (m ρ : ℂ) * (conj (s₀ - ρ) / (R : ℂ) ^ 2)) =
      ∑ ρ ∈ S, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun ρ _ ↦ by ring
  linear_combination hld_eq - hsub_sum

/-- Core Borel–Carathéodory Blaschke estimate for a function `F` holomorphic on `closedBall s₀ R`
with finite zero set `S` inside `closedBall s₀ (R / 2)` (factored as `F = P * q` with `q`
holomorphic on `closedBall s₀ R` and nonvanishing on `closedBall s₀ (R / 2)`). -/
private lemma neg_re_logDeriv_le_of_blaschke_factorization
    {F q : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℕ} {s₀ : ℂ} {R M : ℝ}
    (hR_pos : 0 < R) (hM : 2 ≤ M)
    (hF_diff : DifferentiableOn ℂ F (closedBall s₀ R))
    (hq_diff : DifferentiableOn ℂ q (closedBall s₀ R))
    (hS_sub : ∀ ρ ∈ S, ρ ∈ closedBall s₀ (R / 2))
    (hs₀_notS : s₀ ∉ S)
    (hprod : ∀ z ∈ closedBall s₀ R, F z = (∏ ρ ∈ S, (z - ρ) ^ m ρ) * q z)
    (hq_ne : ∀ z ∈ closedBall s₀ (R / 2), q z ≠ 0)
    (hFs₀_ne : F s₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖F z / F s₀‖ ≤ M) :
    -(logDeriv F s₀).re +
      ∑ ρ ∈ S, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) ≤
      8 * Real.log M / R := by
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ m ρ
  set fD : ℂ → ℂ → ℂ := fun ρ z ↦
    (R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))
  set D : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (fD ρ z) ^ m ρ
  set g : ℂ → ℂ := fun z ↦ D z * q z
  have hD_diff : Differentiable ℂ D :=
    Differentiable.fun_finsetProd fun ρ _ ↦
      ((differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_id.sub_const s₀))).const_mul _ |>.pow _
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hfD_ne : ∀ z ∈ closedBall s₀ R, ∀ ρ ∈ S, fD ρ z ≠ 0 := fun z hz ρ hρ ↦ by
    dsimp only [fD]
    refine mul_ne_zero (inv_ne_zero (by exact_mod_cast hR_pos.ne')) ?_
    have hzR : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hρR : ‖ρ - s₀‖ ≤ R / 2 := by
      simpa only [mem_closedBall, dist_eq_norm] using hS_sub ρ hρ
    have hlt : ‖conj (ρ - s₀) * (z - s₀)‖ < ‖(R : ℂ) ^ 2‖ := by
      rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR_pos]
      nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
    intro h0; rw [sub_eq_zero.mp h0] at hlt; exact lt_irrefl _ hlt
  have hD_ne : ∀ z ∈ closedBall s₀ R, D z ≠ 0 := fun z hz ↦
    prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hfD_ne z hz ρ hρ)
  have hg_diff : DifferentiableOn ℂ g (closedBall s₀ R) := hD_diff.differentiableOn.mul hq_diff
  have hgp_eq : ∀ z ∈ closedBall s₀ R, g z * P z = F z * D z := fun z hz ↦ by
    dsimp only [g, P]; rw [hprod z hz]; ring
  have hs₀_mem : s₀ ∈ closedBall s₀ R := mem_closedBall_self hR_pos.le
  have hPs₀_ne : P s₀ ≠ 0 := hP_ne_of_notMem s₀ hs₀_notS
  have hgs₀_ne : g s₀ ≠ 0 := by
    have h1 := hgp_eq s₀ hs₀_mem
    intro h0; rw [h0, zero_mul] at h1
    exact mul_ne_zero hFs₀_ne (hD_ne s₀ hs₀_mem) h1.symm
  have hgs₀_ge : ‖F s₀‖ ≤ ‖g s₀‖ := by
    have hP_le_D : ‖P s₀‖ ≤ ‖D s₀‖ := by
      rw [norm_prod, norm_prod]
      refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have hfD_s₀ : fD ρ s₀ = (R : ℂ) := by
        dsimp only [fD]
        simp [sq, inv_mul_cancel_left₀ (show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne')]
      rw [hfD_s₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hρR : ‖s₀ - ρ‖ ≤ R / 2 := by
        rw [norm_sub_rev]
        simpa only [mem_closedBall, dist_eq_norm] using hS_sub ρ hρ
      linarith
    have h1 := congrArg norm (hgp_eq s₀ hs₀_mem)
    rw [norm_mul (g s₀) (P s₀), norm_mul (F s₀) (D s₀)] at h1
    have hPpos : 0 < ‖P s₀‖ := norm_pos_iff.mpr hPs₀_ne
    nlinarith [norm_nonneg (F s₀)]
  have hg_sphere : ∀ z ∈ sphere s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz ↦ by
    have hz_cl : z ∈ closedBall s₀ R := sphere_subset_closedBall hz
    have hz_notS : z ∉ S := fun h ↦ by
      have h1 : ‖z - s₀‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hz
      have h2 : ‖z - s₀‖ ≤ R / 2 := by
        simpa only [mem_closedBall, dist_eq_norm] using hS_sub z h
      linarith
    have hPz_ne : P z ≠ 0 := hP_ne_of_notMem z hz_notS
    have hPD_eq : ‖D z‖ = ‖P z‖ := by
      rw [norm_prod, norm_prod]
      refine prod_congr rfl fun ρ _ ↦ ?_
      rw [norm_pow, norm_pow, blaschke_factor_sphere_norm hR_pos hz]
    have hgz_eq : ‖g z‖ = ‖F z‖ := by
      have h1 := congrArg norm (hgp_eq z hz_cl)
      rw [norm_mul (g z) (P z), norm_mul (F z) (D z), hPD_eq] at h1
      exact mul_right_cancel₀ (norm_pos_iff.mpr hPz_ne).ne' h1
    rw [hgz_eq]
    have hbd := hbound z hz_cl
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hFs₀_ne)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hgs₀_ge (by linarith))
  have hg_ball : ∀ z ∈ closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz ↦ by
    have hdiffcl : DiffContOnCl ℂ g (ball s₀ R) :=
      ⟨hg_diff.mono ball_subset_closedBall,
        hg_diff.continuousOn.mono (by rw [closure_ball s₀ hR_pos.ne'])⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiffcl
      (fun w hw ↦ hg_sphere w (frontier_ball_subset_sphere hw))
      (by rwa [closure_ball s₀ hR_pos.ne'])
  have hg_ne_half : ∀ z ∈ ball s₀ (R / 2), g z ≠ 0 := fun z hz ↦ by
    have hz_cl : z ∈ closedBall s₀ (R / 2) := ball_subset_closedBall hz
    have hz_R : z ∈ closedBall s₀ R := closedBall_subset_closedBall (by linarith) hz_cl
    exact mul_ne_zero (hD_ne z hz_R) (hq_ne z hz_cl)
  have hsc : IsSimplyConnected (ball s₀ (R / 2)) := by
    have : ContractibleSpace (ball s₀ (R / 2)) := Metric.contractibleSpace_ball (by positivity)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨LogG, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (hg_diff.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    (by rintro ⟨z, hz, hz0⟩; exact hg_ne_half z hz hz0)
  set L₀ : ℂ → ℂ := fun w ↦ LogG (s₀ + w) - LogG s₀
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 (R / 2)) := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ LogG (s₀ + u)) w :=
      ((hLd (s₀ + w) hsw).differentiableAt (isOpen_ball.mem_nhds hsw)).comp w
        (differentiableAt_id.const_add s₀)
    exact (hcomp.sub_const (LogG s₀)).differentiableWithinAt
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hLeq' : ∀ z ∈ ball s₀ (R / 2), Complex.exp (LogG z) = g z := hLeq
  have hL₀_re : Set.MapsTo L₀ (ball 0 (R / 2)) {z | z.re ≤ Real.log M} := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hsw_R : s₀ + w ∈ closedBall s₀ R :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hsw)
    have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
    have hexp_eq : Complex.exp (L₀ w) = g (s₀ + w) / g s₀ := by
      dsimp only [L₀]; rw [Complex.exp_sub, hLeq' _ hsw, hLeq' _ hs₀_half]
    have hnorm_exp : Real.exp (L₀ w).re = ‖g (s₀ + w)‖ / ‖g s₀‖ := by
      rw [← Complex.norm_exp, hexp_eq, norm_div]
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    exact Real.log_le_log (div_pos (norm_pos_iff.mpr (hg_ne_half _ hsw))
      (norm_pos_iff.mpr hgs₀_ne))
      ((div_le_iff₀ (norm_pos_iff.mpr hgs₀_ne)).mpr (hg_ball _ hsw_R))
  have hL₀_sphere : ∀ w ∈ sphere (0 : ℂ) (R / 4), ‖L₀ w‖ ≤ 2 * Real.log M := fun w hw ↦ by
    have hwn : ‖w‖ = R / 4 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hw_ball : w ∈ ball (0 : ℂ) (R / 2) := by rw [mem_ball, dist_zero_right, hwn]; linarith
    have hbc := Complex.borelCaratheodory_zero hlogM_pos hL₀_diff hL₀_re (by positivity)
      hw_ball (by simp [L₀])
    rw [hwn] at hbc
    exact hbc.trans_eq (by field_simp [hR_pos.ne']; ring)
  have hdiffcl_L₀ : DiffContOnCl ℂ L₀ (ball 0 (R / 4)) := by
    have hsub : closedBall (0 : ℂ) (R / 4) ⊆ ball (0 : ℂ) (R / 2) :=
      closedBall_subset_ball (by linarith)
    exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub),
      hL₀_diff.continuousOn.mono (by rw [closure_ball (0 : ℂ) (by positivity)]; exact hsub)⟩
  have hderiv_bd : ‖deriv L₀ 0‖ ≤ 8 * Real.log M / R :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiffcl_L₀
      hL₀_sphere).trans_eq (by field_simp [hR_pos.ne']; ring)
  have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
  have hderiv_L₀ : deriv L₀ 0 = logDeriv g s₀ := by
    have h1 : HasDerivAt LogG (deriv LogG s₀) s₀ :=
      ((hLd s₀ hs₀_half).differentiableAt (isOpen_ball.mem_nhds hs₀_half)).hasDerivAt
    have h1' : HasDerivAt LogG (deriv LogG (s₀ + 0)) (s₀ + 0) := by simpa only [add_zero] using h1
    have h3 : HasDerivAt L₀ (deriv LogG (s₀ + 0) * 1) 0 :=
      (h1'.comp 0 ((hasDerivAt_id 0).const_add s₀)).sub_const (LogG s₀)
    rw [h3.deriv, add_zero, mul_one]
    exact TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs₀_half
  have hlogDeriv_g :=
    blaschke_logDeriv_eq hR_pos hF_diff hg_diff hs₀_notS hFs₀_ne hgs₀_ne hgp_eq
  have hre_neg : -(logDeriv g s₀).re ≤ 8 * Real.log M / R := by
    calc -(logDeriv g s₀).re = (-deriv L₀ 0).re := by rw [hderiv_L₀, neg_re]
      _ ≤ ‖-deriv L₀ 0‖ := Complex.re_le_norm _
      _ = ‖deriv L₀ 0‖ := norm_neg _
      _ ≤ 8 * Real.log M / R := hderiv_bd
  have hre_sum :
      (∑ ρ ∈ S, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2)).re =
      ∑ ρ ∈ S, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) := by
    rw [Complex.re_sum]; refine sum_congr rfl fun ρ _ ↦ ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, sub_re]
    congr 1
    have h1 : ((s₀ - ρ)⁻¹).re = (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 := by
      rw [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, sub_re, div_eq_mul_inv]
    have h2 : (conj (s₀ - ρ) / (R : ℂ) ^ 2).re = (s₀.re - ρ.re) / R ^ 2 := by
      rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, Complex.conj_re, sub_re, div_eq_mul_inv, mul_comm]
    rw [h1, h2]
  rw [hlogDeriv_g, sub_re, hre_sum] at hre_neg
  linarith

/-- Blaschke–Borel–Carathéodory–Landau lemma for a nonprincipal Dirichlet $L$-function
`χ.LFunction`. -/
theorem neg_re_logDeriv_LFunction_le_of_ball_bound {q₀ : ℕ} [NeZero q₀]
    {χ : DirichletCharacter ℂ q₀} (hne : χ ≠ 1) {s₀ : ℂ} {R M : ℝ}
    (hs₀_re : 1 < s₀.re) (hR_pos : 0 < R) (hM : 2 ≤ M)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖χ.LFunction z / χ.LFunction s₀‖ ≤ M) :
    -(logDeriv χ.LFunction s₀).re +
      ∑ ρ ∈ dirichletZerosInClosedBall χ s₀ (R / 2),
        (dirichletZeroOrder χ ρ : ℝ) *
          ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) ≤
      8 * Real.log M / R := by
  set S : Finset ℂ := dirichletZerosInClosedBall χ s₀ (R / 2)
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ dirichletZeroOrder χ ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  set q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ χ.LFunction z / P z) Set.univ
  have hqm : MeromorphicOn (fun z ↦ χ.LFunction z / P z) Set.univ :=
    fun z _ ↦ (analyticAt_LFunction_of_ne_one hne z).meromorphicAt.div
      (hP_diff.analyticAt z).meromorphicAt
  have hqnf : MeromorphicNFOn q Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hqord : ∀ z : ℂ, meromorphicOrderAt q z =
      if z ∈ S then 0 else ((dirichletZeroOrder χ z : ℤ) : WithTop ℤ) := fun z ↦ by
    dsimp only [q]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (Set.mem_univ z),
      fun_meromorphicOrderAt_div (analyticAt_LFunction_of_ne_one hne z).meromorphicAt
        (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_LFunction_eq hne z,
      meromorphicOrderAt_prod_sub_pow S (dirichletZeroOrder χ) z]
    split_ifs <;> simp
  have hq_an : ∀ z : ℂ, AnalyticAt ℂ q z := fun z ↦
    (hqnf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [hqord z]; split_ifs <;> simp
  have hq_diff : Differentiable ℂ q := fun z ↦ (hq_an z).differentiableAt
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hprod : ∀ z : ℂ, χ.LFunction z = P z * q z := fun z ↦ by
    have hge : χ.LFunction =ᶠ[𝓝[≠] z] fun w ↦ P w * q w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
          have : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z :=
            nhdsWithin_le_nhds
              ((S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne' hwS
          exact hw ⟨hwS, hne'⟩
        filter_upwards [hnot] with w hw using hP_ne_of_notMem w hw
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z), hPne]
        with w hqw hPw
      have hqw' : q w = χ.LFunction w / P w := hqw
      rw [hqw', mul_div_cancel₀ _ hPw]
    exact (((analyticAt_LFunction_of_ne_one hne z).continuousAt
      |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hq_an z)).continuousAt).mp hge).eq_of_nhds
  have hq_ne : ∀ z ∈ closedBall s₀ (R / 2), q z ≠ 0 := fun z hz ↦ by
    refine (hqnf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp ?_
    rw [hqord z]
    split_ifs with hzS
    · rfl
    · have hnz : χ.LFunction z ≠ 0 :=
        fun h0 ↦ hzS ((mem_dirichletZerosInClosedBall hne).mpr ⟨hz, h0⟩)
      simp [(dirichletZeroOrder_eq_zero_iff hne).mpr hnz]
  have hs₀_ne : χ.LFunction s₀ ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) hs₀_re.le
  have hs₀_notS : s₀ ∉ S := fun h ↦ hs₀_ne ((mem_dirichletZerosInClosedBall hne).mp h).2
  exact neg_re_logDeriv_le_of_blaschke_factorization hR_pos hM
    (differentiable_LFunction hne).differentiableOn hq_diff.differentiableOn
    (fun ρ hρ ↦ ((mem_dirichletZerosInClosedBall hne).mp hρ).1)
    hs₀_notS (fun z _ ↦ hprod z) hq_ne hs₀_ne hbound

/-- Blaschke–Borel–Carathéodory–Landau lemma for `riemannZeta` away from the pole `s = 1`
(specifically `1 ≤ |s₀.im|` and `R ≤ 1 / 2`). -/
theorem neg_re_logDeriv_riemannZeta_le_of_ball_bound
    {s₀ : ℂ} {R M : ℝ} (hs₀_re : 1 < s₀.re) (hs₀_im : 1 ≤ |s₀.im|)
    (hR_pos : 0 < R) (hR_le : R ≤ 1 / 2) (hM : 2 ≤ M)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖riemannZeta z / riemannZeta s₀‖ ≤ M) :
    -(logDeriv riemannZeta s₀).re +
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall s₀ (R / 2),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) ≤
      8 * Real.log M / R := by
  set S : Finset ℂ := RiemannZeta.zetaZerosInClosedBall s₀ (R / 2)
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ RiemannZeta.zetaZeroOrder ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  set q₁ : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ riemannZeta₁ z / P z) Set.univ
  have hqm : MeromorphicOn (fun z ↦ riemannZeta₁ z / P z) Set.univ :=
    fun z _ ↦ (RiemannZeta.analyticAt_riemannZeta₁ z).meromorphicAt.div
      (hP_diff.analyticAt z).meromorphicAt
  have hqnf : MeromorphicNFOn q₁ Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hqord : ∀ z : ℂ, meromorphicOrderAt q₁ z =
      if z ∈ S then 0 else ((RiemannZeta.zetaZeroOrder z : ℤ) : WithTop ℤ) := fun z ↦ by
    dsimp only [q₁]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (Set.mem_univ z),
      fun_meromorphicOrderAt_div (RiemannZeta.analyticAt_riemannZeta₁ z).meromorphicAt
        (hP_diff.analyticAt z).meromorphicAt,
      RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq z,
      meromorphicOrderAt_prod_sub_pow S RiemannZeta.zetaZeroOrder z]
    split_ifs <;> simp
  have hq_an : ∀ z : ℂ, AnalyticAt ℂ q₁ z := fun z ↦
    (hqnf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [hqord z]; split_ifs <;> simp
  have hq₁_diff : Differentiable ℂ q₁ := fun z ↦ (hq_an z).differentiableAt
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hprod₁ : ∀ z : ℂ, riemannZeta₁ z = P z * q₁ z := fun z ↦ by
    have hge : riemannZeta₁ =ᶠ[𝓝[≠] z] fun w ↦ P w * q₁ w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
          have : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z :=
            nhdsWithin_le_nhds
              ((S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne' hwS
          exact hw ⟨hwS, hne'⟩
        filter_upwards [hnot] with w hw using hP_ne_of_notMem w hw
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z), hPne]
        with w hqw hPw
      have hqw' : q₁ w = riemannZeta₁ w / P w := hqw
      rw [hqw', mul_div_cancel₀ _ hPw]
    exact (((RiemannZeta.analyticAt_riemannZeta₁ z).continuousAt
      |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hq_an z)).continuousAt).mp hge).eq_of_nhds
  have hne1_ball : ∀ z ∈ closedBall s₀ R, z ≠ 1 := fun z hz hEq ↦ by
    subst hEq
    have h2 : |0 - s₀.im| ≤ R := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - s₀)
      simpa only [sub_im, one_im] using
        this.trans (by simpa [mem_closedBall, dist_eq_norm] using hz)
    rw [zero_sub, abs_neg] at h2
    linarith
  have hq₁_ne : ∀ z ∈ closedBall s₀ (R / 2), q₁ z ≠ 0 := fun z hz ↦ by
    refine (hqnf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp ?_
    rw [hqord z]
    split_ifs with hzS
    · rfl
    · have hnz : riemannZeta₁ z ≠ 0 :=
        fun h0 ↦ hzS (RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨hz, h0⟩)
      simp [RiemannZeta.zetaZeroOrder_eq_zero_iff.mpr hnz]
  set q : ℂ → ℂ := fun z ↦ (z - 1)⁻¹ * q₁ z
  have hF_diff : DifferentiableOn ℂ riemannZeta (closedBall s₀ R) := fun z hz ↦
    (differentiableAt_riemannZeta (hne1_ball z hz)).differentiableWithinAt
  have hq_diff : DifferentiableOn ℂ q (closedBall s₀ R) := fun z hz ↦
    (((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr (hne1_ball z hz))).mul
      (hq₁_diff z)).differentiableWithinAt
  have hprod : ∀ z ∈ closedBall s₀ R, riemannZeta z = P z * q z := fun z hz ↦ by
    dsimp only [q]
    rw [riemannZeta_eq_inv_sub_mul (hne1_ball z hz), hprod₁ z]; ring
  have hq_ne : ∀ z ∈ closedBall s₀ (R / 2), q z ≠ 0 := fun z hz ↦ by
    have hzR : z ∈ closedBall s₀ R := closedBall_subset_closedBall (by linarith) hz
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (hne1_ball z hzR))) (hq₁_ne z hz)
  have hs₀_ne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs₀_re.le
  have hs₀_mem : s₀ ∈ closedBall s₀ R := mem_closedBall_self hR_pos.le
  have hs₀_notS : s₀ ∉ S := fun h ↦ by
    have h0 := (RiemannZeta.mem_zetaZerosInClosedBall.mp h).2
    exact hs₀_ne ((RiemannZeta.riemannZeta₁_eq_zero_iff (hne1_ball s₀ hs₀_mem)).mp h0)
  exact neg_re_logDeriv_le_of_blaschke_factorization hR_pos hM hF_diff hq_diff
    (fun ρ hρ ↦ (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).1)
    hs₀_notS hprod hq_ne hs₀_ne hbound

/-! ### Section 3: Blaschke summand nonnegativity and Euler-factor comparison -/

/-- Blaschke summand nonnegativity for a zero of a nonprincipal Dirichlet $L$-function. -/
theorem dirichlet_blaschke_term_nonneg {q₀ : ℕ} [NeZero q₀]
    {χ : DirichletCharacter ℂ q₀} (hne : χ ≠ 1) {η R t₀ : ℝ} (hη : 0 < η) (hR : 0 < R) {r : ℂ}
    (hr : r ∈ dirichletZerosInClosedBall χ (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) (R / 2)) :
    0 ≤ (dirichletZeroOrder χ r : ℝ) *
      ((1 + η - r.re) / ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ ^ 2 -
        (1 + η - r.re) / R ^ 2) := by
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  have hr0 := ((mem_dirichletZerosInClosedBall hne).mp hr).2
  have hr_re : r.re < 1 := by
    by_contra h
    push Not at h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h hr0
  have hr_dist : ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ ≤ R / 2 := by
    rw [norm_sub_rev]
    simpa only [mem_closedBall, dist_eq_norm] using ((mem_dirichletZerosInClosedBall hne).mp hr).1
  have hne0 : 0 < ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ := by
    rw [norm_pos_iff]; intro hEq
    have := congrArg Complex.re (sub_eq_zero.mp hEq); simp at this; linarith
  rw [sub_nonneg]
  exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hne0)
    (by nlinarith [norm_nonneg ((((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r)])

/-- Blaschke summand nonnegativity for a zero of `riemannZeta`. -/
theorem zeta_blaschke_term_nonneg {η R t₀ : ℝ} (hη : 0 < η) (hR : 0 < R) {r : ℂ}
    (hr : r ∈ RiemannZeta.zetaZerosInClosedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) (R / 2)) :
    0 ≤ (RiemannZeta.zetaZeroOrder r : ℝ) *
      ((1 + η - r.re) / ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ ^ 2 -
        (1 + η - r.re) / R ^ 2) := by
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  have hr0 := (RiemannZeta.mem_zetaZerosInClosedBall.mp hr).2
  have hr_re : r.re < 1 := by
    rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hr0 with h | h
    · linarith
    · linarith [h.2]
  have hr_dist : ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ ≤ R / 2 := by
    rw [norm_sub_rev]
    simpa only [mem_closedBall, dist_eq_norm] using (RiemannZeta.mem_zetaZerosInClosedBall.mp hr).1
  have hne0 : 0 < ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ := by
    rw [norm_pos_iff]; intro hEq
    have := congrArg Complex.re (sub_eq_zero.mp hEq); simp at this; linarith
  rw [sub_nonneg]
  exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hne0)
    (by nlinarith [norm_nonneg ((((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r)])

/-- For a character `χ` mod `p ^ γ` with `χ ^ 2 = 1`, `-Re(logDeriv (χ ^ 2).LFunction s)` differs
from `-Re(logDeriv riemannZeta s)` by at most `log p / (p - 1)` on `1 < s.re`. -/
theorem neg_re_logDeriv_sq_eq_one_le {p γ : ℕ} (hp : p.Prime) [NeZero (p ^ γ)]
    {χ : DirichletCharacter ℂ (p ^ γ)} (hsq : χ ^ 2 = 1) (hγ : 1 ≤ γ)
    {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (χ ^ 2).LFunction s).re ≤
      -(logDeriv riemannZeta s).re + Real.log p / ((p : ℝ) - 1) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpf : (p ^ γ).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have heq : (χ ^ 2).LFunction =ᶠ[𝓝 s] fun z : ℂ ↦ (1 - (p : ℂ) ^ (-z)) * riemannZeta z := by
    filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds hs1] with z hz
    rw [hsq]
    have htriv := LFunctionTrivChar_eq_mul_riemannZeta (N := p ^ γ) hz
    rw [hpf, Finset.prod_singleton] at htriv
    exact htriv
  have hld_eq : logDeriv (χ ^ 2).LFunction s =
      logDeriv (fun z : ℂ ↦ (1 - (p : ℂ) ^ (-z)) * riemannZeta z) s := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have hpow_norm : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re,
      Real.rpow_neg hp_pos.le, one_div]
    refine inv_anti₀ hp_pos ?_
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hp_gt1.le hs.le
  have hfac_norm : 1 - 1 / (p : ℝ) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rw [norm_one] at htri
    linarith
  have hfac_ne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfac_norm
    have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hp_gt1
    linarith
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hhd : HasDerivAt (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log (p : ℂ)) s := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ (-z))
        ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s := by
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact (hasDerivAt_id s).neg.const_cpow (Or.inl hp_ne)
    simpa only [mul_neg, mul_one, neg_neg] using h1.const_sub (1 : ℂ)
  have hld_mul :=
    logDeriv_mul s hfac_ne hζ_ne hhd.differentiableAt (differentiableAt_riemannZeta hs1)
  have hld_fac : logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s =
      (p : ℂ) ^ (-s) * Complex.log (p : ℂ) / (1 - (p : ℂ) ^ (-s)) := by
    rw [logDeriv_apply, hhd.deriv]
  have hnorm_fac :
      ‖logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s‖ ≤ Real.log p / ((p : ℝ) - 1) := by
    rw [hld_fac, norm_div, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp_gt1.le)]
    have hnum : ‖((p : ℝ) : ℂ) ^ (-s)‖ * Real.log p ≤ (1 / (p : ℝ)) * Real.log p :=
      mul_le_mul_of_nonneg_right (by simpa only [Complex.ofReal_natCast] using hpow_norm)
        (Real.log_nonneg hp_gt1.le)
    have hden_pos : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hp_gt1
      linarith
    calc ‖((p : ℝ) : ℂ) ^ (-s)‖ * Real.log p / ‖1 - ((p : ℝ) : ℂ) ^ (-s)‖
        ≤ (1 / (p : ℝ)) * Real.log p / (1 - 1 / (p : ℝ)) :=
          div_le_div₀ (by positivity) hnum hden_pos
            (by simpa only [Complex.ofReal_natCast] using hfac_norm)
      _ = Real.log p / ((p : ℝ) - 1) := by
          have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hp_pos.ne', hp_sub]
  have hre_fac :
      -(logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s).re ≤ Real.log p / ((p : ℝ) - 1) :=
    calc -(logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s).re
        = (-logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s).re := (neg_re _).symm
      _ ≤ ‖-logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s‖ := Complex.re_le_norm _
      _ = ‖logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s‖ := norm_neg _
      _ ≤ Real.log p / ((p : ℝ) - 1) := hnorm_fac
  have hfn : (fun z : ℂ ↦ (1 - (p : ℂ) ^ (-z)) * riemannZeta z) =
      (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) * riemannZeta := rfl
  rw [hld_eq, hfn, hld_mul, add_re]
  linarith

/-- Ball ratio bound from a Richert strip bound of the form
`‖F z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2)) * Real.log (4 * H)`. -/
theorem richert_ball_ratio_bound {C_R B H R η : ℝ} (hC_R : 1 ≤ C_R) (hH : 16 ≤ H)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2) {F : ℂ → ℂ} {s₀ : ℂ} (hs₀_re : s₀.re = 1 + η)
    (hinv : ‖(F s₀)⁻¹‖ ≤ 1 + 1 / (s₀.re - 1))
    (hF : ∀ z ∈ closedBall s₀ R,
      ‖F z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H)) :
    ∀ z ∈ closedBall s₀ R,
      ‖F z / F s₀‖ ≤ (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  intro z hz
  have hCR_nn : 0 ≤ C_R := by linarith
  have h4H_pos : 0 < 4 * H := by linarith
  have hlog_nn : 0 ≤ Real.log (4 * H) := Real.log_nonneg (by linarith)
  have hpow_nn : 0 ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := Real.rpow_nonneg h4H_pos.le _
  have hprod_nn : 0 ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) :=
    mul_nonneg (mul_nonneg hCR_nn hpow_nn) hlog_nn
  have hinv_bd : ‖(F s₀)⁻¹‖ ≤ 2 / η := by
    rw [hs₀_re, add_sub_cancel_left] at hinv
    have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).mpr (by linarith)
    have h2 : (2 : ℝ) / η = 1 / η + 1 / η := by ring
    linarith
  rw [div_eq_mul_inv, norm_mul]
  calc ‖F z‖ * ‖(F s₀)⁻¹‖
      ≤ (C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H)) * (2 / η) :=
        mul_le_mul (hF z hz) hinv_bd (norm_nonneg _) hprod_nn
    _ = (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by ring

end DirichletCharacter
