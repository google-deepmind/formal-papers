module

import PaperLib.NumberTheory.Diophantine.QuarticPadeApproximation
import PaperLib.NumberTheory.Diophantine.QuarticPadePolynomials
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# Ljunggren's Quartic Theorem via Diagonal Padé Approximants

Self-contained proof under standard Lean axioms of Ljunggren's theorem (1942): the only natural
number solutions to `x ^ 2 + 1 = 2 * y ^ 4` are `(1, 1)` and `(239, 13)`. The proof uses the shared
diagonal quartic Padé approximants to `(1 - z) ^ (1 / 4)` from
`PaperLib.NumberTheory.Diophantine.QuarticPadePolynomials` and
`PaperLib.NumberTheory.Diophantine.QuarticPadeApproximation` at `z = 2 / (1 + 239 * i)` to
eliminate `13 * y ≥ 332000 ^ 2`, then exhausts the small range via Pell descent and a finite
squareness check. It also deduces the quartic classification of `x ≥ 2` for which
`(x + 1) * (x ^ 2 + 1)` is a perfect square.

## Main declarations

- `Nat.ljunggren_sq_add_one_eq_two_mul_pow_four`
- `Nat.ljunggren_sq_add_one_eq_two_mul_pow_four_iff`
- `Nat.add_one_mul_sq_add_one_eq_sq_iff`
-/

public section

namespace Nat

/-! ### Part 1: Specialization of Diagonal Quartic Padé Approximants at `z = 2 / (1 + 239i)` -/

private def g239 : GaussianInt := ⟨1, 239⟩

private noncomputable def z239 : ℂ := 2 / (g239 : ℂ)

private noncomputable def alpha239 : ℂ := NumberTheory.QuarticPade.fourthRootSeries z239

private lemma g239_toComplex : (g239 : ℂ) = 1 + 239 * Complex.I :=
  Complex.ext (by simp [g239]) (by simp [g239])

private lemma g239_ne_zero : g239 ≠ 0 := by decide

private lemma norm_g239_bounds :
    (238 : ℝ) < ‖(g239 : ℂ)‖ ∧ ‖(g239 : ℂ)‖ < 240 := by
  have hsq : ‖(g239 : ℂ)‖ ^ 2 = 57122 := by
    rw [Complex.sq_norm, Complex.normSq_apply, g239_toComplex]; norm_num
  have hnn : 0 ≤ ‖(g239 : ℂ)‖ := norm_nonneg _
  constructor <;> nlinarith

private lemma norm_z239_lt : ‖z239‖ < 1 / 119 := by
  dsimp [z239]
  rw [norm_div, Complex.norm_ofNat,
    div_lt_div_iff₀ (by linarith [norm_g239_bounds.1]) (by norm_num)]
  linarith [norm_g239_bounds.1]

private lemma alpha239_pow_four : alpha239 ^ 4 = (239 + Complex.I) / (239 - Complex.I) := by
  have hz : ‖z239‖ < 1 := lt_trans norm_z239_lt (by norm_num)
  rw [alpha239, NumberTheory.QuarticPade.fourthRootSeries_pow_four hz, z239, g239_toComplex]
  have h1 : (1 : ℂ) + 239 * Complex.I ≠ 0 :=
    fun h ↦ by have := congrArg Complex.re h; simp at this
  have h2 : (239 : ℂ) - Complex.I ≠ 0 :=
    fun h ↦ by have := congrArg Complex.re h; simp at this
  field_simp [h1, h2]
  ring_nf; simp [Complex.I_sq]

private lemma norm_alpha239 : ‖alpha239‖ = 1 := by
  have h4 : ‖alpha239‖ ^ 4 = 1 := by
    rw [← norm_pow, alpha239_pow_four, norm_div,
      show ‖(239 : ℂ) + Complex.I‖ = ‖(239 : ℂ) - Complex.I‖ by
        rw [show (239 : ℂ) + Complex.I = starRingEnd ℂ ((239 : ℂ) - Complex.I) from
          Complex.ext (by simp) (by simp), Complex.norm_conj],
      div_self (by
        have hsq : ‖(239 : ℂ) - Complex.I‖ ^ 2 = 57122 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
        nlinarith [norm_nonneg ((239 : ℂ) - Complex.I)])]
  nlinarith [norm_nonneg alpha239, sq_nonneg (‖alpha239‖ - 1), sq_nonneg (‖alpha239‖ ^ 2 - 1)]

private lemma norm_A_sub_alpha_mul_B_le (m : ℕ) :
    ‖(NumberTheory.QuarticPade.padeNumInt m g239 : ℂ) -
        alpha239 * (NumberTheory.QuarticPade.padeDenInt m g239 : ℂ)‖ ≤
      ((2 * (m : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ m := by
  have hg_ne : (g239 : ℂ) ≠ 0 := by
    rw [ne_eq, GaussianInt.toComplex_eq_zero]; exact g239_ne_zero
  rw [NumberTheory.QuarticPade.padeNumInt_toComplex m hg_ne,
    NumberTheory.QuarticPade.padeDenInt_toComplex m hg_ne]
  have hfac :
      (4 : ℂ) ^ m * (g239 : ℂ) ^ m *
          Polynomial.aeval (2 / (g239 : ℂ)) (NumberTheory.QuarticPade.padeNumQ m) -
        alpha239 * ((4 : ℂ) ^ m * (g239 : ℂ) ^ m *
          Polynomial.aeval (2 / (g239 : ℂ)) (NumberTheory.QuarticPade.padeDenQ m)) =
      (4 : ℂ) ^ m * (g239 : ℂ) ^ m *
        (Polynomial.aeval z239 (NumberTheory.QuarticPade.padeNumQ m) -
          NumberTheory.QuarticPade.fourthRootSeries z239 *
            Polynomial.aeval z239 (NumberTheory.QuarticPade.padeDenQ m)) := by
    dsimp [z239, alpha239]; ring
  rw [hfac, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
  have hrem := NumberTheory.QuarticPade.norm_pade_remainder_le m
    (le_trans norm_z239_lt.le (by norm_num))
  have h1mz : (118 / 119 : ℝ) ≤ 1 - ‖z239‖ := by linarith [norm_z239_lt]
  have hden_pos : (0 : ℝ) < 4 * (1 - ‖z239‖) := by linarith
  have hfront : ((2 * (m : ℝ) + 1) / (4 * (1 - ‖z239‖))) * ‖z239‖ ≤ (2 * (m : ℝ) + 1) / 472 := by
    calc ((2 * (m : ℝ) + 1) / (4 * (1 - ‖z239‖))) * ‖z239‖
        ≤ ((2 * (m : ℝ) + 1) / (4 * (118 / 119))) * (1 / 119) := by
          gcongr; exact norm_z239_lt.le
      _ = (2 * (m : ℝ) + 1) / 472 := by ring
  have hbase : (4 : ℝ) * ‖(g239 : ℂ)‖ * (‖z239‖ ^ 2 / (4 * (1 - ‖z239‖))) ≤ 1 / 58 := by
    calc (4 : ℝ) * ‖(g239 : ℂ)‖ * (‖z239‖ ^ 2 / (4 * (1 - ‖z239‖)))
        ≤ 4 * 240 * ((1 / 119 : ℝ) ^ 2 / (4 * (118 / 119))) := by
          gcongr
          · exact norm_g239_bounds.2.le
          · exact norm_z239_lt.le
      _ ≤ 1 / 58 := by norm_num
  calc (4 : ℝ) ^ m * ‖(g239 : ℂ)‖ ^ m *
        ‖Polynomial.aeval z239 (NumberTheory.QuarticPade.padeNumQ m) -
          NumberTheory.QuarticPade.fourthRootSeries z239 *
            Polynomial.aeval z239 (NumberTheory.QuarticPade.padeDenQ m)‖
      ≤ (4 : ℝ) ^ m * ‖(g239 : ℂ)‖ ^ m *
          (((2 * (m : ℝ) + 1) / (4 * (1 - ‖z239‖))) *
            (‖z239‖ ^ 2 / (4 * (1 - ‖z239‖))) ^ m * ‖z239‖) := by gcongr
    _ = (((2 * (m : ℝ) + 1) / (4 * (1 - ‖z239‖))) * ‖z239‖) *
          ((4 : ℝ) * ‖(g239 : ℂ)‖ * (‖z239‖ ^ 2 / (4 * (1 - ‖z239‖)))) ^ m := by
          rw [mul_pow, mul_pow]; ring
    _ ≤ ((2 * (m : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ m := by gcongr

private lemma norm_B_le (m : ℕ) :
    ‖(NumberTheory.QuarticPade.padeDenInt m g239 : ℂ)‖ ≤ (3880 : ℝ) ^ m := by
  have hg_ne : (g239 : ℂ) ≠ 0 := by
    rw [ne_eq, GaussianInt.toComplex_eq_zero]; exact g239_ne_zero
  rw [NumberTheory.QuarticPade.padeDenInt_toComplex m hg_ne, norm_mul, norm_mul, norm_pow,
    norm_pow, Complex.norm_ofNat]
  have hQ := NumberTheory.QuarticPade.norm_aeval_padeDenQ_le m (2 / (g239 : ℂ))
  change _ ≤ _ at hQ
  calc (4 : ℝ) ^ m * ‖(g239 : ℂ)‖ ^ m *
        ‖Polynomial.aeval (2 / (g239 : ℂ)) (NumberTheory.QuarticPade.padeDenQ m)‖
      ≤ (4 : ℝ) ^ m * (240 : ℝ) ^ m * ((4 : ℝ) ^ m * (1 + 1 / 119 : ℝ) ^ m) := by
          gcongr
          · exact norm_g239_bounds.2.le
          · exact hQ.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                (by have hlt := norm_z239_lt; dsimp [z239] at hlt; linarith) m) (by positivity))
    _ = (4 * 240 * 4 * (1 + 1 / 119) : ℝ) ^ m := by rw [mul_pow, mul_pow, mul_pow]; ring
    _ ≤ (3880 : ℝ) ^ m := by gcongr; norm_num

/-! ### Part 2: Gaussian Integer Factorization, Large-Solution Elimination, and Pell Descent -/

private lemma gaussianInt_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hnorm : u.re * u.re + u.im * u.im = 1 := by
    simpa [Zsqrtd.norm_def] using (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) u).mpr hu
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    have : u.re * u.re ≤ 1 := by nlinarith [mul_self_nonneg u.im]
    have : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    have : u.im * u.im ≤ 1 := by nlinarith [mul_self_nonneg u.re]
    have : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi <;>
    try (rw [hr, hi] at hnorm; norm_num at hnorm; done)
  · right; left; ext <;> simp [hr, hi]
  · right; right; right; ext <;> simp [hr, hi]
  · right; right; left; ext <;> simp [hr, hi]
  · left; ext <;> simp [hr, hi]

private lemma gaussianInt_toComplex_star (z : GaussianInt) :
    ((star z : GaussianInt) : ℂ) = starRingEnd ℂ (z : ℂ) := Complex.ext (by simp) (by simp)
private lemma gaussianInt_norm_toComplex (z : GaussianInt) : ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ) := by
  rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm]
private lemma complex_ne_of_re {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun h0 ↦ h (by rw [h0]; rfl)
private lemma complex_ne_of_im {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun h0 ↦ h (by rw [h0]; rfl)

private lemma gaussianInt_factor_of_ljunggren {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 4) :
    ∃ w : GaussianInt, w.norm = 13 * (y : ℤ) ∧
      ‖((w : ℂ) / ((star w : GaussianInt) : ℂ)) ^ 4 - alpha239 ^ 4‖ ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
  have hy_pos : 1 ≤ y := by
    by_contra hy0; have hy : y = 0 := (by omega); subst hy; norm_num at h
  have hx_odd : Odd x := by
    rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ho
    · exfalso; have : (r + r) ^ 2 + 1 = 2 * (2 * r ^ 2) + 1 := (by ring); omega
    · exact ho
  rcases hx_odd with ⟨k, rfl⟩
  let γ : GaussianInt := ⟨(k : ℤ) + 1, -(k : ℤ)⟩; let γbar : GaussianInt := star γ
  have hky : ((k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 = (y : ℤ) ^ 4 := by
    have hZ : ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ 4 := by exact_mod_cast h
    push_cast at hZ; linarith
  have hmul : γ * γbar = (y : GaussianInt) ^ 4 := by
    rw [← Nat.cast_pow, show ((y ^ 4 : ℕ) : GaussianInt) = ⟨(y : ℤ) ^ 4, 0⟩ from
      Zsqrtd.ext (by change ((y ^ 4 : ℕ) : ℤ) = (y : ℤ) ^ 4; push_cast; rfl) rfl]
    ext
    · simp only [γ, γbar, Zsqrtd.star_mk]; dsimp; linear_combination hky
    · simp only [γ, γbar, Zsqrtd.star_mk]; dsimp; ring
  have hcop : IsCoprime γ γbar :=
    let m : GaussianInt := ⟨(k : ℤ) ^ 2 + (k : ℤ), 0⟩
    ⟨γbar - m * ⟨1, -1⟩, -m * ⟨1, 1⟩, by ext <;> simp [γ, γbar, m] <;> ring⟩
  obtain ⟨ζ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  have hζ_norm : ζ.norm = (y : ℤ) := by
    have hgn : γ.norm = (y : ℤ) ^ 4 := by simp [γ, Zsqrtd.norm_def]; linarith [hky]
    have hu1 : (u : GaussianInt).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
    have h4 : ζ.norm ^ 4 = (y : ℤ) ^ 4 := by
      have := congrArg Zsqrtd.norm hu
      simp only [pow_succ, pow_zero, Zsqrtd.norm_mul, one_mul, hu1, mul_one, hgn] at this
      linear_combination this
    have hfac : ((ζ.norm - y) * (ζ.norm + y)) * (ζ.norm ^ 2 + (y : ℤ) ^ 2) = 0 := by
      linear_combination h4
    have := GaussianInt.norm_nonneg ζ
    have : (0 : ℤ) < y := by exact_mod_cast hy_pos
    rcases Int.mul_eq_zero.mp hfac with h12 | h3
    · rcases Int.mul_eq_zero.mp h12 with h1 | h2 <;> linarith
    · exfalso; nlinarith
  have h1I_mul : (1 + Complex.I) * (γ : ℂ) = ((2 * k + 1 : ℕ) : ℂ) + Complex.I := by
    have hγ_eq : (⟨1, 1⟩ : GaussianInt) * γ = ⟨(2 * k + 1 : ℕ), 1⟩ := by ext <;> simp [γ]; omega
    simpa [map_mul, Complex.ext_iff] using congrArg GaussianInt.toComplex hγ_eq
  have h1I_conj : (1 - Complex.I) * ((star γ : GaussianInt) : ℂ) =
      ((2 * k + 1 : ℕ) : ℂ) - Complex.I := by
    have := congrArg (starRingEnd ℂ) h1I_mul
    rw [map_mul, map_add, map_add, map_one, Complex.conj_I, map_natCast,
      ← gaussianInt_toComplex_star] at this
    simpa [sub_eq_add_neg] using this
  have hζ_ne : (ζ : ℂ) ≠ 0 := fun h0 ↦ by
    have := gaussianInt_norm_toComplex ζ
    rw [h0, norm_zero, zero_pow (by norm_num), hζ_norm] at this
    have : y = 0 := by exact_mod_cast this.symm
    omega
  have hζbar_ne : ((star ζ : GaussianInt) : ℂ) ≠ 0 := by
    rw [gaussianInt_toComplex_star]; exact (map_ne_zero (starRingEnd ℂ)).mpr hζ_ne
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := complex_ne_of_re (by simp)
  have h1Im_ne : (1 : ℂ) - Complex.I ≠ 0 := complex_ne_of_re (by simp)
  have hx_ne_p : ((2 * k + 1 : ℕ) : ℂ) + Complex.I ≠ 0 := complex_ne_of_im (by simp)
  have hx_ne_m : ((2 * k + 1 : ℕ) : ℂ) - Complex.I ≠ 0 := complex_ne_of_im (by simp)
  have hγC : (γ : ℂ) = (ζ : ℂ) ^ 4 * ((u : GaussianInt) : ℂ) := by
    simpa [map_mul, map_pow] using congrArg GaussianInt.toComplex hu.symm
  have hγbarC : ((star γ : GaussianInt) : ℂ) =
      ((star ζ : GaussianInt) : ℂ) ^ 4 * ((star (u : GaussianInt) : GaussianInt) : ℂ) := by
    simpa only [map_mul, map_pow, ← gaussianInt_toComplex_star] using congrArg (starRingEnd ℂ) hγC
  have hstep : ∃ ζ₁ : GaussianInt, ζ₁.norm = (y : ℤ) ∧ ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
      ((ζ₁ : ℂ) / ((star ζ₁ : GaussianInt) : ℂ)) ^ 4 =
        (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + s) / (((2 * k + 1 : ℕ) : ℂ) - s)) := by
    have hcase_real (hu_eq : ((star (u : GaussianInt) : GaussianInt) : ℂ) = ((u : GaussianInt) : ℂ))
        (hu_ne : ((u : GaussianInt) : ℂ) ≠ 0) :
        ((ζ : ℂ) / ((star ζ : GaussianInt) : ℂ)) ^ 4 =
          (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + Complex.I) /
            (((2 * k + 1 : ℕ) : ℂ) - Complex.I)) := by
      rw [hγC] at h1I_mul; rw [hγbarC, hu_eq] at h1I_conj
      rw [div_pow, ← h1I_mul, ← h1I_conj]
      field_simp [hζbar_ne, hx_ne_m, h1I_ne, h1Im_ne, hu_ne]; ring_nf; simp [Complex.I_sq]; ring
    have hcase_imag (hu_eq : ((star (u : GaussianInt) : GaussianInt) : ℂ) =
          -((u : GaussianInt) : ℂ)) (hu_ne : ((u : GaussianInt) : ℂ) ≠ 0) :
        (((star ζ : GaussianInt) : ℂ) / ((star (star ζ) : GaussianInt) : ℂ)) ^ 4 =
          (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + (-Complex.I)) /
            (((2 * k + 1 : ℕ) : ℂ) - (-Complex.I))) := by
      rw [hγC] at h1I_mul; rw [hγbarC, hu_eq] at h1I_conj
      rw [star_star, div_pow, show ((2 * k + 1 : ℕ) : ℂ) + (-Complex.I) =
          ((2 * k + 1 : ℕ) : ℂ) - Complex.I by ring,
        show ((2 * k + 1 : ℕ) : ℂ) - (-Complex.I) = ((2 * k + 1 : ℕ) : ℂ) + Complex.I by ring,
        ← h1I_mul, ← h1I_conj]
      field_simp [hζ_ne, hx_ne_p, h1I_ne, h1Im_ne, hu_ne]; ring_nf; simp [Complex.I_sq]; ring
    rcases gaussianInt_unit_cases u.isUnit with hu1 | hu1 | hu1 | hu1
    · exact ⟨ζ, hζ_norm, Complex.I, Or.inl rfl, hcase_real (by rw [hu1, star_one])
        (by rw [hu1, map_one]; exact one_ne_zero)⟩
    · exact ⟨ζ, hζ_norm, Complex.I, Or.inl rfl, hcase_real (by rw [hu1, star_neg, star_one])
        (by rw [hu1, map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero)⟩
    · have huC : ((u : GaussianInt) : ℂ) = Complex.I := by
        rw [hu1]; exact Complex.ext (by simp) (by simp)
      exact ⟨star ζ, by simpa [Zsqrtd.norm_conj] using hζ_norm, -Complex.I, Or.inr rfl,
        hcase_imag (by rw [gaussianInt_toComplex_star, huC, Complex.conj_I])
          (huC ▸ Complex.I_ne_zero)⟩
    · have huC : ((u : GaussianInt) : ℂ) = -Complex.I := by
        rw [hu1]; exact Complex.ext (by simp) (by simp)
      exact ⟨star ζ, by simpa [Zsqrtd.norm_conj] using hζ_norm, -Complex.I, Or.inr rfl,
        hcase_imag (by rw [gaussianInt_toComplex_star, huC, map_neg, Complex.conj_I])
          (huC ▸ neg_ne_zero.mpr Complex.I_ne_zero)⟩
  rcases hstep with ⟨ζ₁, hζ₁_norm, s, hs, hζ₁_pow⟩
  let w : GaussianInt := ζ₁ * ⟨3, -2⟩
  have hw_norm : w.norm = 13 * (y : ℤ) := by
    simp only [w, Zsqrtd.norm_mul, hζ₁_norm]; norm_num [Zsqrtd.norm_def]; ring
  have hw_star : star w = star ζ₁ * ⟨3, 2⟩ := by ext <;> simp [w]
  have h32_pow : (((3 : ℂ) - 2 * Complex.I) / (3 + 2 * Complex.I)) ^ 4 =
      Complex.I * alpha239 ^ 4 := by
    rw [alpha239_pow_four, div_pow]
    field_simp [complex_ne_of_re (z := (3 : ℂ) + 2 * Complex.I) (by simp),
      complex_ne_of_re (z := (239 : ℂ) - Complex.I) (by simp)]
    apply Complex.ext <;> simp [pow_succ] <;> norm_num
  have hw_ratio : ((w : ℂ) / ((star w : GaussianInt) : ℂ)) ^ 4 =
      ((ζ₁ : ℂ) / ((star ζ₁ : GaussianInt) : ℂ)) ^ 4 * (Complex.I * alpha239 ^ 4) := by
    rw [← h32_pow, ← mul_pow]; congr 1
    rw [show (w : ℂ) = (ζ₁ : ℂ) * (3 - 2 * Complex.I) by
        simp only [w, map_mul]; congr 1; exact Complex.ext (by simp) (by simp),
      show ((star w : GaussianInt) : ℂ) = ((star ζ₁ : GaussianInt) : ℂ) * (3 + 2 * Complex.I) by
        rw [hw_star, map_mul, show ((⟨3, 2⟩ : GaussianInt) : ℂ) = 3 + 2 * Complex.I from
          Complex.ext (by simp) (by simp)], mul_div_mul_comm]
  have hw_norm_sq : ‖(w : ℂ)‖ ^ 2 = 13 * (y : ℝ) := by
    rw [gaussianInt_norm_toComplex, hw_norm]; push_cast; rfl
  have hR : (2 * (k : ℝ) + 1) ^ 2 + 1 = 2 * (y : ℝ) ^ 4 := by
    have : ((2 * k + 1 : ℕ) : ℝ) ^ 2 + 1 = 2 * (y : ℝ) ^ 4 := by exact_mod_cast h
    push_cast at this; linarith
  have hnorm_s : ‖((2 * k + 1 : ℕ) : ℂ) - s‖ = Real.sqrt (2 * (y : ℝ) ^ 4) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1; rcases hs with rfl | rfl <;> (simp; linarith)
  have hne_s : ((2 * k + 1 : ℕ) : ℂ) - s ≠ 0 := by
    rcases hs with rfl | rfl
    · exact hx_ne_m
    · simpa using hx_ne_p
  refine ⟨w, hw_norm, ?_⟩
  have hsimp : (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + s) / (((2 * k + 1 : ℕ) : ℂ) - s)) *
      (Complex.I * alpha239 ^ 4) - alpha239 ^ 4 =
      ((2 * s) / (((2 * k + 1 : ℕ) : ℂ) - s)) * alpha239 ^ 4 := by
    field_simp [hne_s]; ring_nf; simp [Complex.I_sq]; ring
  rw [hw_ratio, hζ₁_pow, hsimp, norm_mul, norm_div, norm_mul, Complex.norm_ofNat,
    show ‖s‖ = 1 by rcases hs with rfl | rfl <;> simp, mul_one, norm_pow, norm_alpha239, one_pow,
    mul_one, hnorm_s]
  have hw_pos : 0 < ‖(w : ℂ)‖ := by
    have : 0 < ‖(w : ℂ)‖ ^ 2 := by rw [hw_norm_sq]; positivity
    nlinarith [norm_nonneg (w : ℂ)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq_le : (2 * ‖(w : ℂ)‖ ^ 4) ^ 2 ≤ (240 * Real.sqrt (2 * (y : ℝ) ^ 4)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      show ‖(w : ℂ)‖ ^ 4 = (13 * (y : ℝ)) ^ 2 by rw [← hw_norm_sq]; ring]
    nlinarith [sq_nonneg ((y : ℝ) ^ 2)]
  nlinarith [show 0 ≤ 2 * ‖(w : ℂ)‖ ^ 4 by positivity,
    show 0 ≤ 240 * Real.sqrt (2 * (y : ℝ) ^ 4) by positivity]

private lemma exists_approx_of_w_large {w : GaussianInt} (hw : 332000 ≤ ‖(w : ℂ)‖)
    (h4 : ‖((w : ℂ) / ((star w : GaussianInt) : ℂ)) ^ 4 - alpha239 ^ 4‖ ≤ 240 / ‖(w : ℂ)‖ ^ 4) :
    ∃ p₀ q₀ : GaussianInt, ‖(q₀ : ℂ)‖ = ‖(w : ℂ)‖ ∧
      ‖(p₀ : ℂ) - alpha239 * (q₀ : ℂ)‖ ≤ 80 / ‖(w : ℂ)‖ ^ 3 := by
  let lam : ℂ := (w : ℂ) / ((star w : GaussianInt) : ℂ)
  let U : Finset GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}
  obtain ⟨v, hvU, hv_min⟩ := Finset.exists_min_image U (fun u ↦ ‖(u : ℂ) * lam - alpha239‖)
    ⟨1, by simp [U]⟩
  let μ : ℂ := (v : ℂ) * lam
  have hv_mem : v = 1 ∨ v = -1 ∨ v = ⟨0, 1⟩ ∨ v = ⟨0, -1⟩ := by simpa [U] using hvU
  have hv_mul_U : ∀ c ∈ U, c * v ∈ U := fun c hc ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hc hvU ⊢
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hvU with rfl | rfl | rfl | rfl <;> decide
  have hv4 : (v : ℂ) ^ 4 = 1 := by
    rcases hv_mem with rfl | rfl | rfl | rfl
    · simp
    · norm_num
    · rw [show ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I from Complex.ext (by simp) (by simp)]
      norm_num [pow_succ, Complex.I_sq]
    · rw [show ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I from Complex.ext (by simp) (by simp)]
      norm_num [pow_succ, Complex.I_sq]
  have hμ4 : ‖μ ^ 4 - alpha239 ^ 4‖ ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
    rw [show μ ^ 4 = lam ^ 4 by dsimp [μ]; rw [mul_pow, hv4, one_mul]]; exact h4
  have hfac4 : ‖μ ^ 4 - alpha239 ^ 4‖ = ‖μ - alpha239‖ *
      (‖μ + alpha239‖ * ‖μ - Complex.I * alpha239‖ * ‖μ + Complex.I * alpha239‖) := by
    rw [show μ ^ 4 - alpha239 ^ 4 = (μ - alpha239) *
        ((μ + alpha239) * (μ - Complex.I * alpha239) * (μ + Complex.I * alpha239)) by
      ring_nf; simp [Complex.I_sq]; ring, norm_mul, norm_mul, norm_mul]
  have hle_rot (c : GaussianInt) (hc : c ∈ U) : ‖μ - alpha239‖ ≤ ‖(c : ℂ) * μ - alpha239‖ := by
    simpa [μ, map_mul, mul_assoc] using hv_min (c * v) (hv_mul_U c hc)
  have hle1 : ‖μ - alpha239‖ ≤ ‖μ + alpha239‖ := by
    have := hle_rot (-1) (by simp [U])
    rwa [map_neg, map_one, show (-1 : ℂ) * μ - alpha239 = -(μ + alpha239) by ring, norm_neg] at this
  have hle2 : ‖μ - alpha239‖ ≤ ‖μ - Complex.I * alpha239‖ := by
    have := hle_rot ⟨0, -1⟩ (by simp [U])
    rwa [show ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I from Complex.ext (by simp) (by simp),
      show (-Complex.I) * μ - alpha239 = (-Complex.I) * (μ - Complex.I * alpha239) by
        ring_nf; simp [Complex.I_sq]; ring, norm_mul, norm_neg, Complex.norm_I, one_mul] at this
  have hle3 : ‖μ - alpha239‖ ≤ ‖μ + Complex.I * alpha239‖ := by
    have := hle_rot ⟨0, 1⟩ (by simp [U])
    rwa [show ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I from Complex.ext (by simp) (by simp),
      show Complex.I * μ - alpha239 = Complex.I * (μ + Complex.I * alpha239) by
        ring_nf; simp [Complex.I_sq]; ring, norm_mul, Complex.norm_I, one_mul] at this
  set ε : ℝ := ‖μ - alpha239‖
  have heps4 : ε ^ 4 ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
    rw [hfac4] at hμ4; have hnn : 0 ≤ ε := norm_nonneg _
    have h3 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hle1 hnn) hle2 hnn (by positivity))
      hle3 hnn (by positivity)
    linarith [show ε ^ 4 = ε * ε * ε * ε by ring]
  have heps_small : ε ≤ 1 / 100 := by
    have h1 : 240 / ‖(w : ℂ)‖ ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
      rw [div_le_iff₀ (by positivity)]; have := pow_le_pow_left₀ (by norm_num) hw 4; nlinarith
    by_contra hgt; push Not at hgt
    linarith [heps4.trans h1, pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)]
  have hf1 : (199 / 100 : ℝ) ≤ ‖μ + alpha239‖ := by
    have htri := norm_sub_norm_le (2 * alpha239) (alpha239 - μ)
    rw [show 2 * alpha239 - (alpha239 - μ) = μ + alpha239 by ring, norm_mul, Complex.norm_ofNat,
      norm_alpha239, mul_one, norm_sub_rev] at htri; linarith
  have hf2 : (14 / 10 : ℝ) ≤ ‖μ - Complex.I * alpha239‖ := by
    have hsq : ‖Complex.I - (1 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have htri := norm_sub_norm_le ((Complex.I - 1) * alpha239) (μ - alpha239)
    rw [show (Complex.I - 1) * alpha239 - (μ - alpha239) = -(μ - Complex.I * alpha239) by ring,
      norm_neg, norm_mul, norm_alpha239, mul_one] at htri
    nlinarith [norm_nonneg (Complex.I - (1 : ℂ))]
  have hf3 : (14 / 10 : ℝ) ≤ ‖μ + Complex.I * alpha239‖ := by
    have hsq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have htri := norm_sub_norm_le ((1 + Complex.I) * alpha239) (alpha239 - μ)
    rw [show (1 + Complex.I) * alpha239 - (alpha239 - μ) = μ + Complex.I * alpha239 by ring,
      norm_mul, norm_alpha239, mul_one, norm_sub_rev] at htri
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I)]
  have hprod3 : (3 : ℝ) ≤
      ‖μ + alpha239‖ * ‖μ - Complex.I * alpha239‖ * ‖μ + Complex.I * alpha239‖ := by
    linarith [mul_le_mul (mul_le_mul hf1 hf2 (by norm_num) (by positivity)) hf3 (by norm_num)
      (by positivity)]
  have heps_bound : ε ≤ 80 / ‖(w : ℂ)‖ ^ 4 := by
    rw [hfac4] at hμ4; have h3e : 3 * ε ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
      nlinarith [norm_nonneg (μ - alpha239)]
    rw [div_eq_mul_inv] at h3e ⊢; linarith
  refine ⟨v * w, star w, by rw [gaussianInt_toComplex_star, Complex.norm_conj], ?_⟩
  have hq0_ne : ((star w : GaussianInt) : ℂ) ≠ 0 := by
    rw [gaussianInt_toComplex_star, ne_eq, map_eq_zero]
    intro h0; rw [h0, norm_zero] at hw; linarith
  have hdiff : ((v * w : GaussianInt) : ℂ) - alpha239 * ((star w : GaussianInt) : ℂ) =
      (μ - alpha239) * ((star w : GaussianInt) : ℂ) := by
    rw [map_mul]; dsimp [μ, lam]; field_simp [hq0_ne]
  rw [hdiff, norm_mul, gaussianInt_toComplex_star, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right heps_bound (norm_nonneg _)).trans_eq
    (by field_simp [show ‖(w : ℂ)‖ ≠ 0 by linarith])

private lemma large_w_key_ineq : ∀ n : ℕ, 3 ≤ n →
    (161 : ℝ) * 3880 ^ (n + 2) * (2 * (n : ℝ) + 1) ^ 3 < 236 ^ 3 * 58 ^ (3 * n) := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ (9 / 7 : ℝ) ^ 3 * (2 * (k : ℝ) + 1) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        (by have hkR : (3 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); push_cast; linarith) 3
    have h2 : (161 : ℝ) * 3880 ^ (k + 1 + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
        (3880 * (9 / 7 : ℝ) ^ 3) * ((161 : ℝ) * 3880 ^ (k + 2) * (2 * (k : ℝ) + 1) ^ 3) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
      nlinarith [show (0 : ℝ) ≤ 161 * 3880 ^ (k + 2) * 3880 by positivity]
    have h3 : (3880 * (9 / 7 : ℝ) ^ 3) * (236 ^ 3 * 58 ^ (3 * k)) <
        236 ^ 3 * 58 ^ (3 * (k + 1)) := by
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]
      nlinarith [show (0 : ℝ) < 236 ^ 3 * 58 ^ (3 * k) by positivity]
    linarith [mul_lt_mul_of_pos_left ih (by positivity : (0 : ℝ) < 3880 * (9 / 7 : ℝ) ^ 3)]

private lemma no_large_ljunggren {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 4) :
    13 * y < 332000 ^ 2 := by
  by_contra hge; push Not at hge
  obtain ⟨w, hw_norm, hw4⟩ := gaussianInt_factor_of_ljunggren h
  have hw_ge : (332000 : ℝ) ≤ ‖(w : ℂ)‖ := by
    have : (332000 : ℝ) ^ 2 ≤ ‖(w : ℂ)‖ ^ 2 := by
      rw [gaussianInt_norm_toComplex, hw_norm]; exact_mod_cast hge
    nlinarith [norm_nonneg (w : ℂ)]
  obtain ⟨p₀, q₀, hq₀_norm, happrox⟩ := exists_approx_of_w_large hw_ge hw4
  have hex : ∃ k : ℕ, ‖(w : ℂ)‖ ^ 3 < (161 : ℝ) * 3880 ^ (k + 2) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (‖(w : ℂ)‖ ^ 3); refine ⟨k, hk.trans_le ?_⟩
    have h2k : (k : ℝ) ≤ (3880 : ℝ) ^ k :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (k : ℝ) ≤ 2 ^ k).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3880) (show k ≤ k + 2 by omega)
    nlinarith
  classical
  set n : ℕ := Nat.find hex
  have hn_lt : ‖(w : ℂ)‖ ^ 3 < (161 : ℝ) * 3880 ^ (n + 2) := Nat.find_spec hex
  have hn_ge3 : 3 ≤ n := by
    by_contra hlt
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3880) (show n + 2 ≤ 4 by omega))
      (by norm_num : (0 : ℝ) ≤ 161)
    have hw3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 332000) hw_ge 3
    linarith [show (161 : ℝ) * 3880 ^ 4 < 332000 ^ 3 by norm_num]
  have hn_low : (161 : ℝ) * 3880 ^ (n + 1) ≤ ‖(w : ℂ)‖ ^ 3 := by
    have hprev := Nat.find_min hex (show n - 1 < n by omega)
    rw [show n - 1 + 2 = n + 1 by omega] at hprev; exact le_of_not_gt hprev
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq₀_norm; linarith
  have hq₀_g_ne : q₀ ≠ 0 := fun h0 ↦ hq₀_ne (by rw [h0, map_zero])
  obtain ⟨m, hm_mem, hlin_ne⟩ :=
    NumberTheory.QuarticPade.exists_linear_ne_zero n (U := p₀) g239_ne_zero (Or.inr hq₀_g_ne)
  have hm_cases : m = n ∨ m = n + 1 := by simpa using hm_mem
  let A : GaussianInt := NumberTheory.QuarticPade.padeNumInt m g239
  let B : GaussianInt := NumberTheory.QuarticPade.padeDenInt m g239
  have hΔ_ne : A * q₀ - B * p₀ ≠ 0 :=
    fun h0 ↦ hlin_ne (by dsimp [A, B] at h0; linear_combination -h0)
  set Δ : GaussianInt := A * q₀ - B * p₀
  have hΔ_ge1 : (1 : ℝ) ≤ ‖(Δ : ℂ)‖ := by
    have : (1 : ℝ) ≤ ‖(Δ : ℂ)‖ ^ 2 := by
      rw [gaussianInt_norm_toComplex]; exact_mod_cast GaussianInt.norm_pos.mpr hΔ_ne
    nlinarith [norm_nonneg (Δ : ℂ)]
  have hΔ_split : (Δ : ℂ) =
      ((A : ℂ) - alpha239 * (B : ℂ)) * (q₀ : ℂ) + (B : ℂ) * (alpha239 * (q₀ : ℂ) - (p₀ : ℂ)) := by
    dsimp [Δ]; simp only [map_sub, map_mul]; ring
  have hterm1 : ‖((A : ℂ) - alpha239 * (B : ℂ)) * (q₀ : ℂ)‖ < 1 / 2 := by
    rw [norm_mul, hq₀_norm]
    have hmono : ((2 * (m : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ m ≤
        ((2 * (n : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ n := by
      rcases hm_cases with rfl | rfl
      · exact le_rfl
      · rw [pow_succ]; push_cast
        nlinarith [show (0 : ℝ) ≤ (1 / 58 : ℝ) ^ n by positivity, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine (mul_le_mul_of_nonneg_right ((norm_A_sub_alpha_mul_B_le m).trans hmono)
      (norm_nonneg _)).trans_lt ?_
    have hkey := large_w_key_ineq n hn_ge3
    have hcube :
        (((2 * (n : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ n * ‖(w : ℂ)‖) ^ 3 < (1 / 2 : ℝ) ^ 3 := by
      have h1 : (((2 * (n : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ n * ‖(w : ℂ)‖) ^ 3 =
          ((2 * (n : ℝ) + 1) ^ 3 * ‖(w : ℂ)‖ ^ 3) / (472 ^ 3 * 58 ^ (3 * n)) := by
        rw [mul_pow, mul_pow, div_pow, ← pow_mul, mul_comm n 3]
        have h58 : (58 : ℝ) ^ (3 * n) ≠ 0 := by positivity
        field_simp [h58]; rw [← mul_pow]; norm_num
      rw [h1, div_lt_iff₀ (by positivity)]
      have hmul_w := mul_lt_mul_of_pos_left hn_lt (by positivity : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 3)
      rw [show (1 / 2 : ℝ) ^ 3 * (472 ^ 3 * (58 : ℝ) ^ (3 * n)) = 236 ^ 3 * 58 ^ (3 * n) by ring]
      linarith
    by_contra hge12; push Not at hge12
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hge12 3]
  have hterm2 : ‖(B : ℂ) * (alpha239 * (q₀ : ℂ) - (p₀ : ℂ))‖ < 1 / 2 := by
    rw [norm_mul, norm_sub_rev]
    have hB_le : ‖(B : ℂ)‖ ≤ (3880 : ℝ) ^ (n + 1) := (norm_B_le m).trans
      (pow_le_pow_right₀ (by norm_num) (by rcases hm_cases with rfl | rfl <;> omega))
    refine (mul_le_mul hB_le happrox (norm_nonneg _) (by positivity)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith [show (0 : ℝ) < (3880 : ℝ) ^ (n + 1) by positivity]
  have hΔ_lt1 : ‖(Δ : ℂ)‖ < 1 := by rw [hΔ_split]; exact (norm_add_le _ _).trans_lt (by linarith)
  linarith

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => let p := pellPair k; (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)
private lemma pellPair_snd_pos : ∀ k : ℕ, 1 ≤ (pellPair k).2
  | 0 => le_rfl
  | k + 1 => by have := pellPair_snd_pos k; dsimp [pellPair]; omega
private lemma pellPair_snd_mono : Monotone fun k : ℕ ↦ (pellPair k).2 :=
  monotone_nat_of_le_succ fun k ↦ by have := pellPair_snd_pos k; dsimp [pellPair]; omega
private lemma pellPair_of_sq_add_one_eq_two_mul_sq :
    ∀ z x : ℕ, x ^ 2 + 1 = 2 * z ^ 2 → ∃ k : ℕ, (x, z) = pellPair k := by
  intro z; induction z using Nat.strongRecOn with
  | ind z ih =>
    intro x h
    have hz1 : 1 ≤ z := by
      by_contra hz0; have hz : z = 0 := (by omega); subst hz; norm_num at h
    rcases eq_or_lt_of_le hz1 with rfl | hz_gt
    · exact ⟨0, by simp [pellPair, show x = 1 by nlinarith]⟩
    · have hz_ge3 : 3 ≤ z := by
        by_contra hlt; have hz : z = 2 := (by omega); subst hz
        have : x ≤ 2 ∧ 3 ≤ x := ⟨by nlinarith, by nlinarith⟩; omega
      have : z < x ∧ 4 * z < 3 * x ∧ 2 * x < 3 * z := ⟨by nlinarith, by nlinarith, by nlinarith⟩
      let x' : ℕ := 3 * x - 4 * z; let z' : ℕ := 3 * z - 2 * x
      have hrec : x' ^ 2 + 1 = 2 * z' ^ 2 := by
        have hZ : (x : ℤ) ^ 2 + 1 = 2 * (z : ℤ) ^ 2 := by exact_mod_cast h
        have hgoalZ : (x' : ℤ) ^ 2 + 1 = 2 * (z' : ℤ) ^ 2 := by
          rw [show (x' : ℤ) = 3 * (x : ℤ) - 4 * (z : ℤ) by dsimp [x']; omega,
            show (z' : ℤ) = 3 * (z : ℤ) - 2 * (x : ℤ) by dsimp [z']; omega]
          linear_combination hZ
        exact_mod_cast hgoalZ
      obtain ⟨k, hk⟩ := ih z' (by omega) x' hrec
      refine ⟨k + 1, ?_⟩; dsimp [pellPair]; rw [← hk]; ext <;> dsimp <;> omega
private def pellSqrtFloor : ℕ → ℕ
  | 1 => 2 | 2 => 5 | 4 => 31 | 5 => 75 | 6 => 182 | 7 => 441 | 8 => 1066 | 9 => 2573
  | 10 => 6214 | 11 => 15001 | 12 => 36217 | 13 => 87437 | 14 => 211093 | 15 => 509624
  | 16 => 1230343 | 17 => 2970311 | 18 => 7170966 | 19 => 17312244 | 20 => 41795454
  | 21 => 100903153 | 22 => 243601760 | 23 => 588106675 | 24 => 1419815110 | 25 => 3427736897
  | 26 => 8275288905 | _ => 0
private lemma pellPair_27_gt : 8478923077 ^ 2 < (pellPair 27).2 := by decide
private lemma pellPair_small_cert :
    ∀ k < 27, k = 0 ∨ k = 3 ∨
      (pellSqrtFloor k ^ 2 < (pellPair k).2 ∧ (pellPair k).2 < (pellSqrtFloor k + 1) ^ 2) := by
  decide

/-- **Ljunggren's quartic Pell theorem (1942)**: the only solutions in natural numbers to
`x ^ 2 + 1 = 2 * y ^ 4` are `(x, y) = (1, 1)` and `(x, y) = (239, 13)`. -/
theorem ljunggren_sq_add_one_eq_two_mul_pow_four {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 4) :
    (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13) := by
  have hy_small : 13 * y < 332000 ^ 2 := no_large_ljunggren h
  have hy_lt : y < 8478923077 := by omega
  obtain ⟨k, hk⟩ := pellPair_of_sq_add_one_eq_two_mul_sq (y ^ 2) x
    (by linarith [show y ^ 4 = (y ^ 2) ^ 2 by ring])
  have hk_snd : (pellPair k).2 = y ^ 2 := (congrArg Prod.snd hk).symm
  have hk_fst : (pellPair k).1 = x := (congrArg Prod.fst hk).symm
  have hk_lt : k < 27 := by
    by_contra hge; push Not at hge
    have h1 : (pellPair 27).2 ≤ (pellPair k).2 := pellPair_snd_mono hge
    have h2 := Nat.pow_lt_pow_left hy_lt (show 2 ≠ 0 by norm_num)
    have h3 := pellPair_27_gt; omega
  rcases pellPair_small_cert k hk_lt with rfl | rfl | ⟨hs1, hs2⟩
  · left; exact ⟨by rw [← hk_fst]; rfl, by nlinarith [show y ^ 2 = 1 by rw [← hk_snd]; rfl]⟩
  · right; exact ⟨by rw [← hk_fst]; rfl, by nlinarith [show y ^ 2 = 169 by rw [← hk_snd]; rfl]⟩
  · exfalso; rw [hk_snd] at hs1 hs2
    have : pellSqrtFloor k < y ∧ y < pellSqrtFloor k + 1 := ⟨by nlinarith, by nlinarith⟩; omega

/-- Biconditional classification of all natural number solutions to Ljunggren's quartic Pell
equation `x ^ 2 + 1 = 2 * y ^ 4`. -/
theorem ljunggren_sq_add_one_eq_two_mul_pow_four_iff {x y : ℕ} :
    x ^ 2 + 1 = 2 * y ^ 4 ↔ (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13) := by
  refine ⟨ljunggren_sq_add_one_eq_two_mul_pow_four, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### Part 3: Cubic-Quadratic Corollary `(x + 1)(x ^ 2 + 1) = y ^ 2` -/
private lemma exists_pow_of_coprime_mul {a b c k : ℕ} (hab : a.Coprime b) (h : a * b = c ^ k) :
    (∃ u : ℕ, a = u ^ k) ∧ (∃ v : ℕ, b = v ^ k) :=
  ⟨exists_eq_pow_of_mul_eq_pow (by change IsUnit (Nat.gcd a b); rw [hab]; exact isUnit_one) h,
   exists_eq_pow_of_mul_eq_pow
     (by change IsUnit (Nat.gcd b a); rw [hab.symm]; exact isUnit_one) (by rwa [mul_comm])⟩
private lemma odd_u_impossible {u v : ℕ} (hu : 2 ≤ u) (hu_odd : Odd u) (hv_odd : Odd v)
    (h : v ^ 2 = u ^ 4 + (u ^ 2 - 1) ^ 2) : False := by
  have hu2 : 1 ≤ u ^ 2 := (by nlinarith); have hv_gt : u ^ 2 - 1 < v := (by nlinarith)
  have hprod : (v + (u ^ 2 - 1)) * (v - (u ^ 2 - 1)) = u ^ 4 := by
    zify [hu2, hv_gt.le] at h ⊢; nlinarith
  have hsum_odd : Odd (v + (u ^ 2 - 1)) := by
    rcases hu_odd with ⟨a, rfl⟩; rcases hv_odd with ⟨b, rfl⟩
    exact ⟨b + 2 * a ^ 2 + 2 * a, by zify [show 1 ≤ (2 * a + 1) ^ 2 by nlinarith]; ring⟩
  have hcop : (v + (u ^ 2 - 1)).Coprime (v - (u ^ 2 - 1)) := by
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ hp.not_dvd_one ?_
    have hp_odd : p ≠ 2 := fun h2 ↦
      Nat.not_even_iff_odd.mpr hsum_odd (_root_.even_iff_two_dvd.mpr (h2 ▸ hp1))
    have hp_sub : p ∣ u ^ 2 - 1 := (hp.coprime_iff_not_dvd.mpr fun h2 ↦
        hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).dvd_of_dvd_mul_left
      ((show 2 * (u ^ 2 - 1) = (v + (u ^ 2 - 1)) - (v - (u ^ 2 - 1)) by omega) ▸
        Nat.dvd_sub hp1 hp2)
    have hp_u : p ∣ u ^ 2 := hp.dvd_of_dvd_pow (show p ∣ (u ^ 2) ^ 2 by
      rw [show (u ^ 2) ^ 2 = u ^ 4 by ring, ← hprod]; exact dvd_mul_of_dvd_left hp1 _)
    exact (show (1 : ℕ) = u ^ 2 - (u ^ 2 - 1) by omega) ▸ Nat.dvd_sub hp_u hp_sub
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := exists_pow_of_coprime_mul hcop hprod; have hAB : A * B = u :=
    Nat.pow_left_injective (by omega : 4 ≠ 0) (by dsimp only; rw [mul_pow, ← hA, ← hB, hprod])
  have hBA : B < A := by
    have : 4 ≤ u ^ 2 := (by nlinarith); have : B ^ 4 < A ^ 4 := by rw [← hA, ← hB]; omega
    by_contra hle; exact absurd (Nat.pow_le_pow_left (by omega : A ≤ B) 4) (by omega)
  have hodd_fac {t : ℕ} (ht : t ∣ u) : Odd t := by_contra fun he ↦
    Nat.not_even_iff_odd.mpr hu_odd (_root_.even_iff_two_dvd.mpr
      ((_root_.even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)).trans ht))
  have hB_odd : Odd B := hodd_fac ⟨A, by rw [mul_comm, hAB]⟩
  have hA_odd : Odd A := hodd_fac ⟨B, hAB.symm⟩; have hB1 : 1 ≤ B := hB_odd.pos
  have hsub_eq : (A ^ 2 - B ^ 2) ^ 2 = 2 * (B ^ 4 - 1) := by
    have hdiff : A ^ 4 - B ^ 4 = 2 * (u ^ 2 - 1) := by rw [← hA, ← hB]; omega
    zify [hu2, Nat.pow_le_pow_left hBA.le 2, Nat.one_le_pow 4 B hB1,
      Nat.pow_le_pow_left hBA.le 4] at hdiff ⊢
    rw [← hAB] at hdiff; push_cast at hdiff; linear_combination hdiff
  obtain ⟨M, hM⟩ : 2 ∣ A ^ 2 - B ^ 2 := by
    rcases hA_odd with ⟨a, rfl⟩; rcases hB_odd with ⟨b, rfl⟩
    rw [show (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 by ring,
      show (2 * b + 1) ^ 2 = 4 * b ^ 2 + 4 * b + 1 by ring]
    exact ⟨2 * a ^ 2 + 2 * a - (2 * b ^ 2 + 2 * b), by omega⟩
  obtain ⟨K, hK, hK_odd⟩ : ∃ K, B ^ 2 + 1 = 2 * K ∧ Odd K := by
    rcases hB_odd with ⟨b, rfl⟩; exact ⟨2 * b ^ 2 + 2 * b + 1, by ring, ⟨b ^ 2 + b, by ring⟩⟩
  have hMK : (B ^ 2 - 1) * K = M ^ 2 := by
    zify [Nat.one_le_pow 2 B hB1, Nat.one_le_pow 4 B hB1] at hsub_eq hM hK ⊢
    have hsqM : (2 * (M : ℤ)) ^ 2 = 2 * ((B : ℤ) ^ 4 - 1) := by rw [← hM, hsub_eq]
    rw [show (B : ℤ) ^ 4 - 1 = ((B : ℤ) ^ 2 - 1) * ((B : ℤ) ^ 2 + 1) by ring, hK] at hsqM; linarith
  have hcop_BK : (B ^ 2 - 1).Coprime K := by
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_; have hp_2 : p ∣ 2 :=
      (show (2 : ℕ) = 2 * K - (B ^ 2 - 1) by omega) ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hp2 2) hp1
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_2
    exact Nat.not_even_iff_odd.mpr hK_odd (_root_.even_iff_two_dvd.mpr (h2 ▸ hp2))
  obtain ⟨⟨s, hs⟩, _⟩ := exists_pow_of_coprime_mul hcop_BK hMK; have hB_eq1 : B = 1 := by
    have hsB : s ^ 2 + 1 = B ^ 2 := (by omega)
    have : s < B := (by nlinarith only [hsB]); have : s = 0 := (by nlinarith only [hsB, this])
    nlinarith only [hsB, this]
  subst hB_eq1; simp only [one_pow, Nat.sub_self, mul_zero] at hsub_eq
  have : A ^ 2 ≤ 1 := by_contra fun hgt ↦ by have : 1 ≤ A ^ 2 - 1 := (by omega); nlinarith
  nlinarith only [this, hBA]
private lemma even_u_solution {u v : ℕ} (hu : 2 ≤ u) (hu_even : Even u) (hv_odd : Odd v)
    (h : v ^ 2 = u ^ 4 + (u ^ 2 - 1) ^ 2) : u = 2 := by
  rcases hu_even with ⟨k, rfl⟩; rcases hv_odd with ⟨b, rfl⟩; have hk : 1 ≤ k := (by omega)
  have hu2 : 1 ≤ (k + k) ^ 2 := (by nlinarith); have h4k2 : 1 ≤ 4 * k ^ 2 := (by nlinarith)
  have hk4 : 0 < (k + k) ^ 4 := by positivity
  have hv_gt : (k + k) ^ 2 - 1 < 2 * b + 1 := (by nlinarith only [h, hk4])
  have hkk : (k + k) ^ 2 = 4 * k ^ 2 := (by ring)
  let p := b + 2 * k ^ 2; let q := b + 1 - 2 * k ^ 2
  have hp : 2 * p = 2 * b + 1 + ((k + k) ^ 2 - 1) := by rw [hkk]; omega
  have hq : 2 * q = 2 * b + 1 - ((k + k) ^ 2 - 1) := by rw [hkk]; omega
  have hpq_diff : p - q = 4 * k ^ 2 - 1 := (by omega)
  have hpq_prod : p * q = 4 * k ^ 4 := by
    have h4 : (2 * p) * (2 * q) = (k + k) ^ 4 := by
      rw [hp, hq]; zify [hu2, hv_gt.le] at h ⊢; nlinarith only [h]
    have := (by ring : (k + k) ^ 4 = 16 * k ^ 4); nlinarith only [h4, this]
  have hcop_pq : p.Coprime q := by
    refine Nat.coprime_of_dvd fun d hd hd1 hd2 ↦ hd.not_dvd_one ?_
    have hd_sub : d ∣ 4 * k ^ 2 - 1 := hpq_diff ▸ Nat.dvd_sub hd1 hd2
    have hd_k : d ∣ 4 * k ^ 2 := (show 4 * k ^ 2 = 2 * (2 * k ^ 2) by ring) ▸ dvd_mul_of_dvd_right
      (hd.dvd_of_dvd_pow ((show (2 * k ^ 2) ^ 2 = 4 * k ^ 4 by ring) ▸ hpq_prod ▸
        dvd_mul_of_dvd_left hd1 q)) 2
    exact (show (1 : ℕ) = 4 * k ^ 2 - (4 * k ^ 2 - 1) by omega) ▸ Nat.dvd_sub hd_k hd_sub
  rcases Nat.even_or_odd p with ⟨a, ha_eq⟩ | hp_odd
  · obtain ⟨p', hp'⟩ : 4 ∣ a + a :=
      ((Nat.coprime_two_left.mpr (⟨b - a, by omega⟩ : Odd q)).pow_left 2).dvd_of_dvd_mul_right
        ⟨k ^ 4, by rw [← ha_eq]; exact hpq_prod⟩
    have hpq' : p' * q = k ^ 4 := Nat.mul_left_cancel (by omega : 0 < 4)
      (by rw [← mul_assoc, ← hp', ← ha_eq]; exact hpq_prod)
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := exists_pow_of_coprime_mul
      (by rwa [ha_eq, hp'] at hcop_pq : (4 * p').Coprime q).coprime_mul_left hpq'
    have hAB : A * B = k :=
      Nat.pow_left_injective (by omega : 4 ≠ 0) (by dsimp only; rw [mul_pow, ← hA, ← hB, hpq'])
    have hZ : (2 * (A : ℤ) ^ 2 - (B : ℤ) ^ 2) ^ 2 + 1 = 2 * (B : ℤ) ^ 4 := by
      have hdiffZ : (4 * p' : ℤ) - (q : ℤ) = 4 * (k : ℤ) ^ 2 - 1 := by
        rw [ha_eq, hp'] at hpq_diff
        zify [h4k2, show q ≤ 4 * p' by omega] at hpq_diff; exact hpq_diff
      rw [hA, hB, ← hAB] at hdiffZ; push_cast at hdiffZ; linear_combination hdiffZ
    set Y₀ : ℕ := (2 * (A : ℤ) ^ 2 - (B : ℤ) ^ 2).natAbs; have hY₀ : Y₀ ^ 2 + 1 = 2 * B ^ 4 := by
      exact_mod_cast (by simpa [Y₀, Int.natAbs_sq] using hZ : (Y₀ : ℤ) ^ 2 + 1 = 2 * (B : ℤ) ^ 4)
    rcases ljunggren_sq_add_one_eq_two_mul_pow_four hY₀ with ⟨hY1, hB1⟩ | ⟨hY239, hB13⟩
    · subst hB1; have hA1 : 1 ≤ A := by by_contra h0; have : A = 0 := (by omega); subst this; omega
      have hnat : (2 * (A : ℤ) ^ 2 - 1).natAbs = 1 := by simpa [Y₀] using hY1
      have hA1Z : (1 : ℤ) ≤ A := (by exact_mod_cast hA1)
      have : (A : ℤ) = 1 := by
        rcases Int.natAbs_eq (2 * (A : ℤ) ^ 2 - 1) with h1 | h1 <;>
          (rw [hnat] at h1; push_cast at h1; nlinarith only [h1, hA1Z])
      omega
    · subst hB13; have hnat : (2 * (A : ℤ) ^ 2 - 169).natAbs = 239 := by simpa [Y₀] using hY239
      rcases Int.natAbs_eq (2 * (A : ℤ) ^ 2 - 169) with h1 | h1 <;>
        (rw [hnat] at h1; push_cast at h1)
      · have hA2 : A ^ 2 = 204 := by exact_mod_cast (show (A : ℤ) ^ 2 = 204 by linarith)
        rcases (by omega : A ≤ 14 ∨ 15 ≤ A) with h' | h' <;> nlinarith only [hA2, h']
      · nlinarith only [h1]
  · obtain ⟨q', hq'⟩ : 4 ∣ q :=
      ((Nat.coprime_two_left.mpr hp_odd).pow_left 2).dvd_of_dvd_mul_left ⟨k ^ 4, hpq_prod⟩
    rw [hq'] at hcop_pq hpq_prod
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := exists_pow_of_coprime_mul hcop_pq.coprime_mul_left_right
      (by linarith [show p * (4 * q') = 4 * (p * q') by ring, hpq_prod] : p * q' = k ^ 4)
    have hB_odd : Odd B := by_contra fun hev ↦ by
      rw [Nat.not_odd_iff_even] at hev; rcases hev with ⟨m, rfl⟩
      rcases hp_odd with ⟨t, ht⟩; rw [hB] at ht; have := (by ring : (m + m) ^ 4 = 16 * m ^ 4); omega
    rcases hB_odd with ⟨m, rfl⟩
    have := (by ring : (2 * m + 1) ^ 4 = 4 * (4 * m ^ 4 + 8 * m ^ 3 + 6 * m ^ 2 + 2 * m) + 1); omega

/-- For `x ≥ 2`, `(x + 1) * (x ^ 2 + 1) = y ^ 2` holds in `ℕ` if and only if `x = 7` and
`y = 20`. -/
theorem add_one_mul_sq_add_one_eq_sq_iff {x y : ℕ} (hx : 2 ≤ x) :
    (x + 1) * (x ^ 2 + 1) = y ^ 2 ↔ x = 7 ∧ y = 20 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩; rcases Nat.even_or_odd x with hx_ev | hx_odd
  · exfalso; have hcop : (x + 1).Coprime (x ^ 2 + 1) := by
      refine Nat.coprime_of_dvd fun d hd hd1 hd2 ↦ ?_
      have hd_2 : d ∣ 2 := (Nat.sub_eq_of_eq_add (by
        zify [show 1 ≤ x by omega]; ring : x ^ 2 + 1 = 2 + (x + 1) * (x - 1))) ▸
          Nat.dvd_sub hd2 (dvd_mul_of_dvd_left hd1 _)
      have hx1_odd : Odd (x + 1) := by rcases hx_ev with ⟨m, rfl⟩; exact ⟨m, by ring⟩
      have h2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp hd_2
      exact Nat.not_even_iff_odd.mpr hx1_odd (_root_.even_iff_two_dvd.mpr (h2 ▸ hd1))
    obtain ⟨_, ⟨v, hv⟩⟩ := exists_pow_of_coprime_mul hcop h
    rcases (by omega : v ≤ x ∨ x + 1 ≤ v) with hle | hle <;>
      have := Nat.pow_le_pow_left hle 2 <;> nlinarith
  · rcases hx_odd with ⟨m, rfl⟩; have hm : 1 ≤ m := (by omega)
    obtain ⟨w, rfl⟩ : 2 ∣ y := Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      ⟨2 * (m + 1) * (2 * m ^ 2 + 2 * m + 1), by rw [← h]; ring⟩
    have hmw : (m + 1) * (2 * m ^ 2 + 2 * m + 1) = w ^ 2 := (by nlinarith)
    have hcop : (m + 1).Coprime (2 * m ^ 2 + 2 * m + 1) := by
      refine Nat.coprime_of_dvd fun d hd hd1 hd2 ↦ hd.not_dvd_one ?_
      rw [show (1 : ℕ) = (2 * m ^ 2 + 2 * m + 1) - 2 * m * (m + 1) by
        have := (by ring : 2 * m * (m + 1) = 2 * m ^ 2 + 2 * m); omega]
      exact Nat.dvd_sub hd2 (dvd_mul_of_dvd_right hd1 (2 * m))
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_pow_of_coprime_mul hcop hmw
    have hu2 : 2 ≤ u := (by nlinarith); have hv_odd : Odd v := by_contra fun hev ↦ by
      rw [Nat.not_odd_iff_even] at hev; rcases hev with ⟨a, rfl⟩
      exact Nat.not_even_iff_odd.mpr (⟨m ^ 2 + m, by linarith⟩ : Odd ((a + a) ^ 2))
        ⟨2 * a ^ 2, by ring⟩
    have hv_eq : v ^ 2 = u ^ 4 + (u ^ 2 - 1) ^ 2 := by
      rw [show m = u ^ 2 - 1 by omega] at hv; zify [show 1 ≤ u ^ 2 by nlinarith] at hv ⊢; nlinarith
    rcases Nat.even_or_odd u with hu_ev | hu_odd
    · have hu_eq2 : u = 2 := even_u_solution hu2 hu_ev hv_odd hv_eq
      have hm_eq3 : m = 3 := (by nlinarith); subst hm_eq3
      exact ⟨rfl, by have hw : w = 10 := (by nlinarith); omega⟩
    · exact False.elim (odd_u_impossible hu2 hu_odd hv_odd hv_eq)

example : (1 + 1) * (1 ^ 2 + 1) = 2 ^ 2 := by norm_num


end Nat
