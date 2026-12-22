module

public import PaperLib.NumberTheory.LFunctions.DirichletBounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic

/-!
# Smoothed Approximate Functional Equation for Primitive Dirichlet $L$-Functions

This module develops an unconditional smoothed approximate functional equation under standard Lean
axioms for `‖χ.LFunction (1 / 2)‖ ^ 2` for primitive nonprincipal Dirichlet characters
`χ : DirichletCharacter ℂ q`. The companion modules
`PaperLib.NumberTheory.LFunctions.DirichletTwistedMoment` and
`PaperLib.NumberTheory.LFunctions.DirichletTwistedAsymp` evaluate the Mellin double-pole sum and
prove the asymptotic twisted second moment over nonprincipal characters modulo a prime `q` twisted
by short Dirichlet polynomials of length `L ≤ q ^ (1 / 10)`.

## Main declarations

* `DirichletCharacter.dirichletArchGamma`,
  `DirichletCharacter.Even.gammaFactor_eq_dirichletArchGamma`,
  `DirichletCharacter.Odd.gammaFactor_eq_dirichletArchGamma`: parity-indexed archimedean Gamma
  factor.
* `DirichletCharacter.secondMomentKernel`, `DirichletCharacter.exists_norm_secondMomentKernel_le`:
  Gaussian-damped Mellin kernel for the second moment and its vertical Gaussian decay.
* `DirichletCharacter.secondMomentWeight`, `DirichletCharacter.exists_norm_secondMomentWeight_le`:
  smoothed Mellin weight and rapid power decay `O_B(y ^ (-B))`.
* `DirichletCharacter.norm_LFunction_half_sq_eq_tsum_secondMomentWeight`: exact smoothed
  approximate functional equation for `‖χ.LFunction (1 / 2)‖ ^ 2`.

## References

* Peng Gao, *Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*,
  arXiv:2412.02080 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped ComplexConjugate Topology

namespace DirichletCharacter

/-! ### Section 1: Archimedean factor and Gaussian-damped Mellin kernel -/

/-- Parity-indexed archimedean Gamma factor: `Gammaℝ s` when `even = true`, and
`Gammaℝ (s + 1)` when `even = false`. -/
noncomputable def dirichletArchGamma (even : Bool) (s : ℂ) : ℂ :=
  if even then Complex.Gammaℝ s else Complex.Gammaℝ (s + 1)

/-- Definitional expansion of `dirichletArchGamma`. -/
theorem dirichletArchGamma_def (even : Bool) (s : ℂ) :
    dirichletArchGamma even s = if even then Complex.Gammaℝ s else Complex.Gammaℝ (s + 1) :=
  rfl

/-- Identification of `χ.gammaFactor s` with `dirichletArchGamma true s` for even `χ`. -/
theorem Even.gammaFactor_eq_dirichletArchGamma {q : ℕ} {χ : DirichletCharacter ℂ q}
    (he : χ.Even) (s : ℂ) : χ.gammaFactor s = dirichletArchGamma true s := by
  simp [dirichletArchGamma, he.gammaFactor_def]

/-- Identification of `χ.gammaFactor s` with `dirichletArchGamma false s` for odd `χ`. -/
theorem Odd.gammaFactor_eq_dirichletArchGamma {q : ℕ} {χ : DirichletCharacter ℂ q}
    (ho : χ.Odd) (s : ℂ) : χ.gammaFactor s = dirichletArchGamma false s := by
  simp [dirichletArchGamma, ho.gammaFactor_def]

/-- Nonvanishing of `dirichletArchGamma` on the right half-plane `0 < s.re`. -/
theorem dirichletArchGamma_ne_zero_of_re_pos (even : Bool) {s : ℂ} (hs : 0 < s.re) :
    dirichletArchGamma even s ≠ 0 := by
  cases even
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs

/-- Holomorphy of `dirichletArchGamma` on the right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_dirichletArchGamma (even : Bool) :
    DifferentiableOn ℂ (dirichletArchGamma even) {s : ℂ | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  have hne : ∀ (z : ℂ), 0 < z.re → DifferentiableAt ℂ Complex.Gammaℝ z := fun z hz ↦ by
    have hnot : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [div_ofNat_re, neg_re, natCast_re] at this
      have : 0 < (z / 2).re := by simp; linarith [hz]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hEq : Complex.Gammaℝ = fun u : ℂ ↦ (π : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2) :=
      funext fun u ↦ Complex.Gammaℝ_def u
    rw [hEq]
    exact (((differentiableAt_id.neg.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))).mul
      ((Complex.differentiableAt_Gamma _ hnot).comp z (differentiableAt_id.div_const 2))
  cases even
  · exact ((hne (s + 1) (by simp; linarith)).comp s
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  · exact (hne s hs).differentiableWithinAt

private lemma exists_rpow_mul_exp_neg_mul_sq_le {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      (1 + |v|) ^ M * Real.exp (-c * v ^ 2) ≤ C * Real.exp (-(c / 2) * v ^ 2) := by
  refine ⟨(2 : ℝ) ^ M * Real.exp (M ^ 2 / (2 * c)), by positivity, fun v ↦ ?_⟩
  have h1 : 1 + |v| ≤ 2 * Real.exp |v| := by
    have h := Real.add_one_le_exp |v|
    linarith [Real.exp_pos |v|]
  have h2 : (1 + |v|) ^ M ≤ (2 : ℝ) ^ M * Real.exp (M * |v|) := by
    calc (1 + |v|) ^ M ≤ (2 * Real.exp |v|) ^ M := Real.rpow_le_rpow (by positivity) h1 hM
      _ = (2 : ℝ) ^ M * (Real.exp |v|) ^ M := Real.mul_rpow (by norm_num) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ M * Real.exp (M * |v|) := by rw [← Real.exp_mul, mul_comm |v| M]
  have hsq : M * |v| - c * v ^ 2 ≤ -(c / 2) * v ^ 2 + M ^ 2 / (2 * c) := by
    have h : 0 ≤ (c / 2) * (|v| - M / c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    rw [sub_sq, sq_abs] at h
    have hc_ne : c ≠ 0 := hc.ne'
    have hid : (c / 2) * (v ^ 2 - 2 * |v| * (M / c) + (M / c) ^ 2) =
        (c / 2) * v ^ 2 - M * |v| + M ^ 2 / (2 * c) := by
      field_simp
    rw [hid] at h
    linarith
  calc (1 + |v|) ^ M * Real.exp (-c * v ^ 2)
      ≤ ((2 : ℝ) ^ M * Real.exp (M * |v|)) * Real.exp (-c * v ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ M * Real.exp (M * |v| - c * v ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (2 : ℝ) ^ M * Real.exp (-(c / 2) * v ^ 2 + M ^ 2 / (2 * c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
    _ = ((2 : ℝ) ^ M * Real.exp (M ^ 2 / (2 * c))) * Real.exp (-(c / 2) * v ^ 2) := by
        rw [Real.exp_add]; ring

private lemma exists_norm_dirichletArchGamma_le_on_strip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧ ∀ (even : Bool) (s : ℂ), a ≤ s.re → s.re ≤ b →
      ‖dirichletArchGamma even s‖ ≤ C * (1 + |s.im|) ^ M := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ :=
    RiemannZeta.exists_stirling_bounds_on_strip (B := (b + 1) / 2 + 1) (by linarith)
  set C₀ : ℝ := (max 1 (Real.pi ^ (-a / 2))) * (2 / a) * c₂
  set M₀ : ℝ := (b + 1) / 2 + 1
  refine ⟨C₀, M₀, by positivity, by dsimp [M₀]; linarith, fun even s hsa hsb ↦ ?_⟩
  have hGammaℝ_bd : ∀ u : ℂ, a ≤ u.re → u.re ≤ b + 1 →
      ‖Complex.Gammaℝ u‖ ≤ C₀ * (1 + |u.im|) ^ M₀ := fun u hua hub ↦ by
    have hu_re : 0 < (u / 2).re := by simp; linarith
    have hu_ne : u / 2 ≠ 0 := fun h ↦ by simp [h] at hu_re
    have hnorm_ge : a / 2 ≤ ‖u / 2‖ :=
      (by simp; linarith : a / 2 ≤ (u / 2).re).trans
        (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have hG_eq : Complex.Gamma (u / 2) = Complex.Gamma (u / 2 + 1) / (u / 2) := by
      rw [Complex.Gamma_add_one _ hu_ne, mul_div_cancel_left₀ _ hu_ne]
    have hst_u := (hst (u / 2 + 1) (by simp; linarith) (by dsimp [M₀]; simp; linarith)).2
    have hpi_bd : ‖(π : ℂ) ^ (-u / 2)‖ ≤ max 1 (Real.pi ^ (-a / 2)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-u / 2).re ≤ -a / 2 := by simp; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) hre).trans
        (le_max_right _ _)
    have him_le : 1 + |(u / 2 + 1).im| ≤ 1 + |u.im| := by
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, add_zero, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg u.im]
    have hexp_le : (u / 2 + 1).re - 1 / 2 ≤ M₀ := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, M₀]
      linarith
    have hpow_le : (1 + |(u / 2 + 1).im|) ^ ((u / 2 + 1).re - 1 / 2) ≤ (1 + |u.im|) ^ M₀ :=
      (Real.rpow_le_rpow (by positivity) him_le (by simp; linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u.im]) hexp_le)
    have hExp_le : Real.exp (-π * |(u / 2 + 1).im| / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg (u / 2 + 1).im])
    have hinv_le : ‖u / 2‖⁻¹ ≤ 2 / a := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : (2 / a) * (a / 2) = 1 := by field_simp [ha.ne']
      nlinarith
    have hGam_bd : ‖Complex.Gamma (u / 2 + 1)‖ ≤ c₂ * (1 + |u.im|) ^ M₀ := by
      refine hst_u.trans ?_
      calc c₂ * (1 + |(u / 2 + 1).im|) ^ ((u / 2 + 1).re - 1 / 2) *
              Real.exp (-π * |(u / 2 + 1).im| / 2)
          ≤ c₂ * (1 + |u.im|) ^ M₀ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hc₂.le) hExp_le
              (Real.exp_pos _).le (by positivity)
        _ = c₂ * (1 + |u.im|) ^ M₀ := mul_one _
    rw [Complex.Gammaℝ_def, norm_mul, hG_eq, norm_div, div_eq_mul_inv]
    calc ‖(π : ℂ) ^ (-u / 2)‖ * (‖Complex.Gamma (u / 2 + 1)‖ * ‖u / 2‖⁻¹)
        ≤ max 1 (Real.pi ^ (-a / 2)) * ((c₂ * (1 + |u.im|) ^ M₀) * (2 / a)) :=
          mul_le_mul hpi_bd (mul_le_mul hGam_bd hinv_le (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C₀ * (1 + |u.im|) ^ M₀ := by dsimp [C₀]; ring
  cases even
  · simpa [dirichletArchGamma] using hGammaℝ_bd (s + 1) (by simp; linarith) (by simp; linarith)
  · simpa [dirichletArchGamma] using hGammaℝ_bd s hsa (by linarith)

/-- Gaussian-damped Mellin kernel for the smoothed second moment:
`(dirichletArchGamma even (1 / 2 + w) / dirichletArchGamma even (1 / 2)) ^ 2 * exp (w ^ 2)`. -/
noncomputable def secondMomentKernel (even : Bool) (w : ℂ) : ℂ :=
  (dirichletArchGamma even (1 / 2 + w) / dirichletArchGamma even (1 / 2)) ^ 2 *
    Complex.exp (w ^ 2)

/-- Definitional expansion of `secondMomentKernel`. -/
theorem secondMomentKernel_def (even : Bool) (w : ℂ) :
    secondMomentKernel even w =
      (dirichletArchGamma even (1 / 2 + w) / dirichletArchGamma even (1 / 2)) ^ 2 *
        Complex.exp (w ^ 2) :=
  rfl

/-- At `w = 0`, `secondMomentKernel even 0 = 1`. -/
@[simp]
theorem secondMomentKernel_zero (even : Bool) : secondMomentKernel even 0 = 1 := by
  have hne : dirichletArchGamma even (1 / 2) ≠ 0 :=
    dirichletArchGamma_ne_zero_of_re_pos even (by norm_num)
  rw [secondMomentKernel_def, add_zero, div_self hne]
  norm_num

/-- `secondMomentKernel even` is differentiable on `{w : ℂ | -1 / 2 < w.re}`. -/
theorem differentiableOn_secondMomentKernel (even : Bool) :
    DifferentiableOn ℂ (secondMomentKernel even) {w : ℂ | -1 / 2 < w.re} := by
  intro w hw
  change -1 / 2 < w.re at hw
  have hG : DifferentiableAt ℂ (dirichletArchGamma even) (1 / 2 + w) :=
    (differentiableOn_dirichletArchGamma even).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith))
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ dirichletArchGamma even (1 / 2 + u)) w :=
    hG.comp w ((differentiableAt_const (1 / 2 : ℂ)).add differentiableAt_id)
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.exp (u ^ 2)) w :=
    (differentiableAt_id.pow 2).cexp
  exact (((h1.div_const _).pow 2).mul h2).differentiableWithinAt

/-- Gaussian vertical decay of `secondMomentKernel` on any vertical strip `-1 / 4 ≤ w.re ≤ B`. -/
theorem exists_norm_secondMomentKernel_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (even : Bool) (w : ℂ), -1 / 4 ≤ w.re → w.re ≤ B →
      ‖secondMomentKernel even w‖ ≤ C * Real.exp (-(w.im ^ 2) / 2) := by
  obtain ⟨Cγ, Mγ, hCγ, hMγ, hγ_bd⟩ :=
    exists_norm_dirichletArchGamma_le_on_strip (a := 1 / 4) (b := 1 / 2 + B)
      (by norm_num) (by linarith)
  obtain ⟨Ce, hCe, he_bd⟩ :=
    exists_rpow_mul_exp_neg_mul_sq_le (c := 1) one_pos (show 0 ≤ 2 * Mγ by linarith)
  set d₀ : ℝ :=
    min ‖dirichletArchGamma true (1 / 2)‖ ‖dirichletArchGamma false (1 / 2)‖
  have hd₀ : 0 < d₀ := lt_min
    (norm_pos_iff.mpr (dirichletArchGamma_ne_zero_of_re_pos true (by norm_num)))
    (norm_pos_iff.mpr (dirichletArchGamma_ne_zero_of_re_pos false (by norm_num)))
  set K₀ : ℝ := (Cγ / d₀) ^ 2 * Real.exp (max (1 / 16) (B ^ 2))
  refine ⟨K₀ * Ce, by positivity, fun even w hw_lo hw_hi ↦ ?_⟩
  have hre_lo : 1 / 4 ≤ (1 / 2 + w).re := by simp; linarith
  have hre_hi : (1 / 2 + w).re ≤ 1 / 2 + B := by simp; linarith
  have hγ := hγ_bd even (1 / 2 + w) hre_lo hre_hi
  have him : |(1 / 2 + w).im| = |w.im| := by simp
  rw [him] at hγ
  have hden : d₀ ≤ ‖dirichletArchGamma even (1 / 2)‖ := by
    cases even
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hrat : ‖dirichletArchGamma even (1 / 2 + w) / dirichletArchGamma even (1 / 2)‖ ^ 2 ≤
      (Cγ / d₀) ^ 2 * (1 + |w.im|) ^ (2 * Mγ) := by
    rw [norm_div]
    have hq : ‖dirichletArchGamma even (1 / 2 + w)‖ / ‖dirichletArchGamma even (1 / 2)‖ ≤
        (Cγ / d₀) * (1 + |w.im|) ^ Mγ :=
      (div_le_div₀ (by positivity) hγ hd₀ hden).trans_eq (by ring)
    calc (‖dirichletArchGamma even (1 / 2 + w)‖ / ‖dirichletArchGamma even (1 / 2)‖) ^ 2
        ≤ ((Cγ / d₀) * (1 + |w.im|) ^ Mγ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq 2
      _ = (Cγ / d₀) ^ 2 * ((1 + |w.im|) ^ Mγ) ^ 2 := mul_pow _ _ _
      _ = (Cγ / d₀) ^ 2 * (1 + |w.im|) ^ (2 * Mγ) := by
          rw [← Real.rpow_natCast ((1 + |w.im|) ^ Mγ) 2, ← Real.rpow_mul (by positivity)]
          simp [mul_comm]
  have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp (max (1 / 16) (B ^ 2)) * Real.exp (-(w.im ^ 2)) := by
    rw [Complex.norm_exp, show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by
      rw [sq, Complex.mul_re]; ring]
    have hwsq : w.re ^ 2 ≤ max (1 / 16) (B ^ 2) := by
      rcases le_total 0 w.re with h0 | h0
      · exact (pow_le_pow_left₀ h0 hw_hi 2).trans (le_max_right _ _)
      · have hneg : 0 ≤ -w.re := by linarith
        have hle : -w.re ≤ 1 / 4 := by linarith
        calc w.re ^ 2 = (-w.re) ^ 2 := by ring
          _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hneg hle 2
          _ = 1 / 16 := by norm_num
          _ ≤ max (1 / 16) (B ^ 2) := le_max_left _ _
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [secondMomentKernel_def, norm_mul, norm_pow]
  have he' := he_bd w.im
  simp only [neg_one_mul] at he'
  calc ‖dirichletArchGamma even (1 / 2 + w) / dirichletArchGamma even (1 / 2)‖ ^ 2 *
          ‖Complex.exp (w ^ 2)‖
      ≤ ((Cγ / d₀) ^ 2 * (1 + |w.im|) ^ (2 * Mγ)) *
          (Real.exp (max (1 / 16) (B ^ 2)) * Real.exp (-(w.im ^ 2))) :=
        mul_le_mul hrat hexp (norm_nonneg _) (by positivity)
    _ = K₀ * ((1 + |w.im|) ^ (2 * Mγ) * Real.exp (-1 * w.im ^ 2)) := by
        dsimp [K₀]; ring_nf
    _ ≤ K₀ * (Ce * Real.exp (-(1 / 2 : ℝ) * w.im ^ 2)) :=
        mul_le_mul_of_nonneg_left (he_bd w.im) (by positivity)
    _ = (K₀ * Ce) * Real.exp (-(w.im ^ 2) / 2) := by ring_nf

/-! ### Section 2: Smoothed weight, power decay, and approximate functional equation -/

/-- Smoothed Mellin weight for the second moment of primitive Dirichlet $L$-functions:
`W_even(y) = (1 / 2π) ∫ v, secondMomentKernel even (1 + i v) * y ^ (-(1 + i v)) / (1 + i v)`. -/
noncomputable def secondMomentWeight (even : Bool) (y : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I) *
      (y : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I)) / ((1 : ℂ) + (v : ℂ) * I)

/-- Definitional expansion of `secondMomentWeight`. -/
theorem secondMomentWeight_def (even : Bool) (y : ℝ) :
    secondMomentWeight even y =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I) *
          (y : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I)) / ((1 : ℂ) + (v : ℂ) * I) :=
  rfl

private lemma integrable_secondMomentKernel_line {even : Bool} {y σ : ℝ} (hy : 0 < y)
    (hσ : -1 / 4 ≤ σ) (hσ_ne : σ ≠ 0) :
    Integrable (fun v : ℝ ↦ secondMomentKernel even ((σ : ℂ) + (v : ℂ) * I) *
      (y : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) / ((σ : ℂ) + (v : ℂ) * I)) volume := by
  set B : ℝ := max 1 σ
  obtain ⟨C, hC, hbd⟩ := exists_norm_secondMomentKernel_le (B := B) (by positivity)
  have hmap : Continuous (fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne : ∀ v : ℝ, (σ : ℂ) + (v : ℂ) * I ≠ 0 := fun v h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, zero_re] at this
    exact hσ_ne this
  have hK_cont : Continuous (fun v : ℝ ↦ secondMomentKernel even ((σ : ℂ) + (v : ℂ) * I)) :=
    continuousOn_univ.mp ((differentiableOn_secondMomentKernel even).continuousOn.comp
      hmap.continuousOn fun v _ ↦ by
        change -1 / 2 < ((σ : ℂ) + (v : ℂ) * I).re
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        linarith)
  have hpow_cont : Continuous (fun v : ℝ ↦ (y : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))) :=
    Continuous.const_cpow hmap.neg (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  have hcont : Continuous (fun v : ℝ ↦ secondMomentKernel even ((σ : ℂ) + (v : ℂ) * I) *
      (y : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) / ((σ : ℂ) + (v : ℂ) * I)) :=
    (hK_cont.mul hpow_cont).div hmap hne
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C * y ^ (-σ) / |σ|))
    hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have h1 := hbd even ((σ : ℂ) + (v : ℂ) * I) (by simp; linarith) (by simp [B])
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at h1
  have hre : (-((σ : ℂ) + (v : ℂ) * I)).re = -σ := by simp
  have hden : |σ| ≤ ‖(σ : ℂ) + (v : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm ((σ : ℂ) + (v : ℂ) * I); simpa using this
  rw [hre]
  calc ‖secondMomentKernel even ((σ : ℂ) + (v : ℂ) * I)‖ * y ^ (-σ) /
          ‖(σ : ℂ) + (v : ℂ) * I‖
      ≤ (C * Real.exp (-(v ^ 2) / 2)) * y ^ (-σ) / |σ| :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity))
          (abs_pos.mpr hσ_ne) hden
    _ = (C * y ^ (-σ) / |σ|) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by ring_nf

private lemma vertical_shift_secondMomentKernel {even : Bool} {y a b : ℝ} (hy : 0 < y)
    (ha0 : 0 < a) (hab : a ≤ b) :
    ∫ v : ℝ, secondMomentKernel even ((a : ℂ) + (v : ℂ) * I) *
        (y : ℂ) ^ (-((a : ℂ) + (v : ℂ) * I)) / ((a : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ, secondMomentKernel even ((b : ℂ) + (v : ℂ) * I) *
        (y : ℂ) ^ (-((b : ℂ) + (v : ℂ) * I)) / ((b : ℂ) + (v : ℂ) * I) := by
  let g : ℂ → ℂ := fun w ↦ secondMomentKernel even w * (y : ℂ) ^ (-w) / w
  obtain ⟨C, hC, hbd⟩ := exists_norm_secondMomentKernel_le (B := b) (by linarith)
  have hg_diff : ∀ V : ℝ, DifferentiableOn ℂ g (Complex.Rectangle ((a : ℂ) + (-V : ℂ) * I)
      ((b : ℂ) + (V : ℂ) * I)) := fun V u hu ↦ by
    have hre : a ≤ u.re ∧ u.re ≤ b := by
      have hu1 := hu.1
      rw [Set.mem_preimage, show ((a : ℂ) + (-V : ℂ) * I).re = a by simp,
        show ((b : ℂ) + (V : ℂ) * I).re = b by simp, Set.uIcc_of_le hab] at hu1
      exact hu1
    have hu_pos : 0 < u.re := lt_of_lt_of_le ha0 hre.1
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_pos
    have hK : DifferentiableWithinAt ℂ (secondMomentKernel even)
        (Complex.Rectangle ((a : ℂ) + (-V : ℂ) * I) ((b : ℂ) + (V : ℂ) * I)) u :=
      (differentiableOn_secondMomentKernel even u (by change -1 / 2 < u.re; linarith)).mono
        fun q hq ↦ by
          have hq1 := hq.1
          rw [Set.mem_preimage, show ((a : ℂ) + (-V : ℂ) * I).re = a by simp,
            show ((b : ℂ) + (V : ℂ) * I).re = b by simp, Set.uIcc_of_le hab] at hq1
          change -1 / 2 < q.re; linarith [hq1.1]
    have hP : DifferentiableWithinAt ℂ (fun q : ℂ ↦ (y : ℂ) ^ (-q))
        (Complex.Rectangle ((a : ℂ) + (-V : ℂ) * I) ((b : ℂ) + (V : ℂ) * I)) u :=
      (differentiableAt_id.neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).differentiableWithinAt
    exact (hK.mul hP).div differentiableWithinAt_id hu_ne
  have hrect : ∀ V : ℝ, 0 ≤ V →
      (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)) = 0 := fun V _ ↦ by
    have hz0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((a : ℂ) + (-V : ℂ) * I) ((b : ℂ) + (V : ℂ) * I) (hg_diff V)
    simpa [smul_eq_mul] using hz0
  set Ymax : ℝ := max (y ^ (-a)) (y ^ (-b))
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun V : ℝ ↦ ∫ x : ℝ in a..b, g ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    set K₁ : ℝ := C * Ymax / a * (b - a)
    have hlim0 : Tendsto (fun V : ℝ ↦ K₁ * Real.exp (-(V ^ 2) / 2)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun V : ℝ ↦ Real.exp (-(V ^ 2) / 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num : (0 : ℝ) < 2))).congr
              fun V ↦ by simp [neg_div])
      simpa using hexp.const_mul K₁
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
    have hbd_x : ∀ x ∈ Set.uIoc a b,
        ‖g ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤ C * Ymax / a * Real.exp (-(V ^ 2) / 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have hx_lo : a ≤ x := hx.1.le
      have hx_hi : x ≤ b := hx.2
      have hK := hbd even ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I) (by simp; linarith)
        (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]; exact hx_hi)
      have him2 : (((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I).im) ^ 2 = V ^ 2 := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rw [mul_pow, ← sq_abs sgn, hsgn]; ring
      rw [him2] at hK
      have hpow : ‖(y : ℂ) ^ (-((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))‖ ≤ Ymax := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
        have hre : (-((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).re = -x := by simp
        rw [hre]
        rcases le_or_gt y 1 with hy1 | hy1
        · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)).trans (le_max_left _ _)
      have hden : a ≤ ‖(x : ℂ) + ((sgn * V : ℝ) : ℂ) * I‖ :=
        hx_lo.trans ((le_abs_self x).trans
          (by simpa using Complex.abs_re_le_norm ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)))
      dsimp only [g]
      rw [norm_div, norm_mul]
      calc ‖secondMomentKernel even _‖ * ‖(y : ℂ) ^ _‖ / ‖_‖
          ≤ (C * Real.exp (-(V ^ 2) / 2)) * Ymax / a :=
            div_le_div₀ (by positivity) (mul_le_mul hK hpow (norm_nonneg _) (by positivity))
              ha0 hden
        _ = C * Ymax / a * Real.exp (-(V ^ 2) / 2) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
    refine hnorm.trans ?_
    rw [abs_of_nonneg (by linarith)]
    exact le_of_eq (by dsimp [K₁]; ring)
  have htop := hhoriz 1 (by norm_num)
  have hbot := hhoriz (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at htop hbot
  have ha_int := integrable_secondMomentKernel_line (even := even) (σ := a) hy (by linarith) ha0.ne'
  have hb_int :=
    integrable_secondMomentKernel_line (even := even) (σ := b) hy (by linarith) (by linarith)
  have hlim_a : Tendsto (fun V : ℝ ↦ ∫ v in (-V)..V, g ((a : ℂ) + (v : ℂ) * I))
      atTop (𝓝 (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I))) :=
    intervalIntegral_tendsto_integral ha_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_b : Tendsto (fun V : ℝ ↦ ∫ v in (-V)..V, g ((b : ℂ) + (v : ℂ) * I))
      atTop (𝓝 (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hb_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_zero : Tendsto (fun V : ℝ ↦
      (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (I * (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I)))) := by
    have h0 : (0 : ℂ) - 0 + I * (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I)) =
        I * (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I)) := by ring
    rw [← h0]
    exact (((hbot.congr fun V ↦ by simp [Complex.ofReal_neg]).sub htop).add
      (tendsto_const_nhds.mul hlim_b)).sub (tendsto_const_nhds.mul hlim_a)
  have heq0 : I * (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I)) -
      I * (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I)) = 0 :=
    tendsto_nhds_unique hlim_zero (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with V hV; exact (hrect V hV).symm))
  have heqI : I * (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I)) =
      I * (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I)) := by linear_combination -heq0
  exact mul_left_cancel₀ Complex.I_ne_zero heqI

/-- Rapid power decay of `secondMomentWeight`: for `B > 0`,
`‖secondMomentWeight even y‖ ≤ C * y ^ (-B)`. -/
theorem exists_norm_secondMomentWeight_le {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (even : Bool) (y : ℝ), 0 < y →
      ‖secondMomentWeight even y‖ ≤ C * y ^ (-B) := by
  obtain ⟨Ck, hCk, hbd⟩ := exists_norm_secondMomentKernel_le (B := max 1 B) (by positivity)
  set I0 : ℝ := ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨(2 * π)⁻¹ * (Ck / B * I0) + 1, by positivity, fun even y hy ↦ ?_⟩
  have hshift : ∫ v : ℝ, secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I) *
        (y : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I)) / ((1 : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ, secondMomentKernel even ((B : ℂ) + (v : ℂ) * I) *
        (y : ℂ) ^ (-((B : ℂ) + (v : ℂ) * I)) / ((B : ℂ) + (v : ℂ) * I) := by
    rcases le_or_gt 1 B with h1B | hB1
    · simpa using vertical_shift_secondMomentKernel (even := even) hy one_pos h1B
    · simpa using (vertical_shift_secondMomentKernel (even := even) hy hB hB1.le).symm
  rw [secondMomentWeight_def, hshift, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * π)]
  have hint_norm : ‖∫ v : ℝ, secondMomentKernel even ((B : ℂ) + (v : ℂ) * I) *
        (y : ℂ) ^ (-((B : ℂ) + (v : ℂ) * I)) / ((B : ℂ) + (v : ℂ) * I)‖ ≤
      (Ck * y ^ (-B) / B) * I0 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
      (Eventually.of_forall fun v ↦ ?_)
    have hK := hbd even ((B : ℂ) + (v : ℂ) * I) (by simp; linarith) (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at hK
    have hden : B ≤ ‖(B : ℂ) + (v : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((B : ℂ) + (v : ℂ) * I); simpa [abs_of_pos hB] using this
    dsimp only
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
      show (-((B : ℂ) + (v : ℂ) * I)).re = -B by simp]
    calc ‖secondMomentKernel even ((B : ℂ) + (v : ℂ) * I)‖ * y ^ (-B) / ‖(B : ℂ) + (v : ℂ) * I‖
        ≤ (Ck * Real.exp (-(v ^ 2) / 2)) * y ^ (-B) / B :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hK (by positivity)) hB hden
      _ = (Ck * y ^ (-B) / B) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by ring_nf
  calc (2 * π)⁻¹ * ‖∫ v : ℝ, _‖
      ≤ (2 * π)⁻¹ * ((Ck * y ^ (-B) / B) * I0) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = ((2 * π)⁻¹ * (Ck / B * I0)) * y ^ (-B) := by ring
    _ ≤ ((2 * π)⁻¹ * (Ck / B * I0) + 1) * y ^ (-B) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma tsum_prod_LSeries_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' p : ℕ × ℕ, LSeries.term (fun k : ℕ ↦ χ k) s p.1 *
        LSeries.term (fun k : ℕ ↦ χ⁻¹ k) s p.2) =
      χ.LFunction s * χ⁻¹.LFunction s := by
  have h1 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs
  have h2 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ⁻¹ k) s n) :=
    χ⁻¹.LSeriesSummable_of_one_lt_re hs
  rw [χ.LFunction_eq_LSeries hs, χ⁻¹.LFunction_eq_LSeries hs, LSeries, LSeries]
  exact (tsum_mul_tsum_of_summable_norm h1.norm h2.norm).symm

/-- **Exact smoothed approximate functional equation for `‖χ.LFunction (1 / 2)‖ ^ 2`** for any
primitive nonprincipal character `χ : DirichletCharacter ℂ q`. -/
theorem norm_LFunction_half_sq_eq_tsum_secondMomentWeight {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {even : Bool}
    (hpar : even = true ↔ χ.Even) :
    ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) =
      2 * ∑' p : ℕ × ℕ,
        if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          χ p.1 * χ⁻¹ p.2 / ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ) *
            secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))
        else 0 := by
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hgamma_eq : ∀ s : ℂ, χ.gammaFactor s = dirichletArchGamma even s := fun s ↦ by
    cases even
    · have ho : χ.Odd := χ.even_or_odd.resolve_left (fun h ↦ by simpa using hpar.mpr h)
      exact ho.gammaFactor_eq_dirichletArchGamma s
    · exact (hpar.mp rfl).gammaFactor_eq_dirichletArchGamma s
  have hgamma_inv_eq : ∀ s : ℂ, χ⁻¹.gammaFactor s = dirichletArchGamma even s := fun s ↦ by
    cases even
    · have ho : χ⁻¹.Odd :=
        χ⁻¹.even_or_odd.resolve_left (fun h ↦ by simpa using hpar.mpr ((even_inv_iff χ).mp h))
      exact ho.gammaFactor_eq_dirichletArchGamma s
    · exact ((even_inv_iff χ).mpr (hpar.mp rfl)).gammaFactor_eq_dirichletArchGamma s
  set Γ₀ : ℂ := dirichletArchGamma even (1 / 2)
  have hΓ₀_ne : Γ₀ ≠ 0 := dirichletArchGamma_ne_zero_of_re_pos even (by norm_num)
  let Φ : ℂ → ℂ := fun w ↦
    χ.completedLFunction (1 / 2 + w) * χ⁻¹.completedLFunction (1 / 2 + w) / (Γ₀ ^ 2) *
      (q : ℂ) ^ w * Complex.exp (w ^ 2)
  let F : ℂ → ℂ := fun w ↦ Φ w * w⁻¹
  have hΦ_diff : Differentiable ℂ Φ := by
    have hc1 : Differentiable ℂ (fun w : ℂ ↦ χ.completedLFunction (1 / 2 + w)) :=
      (differentiable_completedLFunction hne).comp (differentiable_id.const_add _)
    have hc2 : Differentiable ℂ (fun w : ℂ ↦ χ⁻¹.completedLFunction (1 / 2 + w)) :=
      (differentiable_completedLFunction (inv_ne_one.mpr hne)).comp (differentiable_id.const_add _)
    have hq : Differentiable ℂ (fun w : ℂ ↦ (q : ℂ) ^ w) :=
      differentiable_id.const_cpow (Or.inl hq_ne)
    exact (((hc1.mul hc2).div_const _).mul hq).mul (differentiable_id.pow 2).cexp
  have hΦ0 : Φ 0 = ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) := by
    have hL1 : χ.completedLFunction (1 / 2) / Γ₀ = χ.LFunction (1 / 2) := by
      rw [χ.LFunction_eq_completed_div_gammaFactor (1 / 2) (Or.inl (by norm_num)), hgamma_eq]
    have hL2 : χ⁻¹.completedLFunction (1 / 2) / Γ₀ = χ⁻¹.LFunction (1 / 2) := by
      rw [χ⁻¹.LFunction_eq_completed_div_gammaFactor (1 / 2) (Or.inl (by norm_num)), hgamma_inv_eq]
    have hconj : χ⁻¹.LFunction (1 / 2) = conj (χ.LFunction (1 / 2)) := by
      have h := χ.LFunction_inv_conj (s := ((1 / 2 : ℝ) : ℂ)) (Or.inl (by norm_num))
      rw [Complex.conj_ofReal] at h
      simpa using h
    dsimp [Φ]
    rw [add_zero, Complex.cpow_zero, mul_one, show (0 : ℂ) ^ 2 = 0 by norm_num, Complex.exp_zero,
      mul_one, show χ.completedLFunction (1 / 2) * χ⁻¹.completedLFunction (1 / 2) / Γ₀ ^ 2 =
        (χ.completedLFunction (1 / 2) / Γ₀) * (χ⁻¹.completedLFunction (1 / 2) / Γ₀) by ring,
      hL1, hL2, hconj, Complex.mul_conj', Complex.ofReal_pow]
  have hΦ_symm : ∀ w : ℂ, Φ (-w) = Φ w := fun w ↦ by
    have hfe1 := hχ.completedLFunction_one_sub (1 / 2 + w)
    have hfe2 := hχ.inv.completedLFunction_one_sub (1 / 2 + w)
    rw [show 1 - (1 / 2 + w) = 1 / 2 - w by ring,
      show (1 / 2 + w) - 1 / 2 = w by ring] at hfe1 hfe2
    have hroot : χ.rootNumber * χ⁻¹.rootNumber = 1 := by
      rw [rootNumber_inv, Complex.mul_conj', norm_rootNumber hχ]; simp
    have hq2 : (q : ℂ) ^ w * (q : ℂ) ^ w * (q : ℂ) ^ (-w) = (q : ℂ) ^ w := by
      rw [← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    dsimp [Φ]
    rw [show (1 / 2 : ℂ) + -w = 1 / 2 - w by ring, hfe1, hfe2, inv_inv]
    calc (q : ℂ) ^ w * χ.rootNumber * χ⁻¹.completedLFunction (1 / 2 + w) *
            ((q : ℂ) ^ w * χ⁻¹.rootNumber * χ.completedLFunction (1 / 2 + w)) / Γ₀ ^ 2 *
            (q : ℂ) ^ (-w) * Complex.exp ((-w) ^ 2)
        = (χ.completedLFunction (1 / 2 + w) * χ⁻¹.completedLFunction (1 / 2 + w) / Γ₀ ^ 2) *
            ((q : ℂ) ^ w * (q : ℂ) ^ w * (q : ℂ) ^ (-w)) * (χ.rootNumber * χ⁻¹.rootNumber) *
            Complex.exp (w ^ 2) := by rw [neg_sq]; ring
      _ = _ := by rw [hq2, hroot, mul_one]
  obtain ⟨C_L, A_L, B_L, hC_L, hA_L, hB_L, hL_bd⟩ :=
    exists_norm_LFunction_le_on_strip (1 / 2) (3 / 2)
  obtain ⟨C_γ, M_γ, hC_γ, hM_γ, hγ_bd⟩ :=
    exists_norm_dirichletArchGamma_le_on_strip (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
  have hΦ_strip : ∃ C_Φ M_Φ : ℝ, 0 < C_Φ ∧ 0 ≤ M_Φ ∧ ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 1 →
      ‖Φ w‖ ≤ C_Φ * (1 + |w.im|) ^ M_Φ * Real.exp (-(w.im ^ 2)) := by
    have hhalf_bd : ∃ C₀ M₀ : ℝ, 0 < C₀ ∧ 0 ≤ M₀ ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        ‖Φ u‖ ≤ C₀ * (1 + |u.im|) ^ M₀ * Real.exp (-(u.im ^ 2)) := by
      set C_c : ℝ := C_γ * (C_L * (q : ℝ) ^ A_L * (4 : ℝ) ^ B_L)
      set C₀ : ℝ := (C_c ^ 2 / ‖Γ₀‖ ^ 2) * (q : ℝ) * Real.exp 1
      refine ⟨C₀, 2 * (M_γ + B_L), by positivity, by positivity, fun u hu_lo hu_hi ↦ ?_⟩
      have hs_lo : 1 / 2 ≤ (1 / 2 + u).re := by simp; linarith
      have hs_hi : (1 / 2 + u).re ≤ 3 / 2 := by simp; linarith
      have hs0 : 1 / 2 + u ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [add_re, one_re, div_ofNat_re, zero_re] at this
        linarith
      have hcomp_bd : ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive → ψ ≠ 1 →
          ‖ψ.completedLFunction (1 / 2 + u)‖ ≤ C_c * (1 + |u.im|) ^ (M_γ + B_L) :=
        fun ψ hψp hψ ↦ by
          have hEq : ψ.completedLFunction (1 / 2 + u) =
              ψ.gammaFactor (1 / 2 + u) * ψ.LFunction (1 / 2 + u) := by
            rw [ψ.LFunction_eq_completed_div_gammaFactor (1 / 2 + u) (Or.inl hs0),
              mul_div_cancel₀ _ (ψ.gammaFactor_ne_zero_of_re_pos (by simp; linarith))]
          have hΓ : ‖ψ.gammaFactor (1 / 2 + u)‖ ≤ C_γ * (1 + |u.im|) ^ M_γ := by
            rcases ψ.even_or_odd with he | ho
            · rw [he.gammaFactor_eq_dirichletArchGamma]
              simpa using hγ_bd true (1 / 2 + u) hs_lo hs_hi
            · rw [ho.gammaFactor_eq_dirichletArchGamma]
              simpa using hγ_bd false (1 / 2 + u) hs_lo hs_hi
          have hL := hL_bd ψ hψp hψ (1 / 2 + u) hs_lo hs_hi
          have h4 : |(1 / 2 + u).im| + 4 ≤ 4 * (1 + |u.im|) := by
            simp only [add_im, one_im, div_ofNat_im, zero_div, zero_add]
            linarith [abs_nonneg u.im]
          have hL' : ‖ψ.LFunction (1 / 2 + u)‖ ≤
              (C_L * (q : ℝ) ^ A_L * (4 : ℝ) ^ B_L) * (1 + |u.im|) ^ B_L := by
            refine hL.trans ?_
            have hp := Real.rpow_le_rpow (by positivity) h4 (by positivity : (0 : ℝ) ≤ B_L)
            rw [Real.mul_rpow (by positivity) (by positivity)] at hp
            calc C_L * (q : ℝ) ^ A_L * (|(1 / 2 + u).im| + 4) ^ B_L
                ≤ C_L * (q : ℝ) ^ A_L * ((4 : ℝ) ^ B_L * (1 + |u.im|) ^ B_L) := by gcongr
              _ = (C_L * (q : ℝ) ^ A_L * (4 : ℝ) ^ B_L) * (1 + |u.im|) ^ B_L := by ring
          rw [hEq, norm_mul, Real.rpow_add (by positivity : 0 < 1 + |u.im|)]
          calc ‖ψ.gammaFactor (1 / 2 + u)‖ * ‖ψ.LFunction (1 / 2 + u)‖
              ≤ (C_γ * (1 + |u.im|) ^ M_γ) *
                  ((C_L * (q : ℝ) ^ A_L * (4 : ℝ) ^ B_L) * (1 + |u.im|) ^ B_L) :=
                mul_le_mul hΓ hL' (norm_nonneg _) (by positivity)
            _ = C_c * ((1 + |u.im|) ^ M_γ * (1 + |u.im|) ^ B_L) := by dsimp [C_c]; ring
      have hc1 := hcomp_bd χ hχ hne
      have hc2 := hcomp_bd χ⁻¹ hχ.inv (inv_ne_one.mpr hne)
      have hq_u : ‖(q : ℂ) ^ u‖ ≤ (q : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) hu_hi
      have hexp_u : ‖Complex.exp (u ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(u.im ^ 2)) := by
        rw [Complex.norm_exp,
          show (u ^ 2).re = u.re ^ 2 - u.im ^ 2 by rw [sq, Complex.mul_re]; ring,
          ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have husq : u.re ^ 2 ≤ 1 := by nlinarith
        linarith
      dsimp [Φ]
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow]
      calc (‖χ.completedLFunction (1 / 2 + u)‖ *
              ‖χ⁻¹.completedLFunction (1 / 2 + u)‖ / ‖Γ₀‖ ^ 2) *
              ‖(q : ℂ) ^ u‖ * ‖Complex.exp (u ^ 2)‖
          ≤ ((C_c * (1 + |u.im|) ^ (M_γ + B_L)) * (C_c * (1 + |u.im|) ^ (M_γ + B_L)) /
                ‖Γ₀‖ ^ 2) *
              (q : ℝ) * (Real.exp 1 * Real.exp (-(u.im ^ 2))) := by
            gcongr
        _ = C₀ * ((1 + |u.im|) ^ (M_γ + B_L) * (1 + |u.im|) ^ (M_γ + B_L)) *
              Real.exp (-(u.im ^ 2)) := by
            dsimp [C₀]; ring
        _ = C₀ * (1 + |u.im|) ^ (2 * (M_γ + B_L)) * Real.exp (-(u.im ^ 2)) := by
            rw [← Real.rpow_add (by positivity : 0 < 1 + |u.im|)]; ring_nf
    obtain ⟨C₀, M₀, hC₀, hM₀, hbd0⟩ := hhalf_bd
    refine ⟨C₀, M₀, hC₀, hM₀, fun w hw_lo hw_hi ↦ ?_⟩
    rcases le_or_gt 0 w.re with h0 | h0
    · exact hbd0 w h0 hw_hi
    · rw [← hΦ_symm w]
      have h1 := hbd0 (-w) (by simp; linarith) (by simp; linarith)
      simpa using h1
  obtain ⟨C_Φ, M_Φ, hC_Φ, hM_Φ, hΦ_bd⟩ := hΦ_strip
  obtain ⟨C_e, hC_e, he_bd⟩ := exists_rpow_mul_exp_neg_mul_sq_le (c := 1) one_pos hM_Φ
  have hrect : ∀ V : ℝ, 0 < V →
      (∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, F ((-1 : ℂ) + (v : ℂ) * I)) =
        2 * (π : ℂ) * I * ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) := fun V hV ↦ by
    have hslope : Tendsto (fun w : ℂ ↦ F w - Φ 0 * (w - 0)⁻¹) (𝓝[≠] 0) (𝓝 (deriv Φ 0)) := by
      have hd := hasDerivAt_iff_tendsto_slope.mp (hΦ_diff 0).hasDerivAt
      refine hd.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) ↦ ?_)
      simp only [slope_def_field, sub_zero, F]
      field_simp [hw]
    have hres := ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole (f := F)
      (z := (-1 : ℂ) + (-V : ℂ) * I) (w := (1 : ℂ) + (V : ℂ) * I)
      (p := 0) (r := Φ 0) (L := deriv Φ 0)
      (⟨⟨by simp, by simp⟩, ⟨by simp [hV], by simp [hV]⟩⟩)
      (fun u _ hu0 ↦ (hΦ_diff u).mul (differentiableAt_id.inv hu0))
      hslope
    simpa [hΦ0] using hres
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    set K₁ : ℝ := 2 * C_Φ * C_e
    have hlim0 : Tendsto (fun V : ℝ ↦ K₁ * Real.exp (-(V ^ 2) / 2)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun V : ℝ ↦ Real.exp (-(V ^ 2) / 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num : (0 : ℝ) < 2))).congr
              fun V ↦ by simp [neg_div])
      simpa using hexp.const_mul K₁
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
    have hbd_x : ∀ x ∈ Set.uIoc (-1 : ℝ) 1,
        ‖F ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤ C_Φ * C_e * Real.exp (-(V ^ 2) / 2) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have h1 := hΦ_bd ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)
        (by simp; linarith [hx.1])
        (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]; exact hx.2)
      have him : |((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I).im| = V := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
      have him2 : (((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I).im) ^ 2 = V ^ 2 := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rw [mul_pow, ← sq_abs sgn, hsgn]; ring
      rw [him, him2] at h1
      have hden : 1 ≤ ‖(x : ℂ) + ((sgn * V : ℝ) : ℂ) * I‖ := by
        have h := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add] at h
        rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)] at h; linarith
      dsimp only [F]
      rw [norm_mul, norm_inv]
      have he' := he_bd V
      simp only [neg_one_mul] at he'
      have hΦ1 : ‖Φ ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤
          C_Φ * ((1 + |V|) ^ M_Φ * Real.exp (-(V ^ 2))) := by
        rw [abs_of_pos (by linarith)]
        exact h1.trans_eq (by ring)
      calc ‖Φ _‖ * ‖_‖⁻¹ ≤ ‖Φ _‖ * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hden) (norm_nonneg _)
        _ ≤ C_Φ * ((1 + |V|) ^ M_Φ * Real.exp (-(V ^ 2))) := by
            rw [mul_one]; exact hΦ1
        _ ≤ C_Φ * (C_e * Real.exp (-(1 / 2 : ℝ) * V ^ 2)) :=
            mul_le_mul_of_nonneg_left he' hC_Φ.le
        _ = C_Φ * C_e * Real.exp (-(V ^ 2) / 2) := by ring_nf
    calc ‖∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖
        ≤ (C_Φ * C_e * Real.exp (-(V ^ 2) / 2)) * |(1 : ℝ) - (-1)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
      _ = K₁ * Real.exp (-(V ^ 2) / 2) := by
          rw [show (1 : ℝ) - (-1) = 2 by norm_num, abs_of_pos (by norm_num)]; dsimp [K₁]; ring
  have hF_int : Integrable (fun v : ℝ ↦ F ((1 : ℂ) + (v : ℂ) * I)) volume := by
    have hcont : Continuous (fun v : ℝ ↦ F ((1 : ℂ) + (v : ℂ) * I)) := by
      have hmap : Continuous (fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hne : ∀ v : ℝ, (1 : ℂ) + (v : ℂ) * I ≠ 0 := fun v h ↦ by
        have := congrArg Complex.re h
        simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, zero_re] at this
        norm_num at this
      exact (hΦ_diff.continuous.comp hmap).mul (hmap.inv₀ hne)
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C_Φ * C_e))
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    have h1 := hΦ_bd ((1 : ℂ) + (v : ℂ) * I) (by simp) (by simp)
    have hden : 1 ≤ ‖(1 : ℂ) + (v : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * I); simpa using this
    dsimp only [F]; rw [norm_mul, norm_inv]
    have he' := he_bd v
    simp only [neg_one_mul] at he'
    have hΦ1 : ‖Φ ((1 : ℂ) + (v : ℂ) * I)‖ ≤ C_Φ * ((1 + |v|) ^ M_Φ * Real.exp (-(v ^ 2))) := by
      have h1' : ‖Φ ((1 : ℂ) + (v : ℂ) * I)‖ ≤ C_Φ * (1 + |v|) ^ M_Φ * Real.exp (-(v ^ 2)) := by
        simpa using h1
      exact h1'.trans_eq (by ring)
    calc ‖Φ ((1 : ℂ) + (v : ℂ) * I)‖ * ‖(1 : ℂ) + (v : ℂ) * I‖⁻¹
        ≤ ‖Φ ((1 : ℂ) + (v : ℂ) * I)‖ * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hden) (norm_nonneg _)
      _ ≤ C_Φ * ((1 + |v|) ^ M_Φ * Real.exp (-(v ^ 2))) := by rw [mul_one]; exact hΦ1
      _ ≤ (C_Φ * C_e) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
          calc C_Φ * ((1 + |v|) ^ M_Φ * Real.exp (-(v ^ 2)))
              ≤ C_Φ * (C_e * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
                mul_le_mul_of_nonneg_left he' hC_Φ.le
            _ = _ := by ring
  have hleft_eq : ∀ V : ℝ, (∫ v : ℝ in (-V)..V, F ((-1 : ℂ) + (v : ℂ) * I)) =
      -(∫ v : ℝ in (-V)..V, F ((1 : ℂ) + (v : ℂ) * I)) := fun V ↦ by
    have hsym : ∀ v : ℝ, F ((-1 : ℂ) + (-v : ℂ) * I) = -F ((1 : ℂ) + (v : ℂ) * I) := fun v ↦ by
      have harg : (-1 : ℂ) + (-v : ℂ) * I = -((1 : ℂ) + (v : ℂ) * I) := by ring
      dsimp [F]
      rw [harg, hΦ_symm, inv_neg]; ring
    have hneg := intervalIntegral.integral_comp_neg (f := fun v : ℝ ↦ F ((-1 : ℂ) + (v : ℂ) * I))
      (a := -V) (b := V)
    rw [neg_neg] at hneg
    rw [← hneg]
    simp_rw [Complex.ofReal_neg, hsym, intervalIntegral.integral_neg]
  have hlim_V : Tendsto (fun V : ℝ ↦
      (∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, F ((-1 : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (2 * I * ∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I))) := by
    have h1 := intervalIntegral_tendsto_integral hF_int tendsto_neg_atTop_atBot tendsto_id
    have htop := hhoriz 1 (by norm_num)
    have hbot := hhoriz (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at htop hbot
    have hlim2 : Tendsto (fun V : ℝ ↦
        (∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (-V : ℂ) * I)) -
          (∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (V : ℂ) * I)) +
          (2 * I) * (∫ v : ℝ in (-V)..V, F ((1 : ℂ) + (v : ℂ) * I)))
        atTop (𝓝 (2 * I * ∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I))) := by
      have h0 : (0 : ℂ) - 0 + 2 * I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) =
          2 * I * ∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I) := by ring
      rw [← h0]
      exact ((hbot.congr fun V ↦ by simp [Complex.ofReal_neg]).sub htop).add
        (tendsto_const_nhds.mul h1)
    refine hlim2.congr fun V ↦ ?_
    rw [hleft_eq V]; ring
  have hint_eq : 2 * I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) =
      2 * (π : ℂ) * I * ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) :=
    tendsto_nhds_unique hlim_V (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV; exact (hrect V hV).symm))
  have hpi_I_ne : 2 * (π : ℂ) * I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hLsq : ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) =
      2 * (((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) := by
    have hdiv : ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) =
        (2 * I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I))) / (2 * (π : ℂ) * I) := by
      rw [hint_eq, mul_div_cancel_left₀ _ hpi_I_ne]
    rw [hdiv]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp [hpi, Complex.I_ne_zero]
  rw [hLsq]
  congr 1
  let G : ℕ × ℕ → ℝ → ℂ := fun p v ↦
    if 1 ≤ p.1 ∧ 1 ≤ p.2 then
      (χ p.1 * χ⁻¹ p.2 / ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)) *
        (secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I) *
          ((((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I)) /
          ((1 : ℂ) + (v : ℂ) * I))
    else 0
  have hF_series : ∀ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I) = ∑' p : ℕ × ℕ, G p v := by
    intro v
    set w : ℂ := (1 : ℂ) + (v : ℂ) * I
    set s : ℂ := 1 / 2 + w
    have hs_re : 1 < s.re := by simp [s, w]
    have hs0 : s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [zero_re] at this
      linarith
    have hc1 : χ.completedLFunction s =
        dirichletArchGamma even s * χ.LFunction s := by
      rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0), hgamma_eq,
        mul_div_cancel₀ _ (dirichletArchGamma_ne_zero_of_re_pos even (by linarith))]
    have hc2 : χ⁻¹.completedLFunction s =
        dirichletArchGamma even s * χ⁻¹.LFunction s := by
      rw [χ⁻¹.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0), hgamma_inv_eq,
        mul_div_cancel₀ _ (dirichletArchGamma_ne_zero_of_re_pos even (by linarith))]
    have hF_fac : F w = (secondMomentKernel even w * (q : ℂ) ^ w / w) *
        (χ.LFunction s * χ⁻¹.LFunction s) := by
      dsimp [F, Φ, secondMomentKernel, s]
      rw [hc1, hc2]; ring
    rw [hF_fac, ← tsum_prod_LSeries_of_one_lt_re χ hs_re, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rcases p with ⟨n₁, n₂⟩
    by_cases hp : 1 ≤ n₁ ∧ 1 ≤ n₂
    · have hn1 : n₁ ≠ 0 := by omega
      have hn2 : n₂ ≠ 0 := by omega
      have hn12 : 0 < (n₁ * n₂ : ℕ) := Nat.mul_pos (by omega) (by omega)
      have hn12_pos : (0 : ℝ) < ((n₁ * n₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hn12
      have hdiv_pos : 0 < ((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ) := div_pos hn12_pos hq_pos
      have hcpow_split : (q : ℂ) ^ w *
            ((n₁ : ℂ) ^ (-s) * (n₂ : ℂ) ^ (-s)) =
          ((n₁ * n₂ : ℕ) : ℂ) ^ (-1 / 2 : ℂ) *
            ((((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-w) := by
        have h1 : (n₁ : ℂ) ^ (-s) * (n₂ : ℂ) ^ (-s) = ((n₁ * n₂ : ℕ) : ℂ) ^ (-s) := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast n₁,
            ← Complex.ofReal_mul_cpow (Nat.cast_nonneg n₁)]
        have h2 : ((n₁ * n₂ : ℕ) : ℂ) ^ (-s) =
            ((n₁ * n₂ : ℕ) : ℂ) ^ (-1 / 2 : ℂ) * ((n₁ * n₂ : ℕ) : ℂ) ^ (-w) := by
          rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn12.ne')]; congr 1; dsimp [s]; ring
        have h3 : (q : ℂ) ^ w * ((n₁ * n₂ : ℕ) : ℂ) ^ (-w) =
            ((((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-w) := by
          rw [Complex.cpow_def_of_ne_zero hq_ne,
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn12.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv_pos.ne'),
            ← Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hq_pos.le, ← Complex.ofReal_log hn12_pos.le,
            ← Complex.ofReal_log hdiv_pos.le, Real.log_div hn12_pos.ne' hq_pos.ne']
          congr 1; push_cast; ring
        rw [h1, h2]; linear_combination ((n₁ * n₂ : ℕ) : ℂ) ^ (-1 / 2 : ℂ) * h3
      simp only [G, hp, and_self, ↓reduceIte, LSeries.term_of_ne_zero hn1,
        LSeries.term_of_ne_zero hn2]
      rw [show (1 / 2 : ℂ) = -(-1 / 2 : ℂ) by ring]
      have hcpow_inv : (((n₁ * n₂ : ℕ) : ℂ) ^ (-(-1 / 2 : ℂ)))⁻¹ =
          ((n₁ * n₂ : ℕ) : ℂ) ^ (-1 / 2 : ℂ) := by
        rw [← Complex.cpow_neg _ (-(-1 / 2 : ℂ)), neg_neg]
      rw [div_eq_mul_inv (χ n₁), div_eq_mul_inv (χ⁻¹ n₂),
        ← Complex.cpow_neg (n₁ : ℂ) s, ← Complex.cpow_neg (n₂ : ℂ) s,
        div_eq_mul_inv (χ n₁ * χ⁻¹ n₂), hcpow_inv]
      calc (secondMomentKernel even w * (q : ℂ) ^ w / w) *
              (χ n₁ * (n₁ : ℂ) ^ (-s) * (χ⁻¹ n₂ * (n₂ : ℂ) ^ (-s)))
          = (χ n₁ * χ⁻¹ n₂) * ((q : ℂ) ^ w * ((n₁ : ℂ) ^ (-s) * (n₂ : ℂ) ^ (-s))) *
              (secondMomentKernel even w / w) := by ring
        _ = (χ n₁ * χ⁻¹ n₂ * ((n₁ * n₂ : ℕ) : ℂ) ^ (-1 / 2 : ℂ)) *
              (secondMomentKernel even w *
                ((((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-w) / w) := by
            rw [hcpow_split]; ring
    · have h0 : n₁ = 0 ∨ n₂ = 0 := by omega
      rcases h0 with rfl | rfl <;> simp [G]
  obtain ⟨Ck, hCk, hK_bd⟩ := exists_norm_secondMomentKernel_le (B := 1) zero_le_one
  set I_exp : ℝ := ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  have hI_exp_nn : 0 ≤ I_exp := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hG_int : ∀ p : ℕ × ℕ, Integrable (G p) volume := fun ⟨n₁, n₂⟩ ↦ by
    by_cases hp : 1 ≤ n₁ ∧ 1 ≤ n₂
    · have hdiv_pos : 0 < ((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))) hq_pos
      simpa only [G, hp, and_self, ↓reduceIte, Complex.ofReal_one] using
        (integrable_secondMomentKernel_line (even := even) hdiv_pos
          (by norm_num) one_ne_zero).const_mul (χ n₁ * χ⁻¹ n₂ / ((n₁ * n₂ : ℕ) : ℂ) ^ (1 / 2 : ℂ))
    · simp only [G, hp, ↓reduceIte]; exact integrable_zero _ _ _
  have hG_sum : Summable (fun p : ℕ × ℕ ↦ ∫ v : ℝ, ‖G p v‖) := by
    have hbase : Summable (fun p : ℕ × ℕ ↦ (Ck * q * I_exp) *
        (((p.1 : ℝ) ^ (-3 / 2 : ℝ)) * ((p.2 : ℝ) ^ (-3 / 2 : ℝ)))) := by
      have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ)) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      exact (hs1.mul_of_nonneg hs1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun ⟨n₁, n₂⟩ ↦ ?_) hbase
    by_cases hp : 1 ≤ n₁ ∧ 1 ≤ n₂
    · have hn1 : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn2 : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn12 : (0 : ℝ) < ((n₁ * n₂ : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hdiv_pos : 0 < ((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ) := div_pos hn12 hq_pos
      have hpt : ∀ v : ℝ, ‖G (n₁, n₂) v‖ ≤
          (Ck * q * ((n₁ : ℝ) ^ (-3 / 2 : ℝ) * (n₂ : ℝ) ^ (-3 / 2 : ℝ))) *
            Real.exp (-(1 / 2 : ℝ) * v ^ 2) := fun v ↦ by
        simp only [G, hp, and_self, ↓reduceIte, norm_mul, norm_div]
        have hχ1 : ‖χ n₁‖ ≤ 1 := χ.norm_le_one _
        have hχ2 : ‖χ⁻¹ n₂‖ ≤ 1 := χ⁻¹.norm_le_one _
        have hK := hK_bd even ((1 : ℂ) + (v : ℂ) * I) (by simp; norm_num) (by simp)
        simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero, zero_add] at hK
        have hden : 1 ≤ ‖(1 : ℂ) + (v : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * I); simpa using this
        have hpow1 : ‖((n₁ * n₂ : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ =
            (n₁ : ℝ) ^ (1 / 2 : ℝ) * (n₂ : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn12,
            Nat.cast_mul, Real.mul_rpow hn1.le hn2.le]; simp
        have hpow2 : ‖((((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I))‖ =
            (q : ℝ) * ((n₁ : ℝ) ^ (-1 : ℝ) * (n₂ : ℝ) ^ (-1 : ℝ)) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hdiv_pos,
            show (-((1 : ℂ) + (v : ℂ) * I)).re = -1 by simp, Real.rpow_neg_one, inv_div,
            Nat.cast_mul, mul_comm (q : ℝ), div_eq_mul_inv, mul_inv, Real.rpow_neg_one,
            Real.rpow_neg_one]
          ring
        rw [hpow1, hpow2]
        have h12 : ‖χ n₁‖ * ‖χ⁻¹ n₂‖ ≤ 1 :=
          (mul_le_mul hχ1 hχ2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hfrac : ‖χ n₁‖ * ‖χ⁻¹ n₂‖ / ((n₁ : ℝ) ^ (1 / 2 : ℝ) * (n₂ : ℝ) ^ (1 / 2 : ℝ)) ≤
            1 / ((n₁ : ℝ) ^ (1 / 2 : ℝ) * (n₂ : ℝ) ^ (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right h12 (by positivity)
        have hker : ‖secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I)‖ *
              ((q : ℝ) * ((n₁ : ℝ) ^ (-1 : ℝ) * (n₂ : ℝ) ^ (-1 : ℝ))) /
              ‖(1 : ℂ) + (v : ℂ) * I‖ ≤
            (Ck * Real.exp (-(v ^ 2) / 2)) *
              ((q : ℝ) * ((n₁ : ℝ) ^ (-1 : ℝ) * (n₂ : ℝ) ^ (-1 : ℝ))) / 1 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hK (by positivity)) one_pos hden
        calc ‖χ n₁‖ * ‖χ⁻¹ n₂‖ / ((n₁ : ℝ) ^ (1 / 2 : ℝ) * (n₂ : ℝ) ^ (1 / 2 : ℝ)) *
                (‖secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I)‖ *
                  ((q : ℝ) * ((n₁ : ℝ) ^ (-1 : ℝ) * (n₂ : ℝ) ^ (-1 : ℝ))) /
                  ‖(1 : ℂ) + (v : ℂ) * I‖)
            ≤ (1 / ((n₁ : ℝ) ^ (1 / 2 : ℝ) * (n₂ : ℝ) ^ (1 / 2 : ℝ))) *
                ((Ck * Real.exp (-(v ^ 2) / 2)) *
                  ((q : ℝ) * ((n₁ : ℝ) ^ (-1 : ℝ) * (n₂ : ℝ) ^ (-1 : ℝ))) / 1) :=
              mul_le_mul hfrac hker (by positivity) (by positivity)
          _ = Ck * (q : ℝ) *
                (((n₁ : ℝ) ^ (-1 : ℝ) / (n₁ : ℝ) ^ (1 / 2 : ℝ)) *
                  ((n₂ : ℝ) ^ (-1 : ℝ) / (n₂ : ℝ) ^ (1 / 2 : ℝ))) *
                Real.exp (-(v ^ 2) / 2) := by ring
          _ = Ck * (q : ℝ) * ((n₁ : ℝ) ^ (-3 / 2 : ℝ) * (n₂ : ℝ) ^ (-3 / 2 : ℝ)) *
                Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
              rw [← Real.rpow_sub hn1, ← Real.rpow_sub hn2,
                show (-1 : ℝ) - 1 / 2 = -3 / 2 by norm_num]
              ring_nf
      calc ∫ v : ℝ, ‖G (n₁, n₂) v‖
          ≤ ∫ v : ℝ, (Ck * (q : ℝ) * ((n₁ : ℝ) ^ (-3 / 2 : ℝ) * (n₂ : ℝ) ^ (-3 / 2 : ℝ))) *
              Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
            integral_mono (hG_int (n₁, n₂)).norm
              ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _) hpt
        _ = (Ck * (q : ℝ) * I_exp) * ((n₁ : ℝ) ^ (-3 / 2 : ℝ) * (n₂ : ℝ) ^ (-3 / 2 : ℝ)) := by
            rw [integral_const_mul]; dsimp [I_exp]; ring
    · have h0 : ∫ v : ℝ, ‖G (n₁, n₂) v‖ = 0 := by simp [G, hp]
      rw [h0]; positivity
  simp_rw [hF_series]
  have hts := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
  rw [← hts, ← tsum_mul_left]
  refine tsum_congr fun ⟨n₁, n₂⟩ ↦ ?_
  by_cases hp : 1 ≤ n₁ ∧ 1 ≤ n₂
  · simp only [G, hp, and_self, ↓reduceIte, MeasureTheory.integral_const_mul,
      secondMomentWeight_def]
    ring
  · simp [G, hp]

end DirichletCharacter
