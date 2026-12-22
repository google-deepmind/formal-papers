module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The General Heun Differential Equation, Frobenius Power Series, and Real-Ray Continuation

This module develops the local complex-analytic Frobenius theory and global negative real-ray
continuation for Heun's general Fuchsian differential equation with four regular singular points at
`0`, `1`, `a`, and `∞`:
`Y''(z) + (γ / z + δ / (z - 1) + η / (z - a)) Y'(z) + (α β z - q) / (z (z - 1) (z - a)) Y(z) = 0`,
where `η = α + β - γ - δ + 1`.

## Main declarations

* `Heun.eta`, `Heun.NonResonant`, `Heun.ValidNegRay`: Fuchsian exponent `η = α + β - γ - δ + 1`,
  origin non-resonance `∀ n : ℕ, γ + n ≠ 0`, and negative-ray admissibility.
* `Heun.coeff`, `Heun.coeff_comm_alpha_beta`, `Heun.im_coeff_eq_zero`: three-term Frobenius
  coefficient recurrence, `(α, β)`-symmetry, and real-valuedness.
* `Heun.localRadius`, `Heun.localSeries`, `Heun.hasFPowerSeriesOnBall_localSeries`,
  `Heun.analyticOnNhd_localSeries`, `Heun.localSeries_cleared_ode`: explicit symmetric radius of
  convergence, complex analyticity, and polynomial-cleared complex Heun equation on the open disk.
* `Heun.heunOp`, `Heun.clearedHeunOp`, `Heun.heunG`, `Heun.contDiffOn_heunG_Iic`,
  `Heun.heunOp_heunG_eq_zero`, `Heun.clearedHeunOp_heunG_eq_zero`, `Heun.heunG_comm_alpha_beta`,
  `Heun.im_heunG_eq_zero_of_real`, `Heun.eq_heunG_of_heunOp_eq_zero`: global `C^∞` continuation on
  `(-∞, 0]` via two-parameter Dyson propagators, solving Heun's equation with symmetry, reality, and
  nonsingular Cauchy uniqueness.
* `Heun.heunG_neg_one_eq_linear_iff`, `Heun.heunG_zero_q_zero_alpha`,
  `Heun.heunG_degree_one_witness`, `Heun.heunOp_const_one_ne_zero`: algebraic characterization of
  degree-one polynomial solutions at `α = -1`, plus constant, linear, and non-solution witnesses.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, Ch. 1.
* NIST *Digital Library of Mathematical Functions*, Ch. 31 (Heun Functions), §§31.2–31.3.
* Mulyanto, Afif Jalu Pradipta, Ardian Nata Atmaja, Bobby Eka Gunara, *Heun Spectrum, Threshold
  Hierarchy, and One-Loop Quantum Mass of the Christ--Lee Kink*, arXiv:2609.27178 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

namespace Heun

/-! ### 1. Fuchsian Exponent Parameter and Non-Resonance -/

/-- The Fuchsian fourth-exponent parameter `η = α + β - γ - δ + 1` at `z = a`. -/
def eta (α β γ δ : ℂ) : ℂ := α + β - γ - δ + 1

/-- Definitional formula for `Heun.eta`. -/
theorem eta_def (α β γ δ : ℂ) : eta α β γ δ = α + β - γ - δ + 1 := by rfl

@[simp, grind =]
theorem eta_apply (α β γ δ : ℂ) : eta α β γ δ = α + β - γ - δ + 1 := by rfl

/-- Symmetry of `Heun.eta` under exchanging `α` and `β`. -/
theorem eta_comm_alpha_beta (α β γ δ : ℂ) : eta α β γ δ = eta β α γ δ := by
  simp only [eta_apply]; ring

/-- Real-valuedness of `Heun.eta` when `α + β`, `γ`, and `δ` have zero imaginary part. -/
theorem im_eta_eq_zero {α β γ δ : ℂ} (hsum : (α + β).im = 0) (hγ : γ.im = 0) (hδ : δ.im = 0) :
    (eta α β γ δ).im = 0 := by
  rw [eta_apply, Complex.add_im, Complex.sub_im, Complex.sub_im, hsum, hγ, hδ, Complex.one_im]; ring

/-- Non-resonance `∀ n : ℕ, γ + n ≠ 0` of the characteristic exponent parameter `γ` at `z = 0`. -/
def NonResonant (γ : ℂ) : Prop := ∀ n : ℕ, γ + (n : ℂ) ≠ 0

/-- Definitional unfolding of `Heun.NonResonant`. -/
theorem nonResonant_def (γ : ℂ) : NonResonant γ ↔ ∀ n : ℕ, γ + (n : ℂ) ≠ 0 := by rfl

@[simp, grind =]
theorem nonResonant_iff (γ : ℂ) : NonResonant γ ↔ ∀ n : ℕ, γ + (n : ℂ) ≠ 0 := by rfl

/-- If `γ` is non-resonant, then `γ ≠ 0`. -/
theorem NonResonant.ne_zero {γ : ℂ} (hγ : NonResonant γ) : γ ≠ 0 := by simpa using hγ 0

/-- If `γ` is non-resonant, then `(n : ℂ) + γ ≠ 0` for every `n : ℕ`. -/
theorem NonResonant.add_natCast_ne_zero {γ : ℂ} (hγ : NonResonant γ) (n : ℕ) :
    (n : ℂ) + γ ≠ 0 := by rw [add_comm]; exact hγ n

/-- Every `γ : ℂ` with `0 < γ.re` is non-resonant. -/
theorem NonResonant.of_re_pos {γ : ℂ} (h : 0 < γ.re) : NonResonant γ := fun n hn ↦ by
  have hre := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### 2. Three-Term Frobenius Coefficient Sequence -/

/-- Three-term Frobenius Taylor coefficient sequence `cₙ` at `z = 0` normalized by `c₀ = 1`. -/
def coeff (a q α β γ δ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => q / (a * γ)
  | n + 2 =>
    (((n + 1 : ℂ) * ((a + 1) * (n + γ) + a * δ + eta α β γ δ) + q) * coeff a q α β γ δ (n + 1) -
        (n + α) * (n + β) * coeff a q α β γ δ n) / (a * (n + 2 : ℂ) * (n + 1 + γ))

@[simp, grind =] theorem coeff_zero (a q α β γ δ : ℂ) : coeff a q α β γ δ 0 = 1 := by rfl

@[simp, grind =] theorem coeff_one (a q α β γ δ : ℂ) : coeff a q α β γ δ 1 = q / (a * γ) := by rfl

@[simp, grind =]
theorem coeff_add_two (a q α β γ δ : ℂ) (n : ℕ) :
    coeff a q α β γ δ (n + 2) =
      (((n + 1 : ℂ) * ((a + 1) * (n + γ) + a * δ + eta α β γ δ) + q) * coeff a q α β γ δ (n + 1) -
          (n + α) * (n + β) * coeff a q α β γ δ n) / (a * (n + 2 : ℂ) * (n + 1 + γ)) := by rfl

private lemma coeff_comm_pair (a q α β γ δ : ℂ) :
    ∀ n : ℕ, coeff a q α β γ δ n = coeff a q β α γ δ n ∧
      coeff a q α β γ δ (n + 1) = coeff a q β α γ δ (n + 1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := coeff_comm_pair a q α β γ δ n
    exact ⟨ih1, by rw [coeff_add_two, coeff_add_two, ih0, ih1, eta_comm_alpha_beta α β γ δ,
      mul_comm ((n : ℂ) + α) ((n : ℂ) + β)]⟩

/-- Symmetry of `Heun.coeff` under exchanging `α` and `β`. -/
theorem coeff_comm_alpha_beta (a q α β γ δ : ℂ) (n : ℕ) :
    coeff a q α β γ δ n = coeff a q β α γ δ n := (coeff_comm_pair a q α β γ δ n).1

private lemma conj_coeff_pair {a q α β γ δ : ℂ} (ha : starRingEnd ℂ a = a)
    (hq : starRingEnd ℂ q = q) (hγ : starRingEnd ℂ γ = γ) (hδ : starRingEnd ℂ δ = δ)
    (hsum : starRingEnd ℂ (α + β) = α + β) (hmul : starRingEnd ℂ (α * β) = α * β) :
    ∀ n : ℕ, starRingEnd ℂ (coeff a q α β γ δ n) = coeff a q α β γ δ n ∧
      starRingEnd ℂ (coeff a q α β γ δ (n + 1)) = coeff a q α β γ δ (n + 1)
  | 0 => by simp [ha, hq, hγ]
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := conj_coeff_pair ha hq hγ hδ hsum hmul n
    have heta : starRingEnd ℂ (eta α β γ δ) = eta α β γ δ := by
      rw [eta_apply, map_add, map_sub, map_sub, hsum, hγ, hδ, map_one]
    have hquad : starRingEnd ℂ (((n : ℂ) + α) * ((n : ℂ) + β)) = ((n : ℂ) + α) * ((n : ℂ) + β) := by
      rw [show ((n : ℂ) + α) * ((n : ℂ) + β) = (n : ℂ) ^ 2 + (α + β) * (n : ℂ) + α * β by ring,
        map_add, map_add, map_pow, map_mul, map_natCast, hsum, hmul]
    refine ⟨ih1, ?_⟩
    rw [coeff_add_two, map_div₀, map_sub, map_mul, map_mul, hquad, ih0, ih1]
    congr 1
    · congr 1; simp only [map_add, map_mul, map_one, map_natCast, ha, hq, hγ, hδ, heta]
    · simp only [map_mul, map_add, map_one, map_ofNat, map_natCast, ha, hγ]

/-- Conjugation invariance of `Heun.coeff` under real-symmetric parameters. -/
theorem conj_coeff_eq_self {a q α β γ δ : ℂ} (ha : a.im = 0) (hq : q.im = 0) (hγ : γ.im = 0)
    (hδ : δ.im = 0) (hsum : (α + β).im = 0) (hmul : (α * β).im = 0) (n : ℕ) :
    starRingEnd ℂ (coeff a q α β γ δ n) = coeff a q α β γ δ n :=
  (conj_coeff_pair (Complex.conj_eq_iff_im.mpr ha) (Complex.conj_eq_iff_im.mpr hq)
    (Complex.conj_eq_iff_im.mpr hγ) (Complex.conj_eq_iff_im.mpr hδ)
    (Complex.conj_eq_iff_im.mpr hsum) (Complex.conj_eq_iff_im.mpr hmul) n).1

/-- Real-valuedness of `Heun.coeff` when `a`, `q`, `γ`, `δ`, `α + β`, and `α * β` are real. -/
theorem im_coeff_eq_zero {a q α β γ δ : ℂ} (ha : a.im = 0) (hq : q.im = 0) (hγ : γ.im = 0)
    (hδ : δ.im = 0) (hsum : (α + β).im = 0) (hmul : (α * β).im = 0) (n : ℕ) :
    (coeff a q α β γ δ n).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_coeff_eq_self ha hq hγ hδ hsum hmul n)

/-! ### 3. Geometric Coefficient Bound, Analyticity, and Complex Heun Equation -/

private def shiftRatioBound (γ : ℂ) : ℝ :=
  2 + ∑ k ∈ Finset.range ⌈2 * ‖γ‖⌉₊, ((k : ℝ) + 1) / ‖((k : ℂ) + 1) + γ‖

private lemma two_le_shiftRatioBound (γ : ℂ) : 2 ≤ shiftRatioBound γ := by
  rw [shiftRatioBound]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range ⌈2 * ‖γ‖⌉₊) ↦
    div_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (norm_nonneg (((k : ℂ) + 1) + γ))]

private lemma div_norm_add_gamma_le (γ : ℂ) (n : ℕ) :
    ((n : ℝ) + 1) / ‖((n : ℂ) + 1) + γ‖ ≤ shiftRatioBound γ := by
  by_cases hn : n < ⌈2 * ‖γ‖⌉₊
  · have hle := Finset.single_le_sum (f := fun k : ℕ ↦ ((k : ℝ) + 1) / ‖((k : ℂ) + 1) + γ‖)
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr hn)
    rw [shiftRatioBound]; linarith
  · push Not at hn
    have hceil : 2 * ‖γ‖ ≤ (n : ℝ) := (Nat.ceil_le.mp hn).trans (by exact_mod_cast le_rfl)
    have htri : (n : ℝ) + 1 ≤ ‖((n : ℂ) + 1) + γ‖ + ‖γ‖ := by
      have h1 : (((n + 1 : ℕ) : ℝ) : ℂ) = (((n : ℂ) + 1) + γ) - γ := by push_cast; ring
      have h2 := norm_sub_le (((n : ℂ) + 1) + γ) γ
      rwa [← h1, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_add,
        Nat.cast_one] at h2
    have hpos : 0 < ‖((n : ℂ) + 1) + γ‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ((div_le_iff₀ hpos).mpr (by linarith)).trans (two_le_shiftRatioBound γ)

private def coeffGrowthBase (a q α β γ δ : ℂ) : ℝ :=
  1 + ‖q / (a * γ)‖ + shiftRatioBound γ / ‖a‖ *
    (‖a + 1‖ * (1 + ‖γ‖) + ‖a * δ + eta α β γ δ‖ + ‖q‖ + 1 + ‖α + β‖ + ‖α * β‖)

private lemma one_le_coeffGrowthBase (a q α β γ δ : ℂ) : 1 ≤ coeffGrowthBase a q α β γ δ := by
  have hsr : 0 ≤ shiftRatioBound γ := le_trans (by norm_num) (two_le_shiftRatioBound γ)
  have hterm : 0 ≤ shiftRatioBound γ / ‖a‖ *
      (‖a + 1‖ * (1 + ‖γ‖) + ‖a * δ + eta α β γ δ‖ + ‖q‖ + 1 + ‖α + β‖ + ‖α * β‖) := by positivity
  rw [coeffGrowthBase]; linarith [norm_nonneg (q / (a * γ))]

private lemma norm_coeff_le_pair (a q α β γ δ : ℂ) :
    ∀ n : ℕ, ‖coeff a q α β γ δ n‖ ≤ coeffGrowthBase a q α β γ δ ^ n ∧
      ‖coeff a q α β γ δ (n + 1)‖ ≤ coeffGrowthBase a q α β γ δ ^ (n + 1)
  | 0 => by
    refine ⟨by simp, ?_⟩
    have hsr : 0 ≤ shiftRatioBound γ := le_trans (by norm_num) (two_le_shiftRatioBound γ)
    have hterm : 0 ≤ shiftRatioBound γ / ‖a‖ *
        (‖a + 1‖ * (1 + ‖γ‖) + ‖a * δ + eta α β γ δ‖ + ‖q‖ + 1 + ‖α + β‖ + ‖α * β‖) := by positivity
    rw [coeff_one, pow_one, coeffGrowthBase]; linarith
  | n + 1 => by
    set K := coeffGrowthBase a q α β γ δ with hK_def
    have hK1 : 1 ≤ K := one_le_coeffGrowthBase a q α β γ δ
    obtain ⟨ih0, ih1⟩ := norm_coeff_le_pair a q α β γ δ n
    refine ⟨ih1, ?_⟩
    rw [coeff_add_two, norm_div]
    set D : ℂ := a * ((n : ℂ) + 2) * ((n : ℂ) + 1 + γ)
    by_cases hD : D = 0
    · rw [hD, norm_zero, div_zero]; positivity
    · have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr fun ha ↦ hD (by simp [D, ha])
      have hγ0 : 0 < ‖((n : ℂ) + 1) + γ‖ := norm_pos_iff.mpr fun hg ↦ hD (by simp [D, hg])
      set m : ℝ := (n : ℝ) + 1
      have hm1 : 1 ≤ m := by simp [m]
      have hn_le_K : ‖coeff a q α β γ δ n‖ ≤ K ^ (n + 1) :=
        ih0.trans (pow_le_pow_right₀ hK1 (Nat.le_succ n))
      have hnorm_m : ‖(n : ℂ) + 1‖ = m := by
        rw [show (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
      have hnorm_nγ : ‖(n : ℂ) + γ‖ ≤ m * (1 + ‖γ‖) := by
        have h := (norm_add_le (n : ℂ) γ).trans_eq (by rw [Complex.norm_natCast])
        nlinarith [norm_nonneg γ, show (n : ℝ) ≤ m by simp [m]]
      set C₁ : ℝ := ‖a + 1‖ * (1 + ‖γ‖) + ‖a * δ + eta α β γ δ‖ + ‖q‖
      have hA : ‖((n : ℂ) + 1) * ((a + 1) * ((n : ℂ) + γ) + a * δ + eta α β γ δ) + q‖ ≤
          m ^ 2 * C₁ := by
        rw [add_assoc ((a + 1) * ((n : ℂ) + γ)) (a * δ) (eta α β γ δ)]
        have h1 : ‖(a + 1) * ((n : ℂ) + γ) + (a * δ + eta α β γ δ)‖ ≤
            ‖a + 1‖ * (m * (1 + ‖γ‖)) + ‖a * δ + eta α β γ δ‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
        have h2 := (norm_add_le (((n : ℂ) + 1) * ((a + 1) * ((n : ℂ) + γ) +
          (a * δ + eta α β γ δ))) q).trans_eq (by rw [norm_mul, hnorm_m])
        have hm_h1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ m)
        have hm2 : m ≤ m ^ 2 := by nlinarith
        have h1m2 : 1 ≤ m ^ 2 := by nlinarith
        have had := mul_le_mul_of_nonneg_right hm2 (norm_nonneg (a * δ + eta α β γ δ))
        have hqm := mul_le_mul_of_nonneg_right h1m2 (norm_nonneg q)
        dsimp only [C₁]; linarith
      set C₂ : ℝ := 1 + ‖α + β‖ + ‖α * β‖
      have hB : ‖((n : ℂ) + α) * ((n : ℂ) + β)‖ ≤ m ^ 2 * C₂ := by
        rw [show ((n : ℂ) + α) * ((n : ℂ) + β) = (n : ℂ) ^ 2 + (α + β) * (n : ℂ) + α * β by ring]
        have h1 : ‖(n : ℂ) ^ 2 + (α + β) * (n : ℂ) + α * β‖ ≤
            (n : ℝ) ^ 2 + ‖α + β‖ * (n : ℝ) + ‖α * β‖ :=
          (norm_add_le _ _).trans (by
            gcongr; exact (norm_add_le _ _).trans_eq
              (by rw [norm_pow, norm_mul, Complex.norm_natCast]))
        dsimp only [C₂]
        nlinarith [norm_nonneg (α + β), norm_nonneg (α * β), Nat.cast_nonneg (α := ℝ) n,
          show (n : ℝ) ≤ m by simp [m], hm1]
      have hnum : ‖(((n : ℂ) + 1) * ((a + 1) * ((n : ℂ) + γ) + a * δ + eta α β γ δ) + q) *
            coeff a q α β γ δ (n + 1) - ((n : ℂ) + α) * ((n : ℂ) + β) * coeff a q α β γ δ n‖ ≤
          m ^ 2 * (C₁ + C₂) * K ^ (n + 1) := by
        calc ‖(((n : ℂ) + 1) * ((a + 1) * ((n : ℂ) + γ) + a * δ + eta α β γ δ) + q) *
                coeff a q α β γ δ (n + 1) - ((n : ℂ) + α) * ((n : ℂ) + β) * coeff a q α β γ δ n‖
            ≤ ‖((n : ℂ) + 1) * ((a + 1) * ((n : ℂ) + γ) + a * δ + eta α β γ δ) + q‖ *
                ‖coeff a q α β γ δ (n + 1)‖ +
                ‖((n : ℂ) + α) * ((n : ℂ) + β)‖ * ‖coeff a q α β γ δ n‖ :=
              (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
          _ ≤ (m ^ 2 * C₁) * K ^ (n + 1) + (m ^ 2 * C₂) * K ^ (n + 1) := by gcongr
          _ = m ^ 2 * (C₁ + C₂) * K ^ (n + 1) := by ring
      have hD_lo : ‖a‖ * m * ‖((n : ℂ) + 1) + γ‖ ≤ ‖D‖ := by
        have hn2 : m ≤ ‖(n : ℂ) + 2‖ := by
          rw [show (n : ℂ) + 2 = (((n + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_add]; simp [m]
        dsimp only [D]; rw [norm_mul, norm_mul]; gcongr
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hD_lo)]
      have hm_le : m ≤ shiftRatioBound γ * ‖((n : ℂ) + 1) + γ‖ :=
        (div_le_iff₀ hγ0).mp (div_norm_add_gamma_le γ n)
      have hK_step : shiftRatioBound γ * (C₁ + C₂) ≤ K * ‖a‖ := by
        have hle : shiftRatioBound γ / ‖a‖ * (C₁ + C₂) ≤ K := by
          rw [hK_def, coeffGrowthBase]; dsimp only [C₁, C₂]; linarith [norm_nonneg (q / (a * γ))]
        have := mul_le_mul_of_nonneg_right hle ha0.le
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ ha0.ne'] at this
      have hstep2 : (C₁ + C₂) * m ≤ K * ‖a‖ * ‖((n : ℂ) + 1) + γ‖ := by
        have hC_nn : 0 ≤ C₁ + C₂ := by dsimp only [C₁, C₂]; positivity
        calc (C₁ + C₂) * m ≤ (C₁ + C₂) * (shiftRatioBound γ * ‖((n : ℂ) + 1) + γ‖) :=
              mul_le_mul_of_nonneg_left hm_le hC_nn
          _ = (shiftRatioBound γ * (C₁ + C₂)) * ‖((n : ℂ) + 1) + γ‖ := by ring
          _ ≤ (K * ‖a‖) * ‖((n : ℂ) + 1) + γ‖ := mul_le_mul_of_nonneg_right hK_step hγ0.le
          _ = K * ‖a‖ * ‖((n : ℂ) + 1) + γ‖ := by ring
      calc _ ≤ m * ((C₁ + C₂) * m) * K ^ (n + 1) := by linarith
        _ ≤ m * (K * ‖a‖ * ‖((n : ℂ) + 1) + γ‖) * K ^ (n + 1) := by gcongr
        _ = K ^ (n + 1 + 1) * (‖a‖ * m * ‖((n : ℂ) + 1) + γ‖) := by rw [pow_succ]; ring
        _ ≤ K ^ (n + 1 + 1) * ‖D‖ := by gcongr

/-- Explicit positive local radius of convergence `R > 0` at `z = 0`, symmetric in `(α, β)`. -/
def localRadius (a q α β γ δ : ℂ) : ℝ := (coeffGrowthBase a q α β γ δ)⁻¹

/-- `Heun.localRadius` is strictly positive for all complex parameters. -/
theorem localRadius_pos (a q α β γ δ : ℂ) : 0 < localRadius a q α β γ δ :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_coeffGrowthBase a q α β γ δ))

/-- `Heun.localRadius` is bounded above by `1`. -/
theorem localRadius_le_one (a q α β γ δ : ℂ) : localRadius a q α β γ δ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_coeffGrowthBase a q α β γ δ)

/-- Symmetry of `Heun.localRadius` under exchanging `α` and `β`. -/
theorem localRadius_comm_alpha_beta (a q α β γ δ : ℂ) :
    localRadius a q α β γ δ = localRadius a q β α γ δ := by
  simp only [localRadius, coeffGrowthBase, eta_comm_alpha_beta α β γ δ, add_comm α β, mul_comm α β]

/-- Geometric bound `‖coeff a q α β γ δ n‖ ≤ (localRadius a q α β γ δ)⁻¹ ^ n` for all `n : ℕ`. -/
theorem norm_coeff_le_inv_localRadius_pow (a q α β γ δ : ℂ) (n : ℕ) :
    ‖coeff a q α β γ δ n‖ ≤ (localRadius a q α β γ δ)⁻¹ ^ n := by
  rw [localRadius, inv_inv]; exact (norm_coeff_le_pair a q α β γ δ n).1

/-- The local Frobenius power series `∑' n, coeff a q α β γ δ n * z ^ n` around `z = 0`. -/
def localSeries (a q α β γ δ : ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, coeff a q α β γ δ n * z ^ n

/-- Definitional unfolding of `Heun.localSeries`. -/
theorem localSeries_def (a q α β γ δ : ℂ) (z : ℂ) :
    localSeries a q α β γ δ z = ∑' n : ℕ, coeff a q α β γ δ n * z ^ n := by rfl

@[simp]
theorem localSeries_zero (a q α β γ δ : ℂ) : localSeries a q α β γ δ 0 = 1 := by
  rw [localSeries_def, tsum_eq_single 0]; · simp
  intro n hn; simp [zero_pow hn]

/-- Symmetry of `Heun.localSeries` under exchanging `α` and `β`. -/
theorem localSeries_comm_alpha_beta (a q α β γ δ z : ℂ) :
    localSeries a q α β γ δ z = localSeries a q β α γ δ z := by
  simp only [localSeries_def, coeff_comm_alpha_beta a q α β γ δ]

/-- Absolute summability of the Frobenius series on `Metric.ball 0 (localRadius a q α β γ δ)`. -/
theorem summable_coeff_mul_pow {a q α β γ δ z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (localRadius a q α β γ δ)) :
    Summable (fun n : ℕ ↦ coeff a q α β γ δ n * z ^ n) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hR := localRadius_pos a q α β γ δ
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr hz)) fun n ↦ ?_
  rw [norm_mul, norm_pow, div_pow, div_eq_inv_mul, ← inv_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_le_inv_localRadius_pow a q α β γ δ n) (by positivity)

/-- `Heun.localSeries` has formal power series `ofScalars ℂ (coeff ...)` on the local disk. -/
theorem hasFPowerSeriesOnBall_localSeries (a q α β γ δ : ℂ) :
    HasFPowerSeriesOnBall (localSeries a q α β γ δ)
      (FormalMultilinearSeries.ofScalars ℂ (coeff a q α β γ δ)) 0
      (ENNReal.ofReal (localRadius a q α β γ δ)) := by
  have hR := localRadius_pos a q α β γ δ
  let r : ℝ≥0 := ⟨localRadius a q α β γ δ, hR.le⟩
  have hle : ENNReal.ofReal (localRadius a q α β γ δ) ≤
      (FormalMultilinearSeries.ofScalars ℂ (coeff a q α β γ δ)).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    change ‖coeff a q α β γ δ n‖ * localRadius a q α β γ δ ^ n ≤ 1
    calc ‖coeff a q α β γ δ n‖ * localRadius a q α β γ δ ^ n
        ≤ (localRadius a q α β γ δ)⁻¹ ^ n * localRadius a q α β γ δ ^ n := by
          gcongr; exact norm_coeff_le_inv_localRadius_pow a q α β γ δ n
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR.ne', one_pow]
  have hpos : 0 < ENNReal.ofReal (localRadius a q α β γ δ) := ENNReal.ofReal_pos.mpr hR
  have hbase := ((FormalMultilinearSeries.ofScalars ℂ (coeff a q α β γ δ)).hasFPowerSeriesOnBall
    (lt_of_lt_of_le hpos hle)).mono hpos hle
  have hfun : (FormalMultilinearSeries.ofScalars ℂ (coeff a q α β γ δ)).sum =
      localSeries a q α β γ δ := by
    ext z; exact tsum_congr fun n ↦ by simp [FormalMultilinearSeries.ofScalars, mul_comm]
  rwa [hfun] at hbase

/-- `Heun.localSeries` is complex analytic on `Metric.ball 0 (localRadius a q α β γ δ)`. -/
theorem analyticOnNhd_localSeries (a q α β γ δ : ℂ) :
    AnalyticOnNhd ℂ (localSeries a q α β γ δ) (Metric.ball 0 (localRadius a q α β γ δ)) :=
  fun z hz ↦ (hasFPowerSeriesOnBall_localSeries a q α β γ δ).analyticOnNhd z <| by
    rw [Metric.mem_eball, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (localRadius_pos a q α β γ δ)).mpr hz

private lemma hasDerivAt_series_of_linear_exp_bound {b : ℕ → ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖b n‖ ≤ C * ((n : ℝ) + 1) * R⁻¹ ^ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * b (m + 1) * z ^ m) ∧
      HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, b n * w ^ n)
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * b (m + 1) * z ^ m) z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  set ρ : ℝ := (‖z‖ + R) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
  have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
  set q : ℝ := R⁻¹ * ρ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]; dsimp [q]; rw [inv_mul_lt_iff₀ hR, mul_one]; dsimp [ρ]; linarith
  have hquad : Summable (fun m : ℕ ↦ ((m : ℝ) + 2) ^ 2 * q ^ m) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hq1
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq1).mul_left 4
    have h0 :=
      (summable_geometric_of_lt_one hq0 (by rwa [Real.norm_of_nonneg hq0] at hq1)).mul_left 4
    exact ((h2.add h1).add h0).congr fun m ↦ by ring
  let g : ℕ → ℂ → ℂ := fun n w ↦ b n * w ^ n
  let g' : ℕ → ℂ → ℂ := fun | 0, _ => 0 | m + 1, w => ((m + 1 : ℕ) : ℂ) * b (m + 1) * w ^ m
  let u : ℕ → ℝ := fun | 0 => 0 | m + 1 => C * R⁻¹ * (((m : ℝ) + 2) ^ 2 * q ^ m)
  have hu : Summable u := (summable_nat_add_iff 1).mp (hquad.mul_left (C * R⁻¹))
  have hg_deriv : ∀ n w, w ∈ Metric.ball (0 : ℂ) ρ → HasDerivAt (g n) (g' n w) w := fun n w _ ↦ by
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const w (b 0)
    | succ m =>
      simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_pow (m + 1) w).const_mul (b (m + 1))
  have hg_bound : ∀ n w, w ∈ Metric.ball (0 : ℂ) ρ → ‖g' n w‖ ≤ u n := fun n w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    cases n with
    | zero => simp [g', u]
    | succ m =>
      dsimp only [g', u]; rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hbm := hb (m + 1)
      rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring] at hbm
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by push_cast; linarith
      have hw_pow : ‖w‖ ^ m ≤ ρ ^ m := pow_le_pow_left₀ (norm_nonneg w) hw.le m
      calc ((m + 1 : ℕ) : ℝ) * ‖b (m + 1)‖ * ‖w‖ ^ m
          ≤ ((m : ℝ) + 2) * (C * ((m : ℝ) + 2) * R⁻¹ ^ (m + 1)) * ρ ^ m := by gcongr
        _ = C * R⁻¹ * (((m : ℝ) + 2) ^ 2 * q ^ m) := by dsimp [q]; rw [pow_succ, mul_pow]; ring
  have hg0 : Summable (fun n ↦ g n 0) := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn; simp [g, zero_pow hn]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected hg_deriv hg_bound (Metric.mem_ball_self hρ_pos) hg0 hzρ
  have hsum_g' : Summable (fun n ↦ g' n z) := Summable.of_norm_bounded hu fun n ↦ hg_bound n z hzρ
  have htsum_eq : (∑' n : ℕ, g' n z) = ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * b (m + 1) * z ^ m := by
    rw [hsum_g'.tsum_eq_zero_add, show g' 0 z = 0 from rfl, zero_add]
  exact ⟨(summable_nat_add_iff 1).mpr hsum_g', htsum_eq ▸ hd⟩

private lemma localSeries_deriv_series {a q α β γ δ z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (localRadius a q α β γ δ)) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * coeff a q α β γ δ (m + 1) * z ^ m) ∧
      HasDerivAt (localSeries a q α β γ δ)
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * coeff a q α β γ δ (m + 1) * z ^ m) z := by
  have hR := localRadius_pos a q α β γ δ
  refine hasDerivAt_series_of_linear_exp_bound hR zero_le_one (fun n ↦ ?_) hz
  calc ‖coeff a q α β γ δ n‖
      ≤ 1 * (localRadius a q α β γ δ)⁻¹ ^ n := by
        simpa using norm_coeff_le_inv_localRadius_pow a q α β γ δ n
    _ ≤ 1 * ((n : ℝ) + 1) * (localRadius a q α β γ δ)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private lemma localSeries_deriv2_series {a q α β γ δ z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (localRadius a q α β γ δ)) :
    Summable (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * coeff a q α β γ δ (m + 2) * z ^ m) ∧
      HasDerivAt (deriv (localSeries a q α β γ δ))
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          coeff a q α β γ δ (m + 2) * z ^ m) z := by
  set R := localRadius a q α β γ δ
  have hR : 0 < R := localRadius_pos a q α β γ δ
  let b₁ : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) * coeff a q α β γ δ (m + 1)
  have hb₁ : ∀ m : ℕ, ‖b₁ m‖ ≤ R⁻¹ * ((m : ℝ) + 1) * R⁻¹ ^ m := fun m ↦ by
    dsimp [b₁]; rw [norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    calc ((m : ℝ) + 1) * ‖coeff a q α β γ δ (m + 1)‖
        ≤ ((m : ℝ) + 1) * R⁻¹ ^ (m + 1) := by
          gcongr; exact norm_coeff_le_inv_localRadius_pow a q α β γ δ (m + 1)
      _ = R⁻¹ * ((m : ℝ) + 1) * R⁻¹ ^ m := by rw [pow_succ]; ring
  obtain ⟨hsum, hd⟩ := hasDerivAt_series_of_linear_exp_bound hR (by positivity) hb₁ hz
  have hev : deriv (localSeries a q α β γ δ) =ᶠ[𝓝 z] fun w : ℂ ↦ ∑' m : ℕ, b₁ m * w ^ m := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (localSeries_deriv_series hw).2.deriv
  exact ⟨hsum.congr fun m ↦ by dsimp [b₁]; ring,
    (hd.congr_of_eventuallyEq hev).congr_deriv (tsum_congr fun m ↦ by dsimp [b₁]; ring)⟩

/-- At `z = 0`, `Heun.localSeries a q α β γ δ` has complex derivative `q / (a * γ)`. -/
theorem hasDerivAt_localSeries_zero (a q α β γ δ : ℂ) :
    HasDerivAt (localSeries a q α β γ δ) (q / (a * γ)) 0 := by
  refine (localSeries_deriv_series (Metric.mem_ball_self (localRadius_pos a q α β γ δ))).2
    |>.congr_deriv ?_
  rw [tsum_eq_single 0]; · simp
  intro m hm; simp [zero_pow hm]

@[simp]
theorem deriv_localSeries_zero (a q α β γ δ : ℂ) :
    deriv (localSeries a q α β γ δ) 0 = q / (a * γ) :=
  (hasDerivAt_localSeries_zero a q α β γ δ).deriv

/-- Second complex derivative of `Heun.localSeries` at `z = 0`. -/
theorem deriv_deriv_localSeries_zero (a q α β γ δ : ℂ) :
    deriv (deriv (localSeries a q α β γ δ)) 0 = 2 * coeff a q α β γ δ 2 := by
  rw [(localSeries_deriv2_series (Metric.mem_ball_self (localRadius_pos a q α β γ δ))).2.deriv,
    tsum_eq_single 0]; · simp
  intro m hm; simp [zero_pow hm]

private def shiftZero (u : ℕ → ℂ) : ℕ → ℂ | 0 => 0 | m + 1 => u m

private lemma hasSum_shiftZero_mul {v : ℕ → ℂ} {s : ℂ} (hv : HasSum v s) (z : ℂ) :
    HasSum (shiftZero fun n ↦ z * v n) (z * s) := by
  rw [← hasSum_nat_add_iff' 1]; simpa [shiftZero] using hv.mul_left z

/-- **Local Frobenius differential equation.** When `a ≠ 0` and `NonResonant γ`,
`Heun.localSeries` solves the polynomial-cleared complex Heun equation on its local disk. -/
theorem localSeries_cleared_ode {a q α β γ δ z : ℂ} (ha : a ≠ 0) (hγ : NonResonant γ)
    (hz : z ∈ Metric.ball (0 : ℂ) (localRadius a q α β γ δ)) :
    z * (z - 1) * (z - a) * deriv (deriv (localSeries a q α β γ δ)) z +
      (γ * (z - 1) * (z - a) + δ * z * (z - a) + eta α β γ δ * z * (z - 1)) *
        deriv (localSeries a q α β γ δ) z +
      (α * β * z - q) * localSeries a q α β γ δ z = 0 := by
  set c := coeff a q α β γ δ
  set Y := localSeries a q α β γ δ
  have h0 : HasSum (fun m : ℕ ↦ c m * z ^ m) (Y z) := (summable_coeff_mul_pow hz).hasSum
  have h0_1 := hasSum_shiftZero_mul h0 z
  obtain ⟨hsum1, hd1⟩ := localSeries_deriv_series hz
  have h1 : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * c (m + 1) * z ^ m) (deriv Y z) :=
    hd1.deriv ▸ hsum1.hasSum
  have h1_1 : HasSum (fun m : ℕ ↦ (m : ℂ) * c m * z ^ m) (z * deriv Y z) :=
    (hasSum_shiftZero_mul h1 z).congr_fun fun m ↦ by
      cases m with
      | zero => simp [shiftZero]
      | succ k => dsimp [shiftZero]; rw [pow_succ]; ring
  have h1_2 : HasSum (shiftZero fun n ↦ z * ((n : ℂ) * c n * z ^ n)) (z ^ 2 * deriv Y z) := by
    rw [sq, mul_assoc]; exact hasSum_shiftZero_mul h1_1 z
  obtain ⟨hsum2, hd2⟩ := localSeries_deriv2_series hz
  have h2 : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * c (m + 2) * z ^ m)
      (deriv (deriv Y) z) := hd2.deriv ▸ hsum2.hasSum
  have h2_1 := hasSum_shiftZero_mul h2 z
  have h2_2 : HasSum (fun m : ℕ ↦ ((m : ℂ) - 1) * (m : ℂ) * c m * z ^ m)
      (z ^ 2 * deriv (deriv Y) z) := by
    refine (by rw [sq, mul_assoc]; exact hasSum_shiftZero_mul h2_1 z : HasSum _ _).congr_fun ?_
    intro m; rcases m with _ | _ | k
    · simp [shiftZero]
    · simp [shiftZero]
    · dsimp [shiftZero]; push_cast; rw [pow_succ, pow_succ]; ring
  have h2_3 : HasSum (shiftZero fun n ↦ z * (((n : ℂ) - 1) * (n : ℂ) * c n * z ^ n))
      (z ^ 3 * deriv (deriv Y) z) := by
    rw [show z ^ 3 = z * z ^ 2 by ring, mul_assoc]; exact hasSum_shiftZero_mul h2_2 z
  set A₁ : ℂ := -((a + 1) * γ + a * δ + eta α β γ δ)
  have hcomb := ((((((h2_3.add (h2_2.mul_left (-(a + 1)))).add (h2_1.mul_left a)).add
    (h1.mul_left (a * γ))).add (h1_1.mul_left A₁)).add
    (h1_2.mul_left (α + β + 1))).add (h0.mul_left (-q))).add (h0_1.mul_left (α * β))
  have hval : z ^ 3 * deriv (deriv Y) z + -(a + 1) * (z ^ 2 * deriv (deriv Y) z) +
      a * (z * deriv (deriv Y) z) + a * γ * deriv Y z + A₁ * (z * deriv Y z) +
      (α + β + 1) * (z ^ 2 * deriv Y z) + -q * Y z + α * β * (z * Y z) = 0 := by
    refine hcomb.unique (hasSum_zero.congr_fun fun m ↦ ?_)
    cases m with
    | zero =>
      have hc0 : c 0 = 1 := rfl
      have hc1 : c 1 = q / (a * γ) := rfl
      simp only [shiftZero, pow_zero, mul_one, mul_zero, add_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, one_mul, hc0, hc1]
      have hγ0 : γ ≠ 0 := hγ.ne_zero
      field_simp [ha, hγ0]; ring
    | succ n =>
      dsimp only [shiftZero]
      have hden : a * ((n : ℂ) + 2) * ((n : ℂ) + 1 + γ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha (by exact_mod_cast Nat.succ_ne_zero (n + 1)))
          (by simpa [add_assoc, add_comm] using hγ (n + 1))
      have hrec : a * ((n : ℂ) + 2) * ((n : ℂ) + 1 + γ) * c (n + 2) =
          (((n : ℂ) + 1) * ((a + 1) * ((n : ℂ) + γ) + a * δ + eta α β γ δ) + q) * c (n + 1) -
            ((n : ℂ) + α) * ((n : ℂ) + β) * c n := by
        have h := coeff_add_two a q α β γ δ n
        change c (n + 2) = _ / (a * ((n : ℂ) + 2) * ((n : ℂ) + 1 + γ)) at h
        rw [h, mul_div_cancel₀ _ hden]
      push_cast; dsimp only [A₁]; simp only [eta_apply] at hrec ⊢
      linear_combination z * z ^ n * hrec
  calc z * (z - 1) * (z - a) * deriv (deriv Y) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + eta α β γ δ * z * (z - 1)) * deriv Y z +
        (α * β * z - q) * Y z
      = z ^ 3 * deriv (deriv Y) z + -(a + 1) * (z ^ 2 * deriv (deriv Y) z) +
          a * (z * deriv (deriv Y) z) + a * γ * deriv Y z + A₁ * (z * deriv Y z) +
          (α + β + 1) * (z ^ 2 * deriv Y z) + -q * Y z + α * β * (z * Y z) := by
            dsimp only [A₁]; simp only [eta_apply]; ring
    _ = 0 := hval

/-! ### 4. Real-Ray Heun Operators, Dyson Propagator Continuation, and Global Smooth Solution -/

/-- The rational second-order Heun differential operator acting on `Y : ℝ → ℂ` at `z : ℝ`. -/
def heunOp (a q α β γ δ : ℂ) (Y : ℝ → ℂ) (z : ℝ) : ℂ :=
  deriv (deriv Y) z + (γ / (z : ℂ) + δ / ((z : ℂ) - 1) + eta α β γ δ / ((z : ℂ) - a)) * deriv Y z +
    (α * β * (z : ℂ) - q) / ((z : ℂ) * ((z : ℂ) - 1) * ((z : ℂ) - a)) * Y z

/-- Definitional formula for `Heun.heunOp`. -/
theorem heunOp_def (a q α β γ δ : ℂ) (Y : ℝ → ℂ) (z : ℝ) :
    heunOp a q α β γ δ Y z = deriv (deriv Y) z +
      (γ / (z : ℂ) + δ / ((z : ℂ) - 1) + eta α β γ δ / ((z : ℂ) - a)) * deriv Y z +
      (α * β * (z : ℂ) - q) / ((z : ℂ) * ((z : ℂ) - 1) * ((z : ℂ) - a)) * Y z := by rfl

@[simp, grind =]
theorem heunOp_apply (a q α β γ δ : ℂ) (Y : ℝ → ℂ) (z : ℝ) :
    heunOp a q α β γ δ Y z = deriv (deriv Y) z +
      (γ / (z : ℂ) + δ / ((z : ℂ) - 1) + eta α β γ δ / ((z : ℂ) - a)) * deriv Y z +
      (α * β * (z : ℂ) - q) / ((z : ℂ) * ((z : ℂ) - 1) * ((z : ℂ) - a)) * Y z := by rfl

/-- The polynomial-cleared Heun differential operator acting on `Y : ℝ → ℂ` at `z : ℝ`. -/
def clearedHeunOp (a q α β γ δ : ℂ) (Y : ℝ → ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) * ((z : ℂ) - 1) * ((z : ℂ) - a) * deriv (deriv Y) z +
    (γ * ((z : ℂ) - 1) * ((z : ℂ) - a) + δ * (z : ℂ) * ((z : ℂ) - a) +
      eta α β γ δ * (z : ℂ) * ((z : ℂ) - 1)) * deriv Y z + (α * β * (z : ℂ) - q) * Y z

/-- Definitional formula for `Heun.clearedHeunOp`. -/
theorem clearedHeunOp_def (a q α β γ δ : ℂ) (Y : ℝ → ℂ) (z : ℝ) :
    clearedHeunOp a q α β γ δ Y z =
      (z : ℂ) * ((z : ℂ) - 1) * ((z : ℂ) - a) * deriv (deriv Y) z +
        (γ * ((z : ℂ) - 1) * ((z : ℂ) - a) + δ * (z : ℂ) * ((z : ℂ) - a) +
          eta α β γ δ * (z : ℂ) * ((z : ℂ) - 1)) * deriv Y z +
        (α * β * (z : ℂ) - q) * Y z := by rfl

@[simp, grind =]
theorem clearedHeunOp_apply (a q α β γ δ : ℂ) (Y : ℝ → ℂ) (z : ℝ) :
    clearedHeunOp a q α β γ δ Y z =
      (z : ℂ) * ((z : ℂ) - 1) * ((z : ℂ) - a) * deriv (deriv Y) z +
        (γ * ((z : ℂ) - 1) * ((z : ℂ) - a) + δ * (z : ℂ) * ((z : ℂ) - a) +
          eta α β γ δ * (z : ℂ) * ((z : ℂ) - 1)) * deriv Y z +
        (α * β * (z : ℂ) - q) * Y z := by rfl

/-- Away from `0`, `1`, and `a`, `Heun.clearedHeunOp` equals `z (z - 1) (z - a) * Heun.heunOp`. -/
theorem clearedHeunOp_eq_mul_heunOp {a q α β γ δ : ℂ} (Y : ℝ → ℂ) {z : ℝ}
    (hz0 : (z : ℂ) ≠ 0) (hz1 : (z : ℂ) - 1 ≠ 0) (hza : (z : ℂ) - a ≠ 0) :
    clearedHeunOp a q α β γ δ Y z =
      (z : ℂ) * ((z : ℂ) - 1) * ((z : ℂ) - a) * heunOp a q α β γ δ Y z := by
  simp only [clearedHeunOp_apply, heunOp_apply]; field_simp [hz0, hz1, hza]

/-- Negative-ray admissibility: `a ∉ (-∞, 0]` and `NonResonant γ`. -/
def ValidNegRay (a γ : ℂ) : Prop := (∀ t : ℝ, t ≤ 0 → (t : ℂ) ≠ a) ∧ NonResonant γ

/-- Definitional unfolding of `Heun.ValidNegRay`. -/
theorem validNegRay_def (a γ : ℂ) :
    ValidNegRay a γ ↔ (∀ t : ℝ, t ≤ 0 → (t : ℂ) ≠ a) ∧ NonResonant γ := by rfl

@[simp, grind =]
theorem validNegRay_iff (a γ : ℂ) :
    ValidNegRay a γ ↔ (∀ t : ℝ, t ≤ 0 → (t : ℂ) ≠ a) ∧ NonResonant γ := by rfl

/-- Under `ValidNegRay a γ`, `a ≠ 0`. -/
theorem ValidNegRay.a_ne_zero {a γ : ℂ} (h : ValidNegRay a γ) : a ≠ 0 :=
  fun ha ↦ h.1 0 le_rfl (by simp [ha])

/-- Under `ValidNegRay a γ`, `γ` is non-resonant. -/
theorem ValidNegRay.nonResonant {a γ : ℂ} (h : ValidNegRay a γ) : NonResonant γ := h.2

/-- Under `ValidNegRay a γ`, `(t : ℂ) ≠ a` for every `t ≤ 0`. -/
theorem ValidNegRay.ofReal_ne {a γ : ℂ} (h : ValidNegRay a γ) {t : ℝ} (ht : t ≤ 0) :
    (t : ℂ) ≠ a := h.1 t ht

/-- If `0 < a.re` and `0 < γ.re`, then `ValidNegRay a γ` holds. -/
theorem ValidNegRay.of_re_pos {a γ : ℂ} (ha : 0 < a.re) (hγ : 0 < γ.re) : ValidNegRay a γ :=
  ⟨fun t ht heq ↦ by linarith [show t = a.re by simpa using congrArg Complex.re heq],
    NonResonant.of_re_pos hγ⟩

/-- If `a.im ≠ 0` and `NonResonant γ`, then `ValidNegRay a γ` holds. -/
theorem ValidNegRay.of_im_ne_zero {a γ : ℂ} (ha : a.im ≠ 0) (hγ : NonResonant γ) :
    ValidNegRay a γ :=
  ⟨fun t _ heq ↦ ha (by simpa using (congrArg Complex.im heq).symm), hγ⟩

private def driftCoeff (a α β γ δ : ℂ) (t : ℝ) : ℂ :=
  γ / (t : ℂ) + δ / ((t : ℂ) - 1) + eta α β γ δ / ((t : ℂ) - a)

private def potCoeff (a q α β : ℂ) (t : ℝ) : ℂ :=
  (α * β * (t : ℂ) - q) / ((t : ℂ) * ((t : ℂ) - 1) * ((t : ℂ) - a))

private def mulICLM : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private def companionCLM (p₀ q₀ : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  let inl := ContinuousLinearMap.inl ℝ ℂ ℂ; let inr := ContinuousLinearMap.inr ℝ ℂ ℂ
  let fst := ContinuousLinearMap.fst ℝ ℂ ℂ; let snd := ContinuousLinearMap.snd ℝ ℂ ℂ
  inl.comp snd - q₀.re • (inr.comp fst) - q₀.im • (inr.comp (mulICLM.comp fst)) -
    p₀.re • (inr.comp snd) - p₀.im • (inr.comp (mulICLM.comp snd))

private lemma companionCLM_apply (p₀ q₀ : ℂ) (x : ℂ × ℂ) :
    companionCLM p₀ q₀ x = (x.2, -q₀ * x.1 - p₀ * x.2) := by
  ext <;> simp only [companionCLM, mulICLM, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul]
  · ring
  · linear_combination -x.1 * Complex.re_add_im q₀ - x.2 * Complex.re_add_im p₀

private def clampedGen (a q α β γ δ : ℂ) (B : ℝ) (z : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  companionCLM (driftCoeff a α β γ δ (min z B)) (potCoeff a q α β (min z B))

private lemma ofReal_factors_ne_zero {a γ : ℂ} (hray : ValidNegRay a γ) {t : ℝ} (ht : t < 0) :
    (t : ℂ) ≠ 0 ∧ (t : ℂ) - 1 ≠ 0 ∧ (t : ℂ) - a ≠ 0 :=
  ⟨Complex.ofReal_ne_zero.mpr ht.ne,
    fun h1 ↦ by linarith [show t = 1 by simpa using congrArg Complex.re (sub_eq_zero.mp h1)],
    sub_ne_zero.mpr (hray.ofReal_ne ht.le)⟩

private lemma continuous_clampedGen {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {B : ℝ}
    (hB : B < 0) : Continuous (clampedGen a q α β γ δ B) := by
  have hmin (z : ℝ) : min z B < 0 := lt_of_le_of_lt (min_le_right z B) hB
  have hP : Continuous (fun z : ℝ ↦ driftCoeff a α β γ δ (min z B)) :=
    ((continuous_const.div (by fun_prop) fun z ↦ (ofReal_factors_ne_zero hray (hmin z)).1).add
      (continuous_const.div (by fun_prop) fun z ↦ (ofReal_factors_ne_zero hray (hmin z)).2.1)).add
      (continuous_const.div (by fun_prop) fun z ↦ (ofReal_factors_ne_zero hray (hmin z)).2.2)
  have hQ : Continuous (fun z : ℝ ↦ potCoeff a q α β (min z B)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by
      obtain ⟨h1, h2, h3⟩ := ofReal_factors_ne_zero hray (hmin z)
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
  change Continuous fun z ↦
    companionCLM (driftCoeff a α β γ δ (min z B)) (potCoeff a q α β (min z B))
  dsimp only [companionCLM]; fun_prop

private lemma contDiffOn_clampedGen_Iio {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {B : ℝ}
    (hB : B < 0) : ContDiffOn ℝ ∞ (clampedGen a q α β γ δ B) (Iio B) := by
  let S : Set ℂ := {w : ℂ | w ≠ 0 ∧ w - 1 ≠ 0 ∧ w - a ≠ 0}
  have hid : ContDiffOn ℂ ∞ (fun w : ℂ ↦ w) S := contDiffOn_id
  have hPC : ContDiffOn ℂ ∞ (fun w : ℂ ↦ γ / w + δ / (w - 1) + eta α β γ δ / (w - a)) S :=
    ((contDiffOn_const.div hid fun _ hw ↦ hw.1).add
      (contDiffOn_const.div (hid.sub contDiffOn_const) fun _ hw ↦ hw.2.1)).add
      (contDiffOn_const.div (hid.sub contDiffOn_const) fun _ hw ↦ hw.2.2)
  have hQC : ContDiffOn ℂ ∞ (fun w : ℂ ↦ (α * β * w - q) / (w * (w - 1) * (w - a))) S :=
    ContDiffOn.div ((contDiffOn_const.mul hid).sub contDiffOn_const)
      ((hid.mul (hid.sub contDiffOn_const)).mul (hid.sub contDiffOn_const))
      fun _ hw ↦ mul_ne_zero (mul_ne_zero hw.1 hw.2.1) hw.2.2
  have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ)) (Iio B) S :=
    fun _ ht ↦ ofReal_factors_ne_zero hray (ht.trans hB)
  have hP : ContDiffOn ℝ ∞ (driftCoeff a α β γ δ) (Iio B) :=
    (hPC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn hmaps
  have hQ : ContDiffOn ℝ ∞ (potCoeff a q α β) (Iio B) :=
    (hQC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn hmaps
  have hre : ContDiff ℝ ∞ Complex.reCLM := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.imCLM := Complex.imCLM.contDiff
  have hbase : ContDiffOn ℝ ∞
      (fun t : ℝ ↦ companionCLM (driftCoeff a α β γ δ t) (potCoeff a q α β t)) (Iio B) := by
    dsimp only [companionCLM]
    exact ((((contDiffOn_const.sub ((hre.comp_contDiffOn hQ).smul contDiffOn_const)).sub
      ((him.comp_contDiffOn hQ).smul contDiffOn_const)).sub
      ((hre.comp_contDiffOn hP).smul contDiffOn_const)).sub
      ((him.comp_contDiffOn hP).smul contDiffOn_const))
  exact hbase.congr fun z hz ↦ by dsimp [clampedGen]; rw [min_eq_left (le_of_lt hz)]

private lemma eq_linearPropagator_apply_on_preconnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℝ → E →L[ℝ] E} (hM : Continuous M) {s : Set ℝ} (hs : IsPreconnected s)
    {u : ℝ → E} (hu : ∀ t ∈ s, HasDerivWithinAt u (M t (u t)) s t)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    u t = TauCeti.linearPropagator M t t₀ (u t₀) := by
  have hd : ∀ τ ∈ s, HasDerivWithinAt (fun σ ↦ TauCeti.dysonSeries (-M) σ (u σ)) 0 s τ :=
    fun τ hτ ↦ (((TauCeti.hasDerivAt_dysonSeries hM.neg τ).hasDerivWithinAt (s := s)).clm_apply
      (hu τ hτ)).congr_deriv (by
        simp only [Pi.neg_apply, mul_neg, neg_apply]; exact neg_add_cancel _)
  have hconst := IsPreconnected.eq_of_hasDerivWithinAt_zero hs hd ht ht₀
  calc u t = (TauCeti.dysonSeriesLeft M t * TauCeti.dysonSeries (-M) t) (u t) := by
        rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hM t]; rfl
    _ = TauCeti.dysonSeriesLeft M t (TauCeti.dysonSeries (-M) t₀ (u t₀)) := by
        change TauCeti.dysonSeriesLeft M t (TauCeti.dysonSeries (-M) t (u t)) = _; rw [hconst]
    _ = TauCeti.linearPropagator M t t₀ (u t₀) := by simp [TauCeti.linearPropagator_def]

private lemma contDiffOn_of_hasDerivAt_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hU : IsOpen U) {M : ℝ → E →L[ℝ] E} (hM : ContDiffOn ℝ ∞ M U)
    {w : ℝ → E} (hw : ∀ z ∈ U, HasDerivAt w (M z (w z)) z) : ContDiffOn ℝ ∞ w U := by
  rw [contDiffOn_infty]; intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU.uniqueDiffOn]
    refine ⟨fun z hz ↦ (hw z hz).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    exact ((hM.of_le (by simp)).clm_apply ih).congr fun z hz ↦ by
      rw [derivWithin_of_isOpen hU hz, (hw z hz).deriv]

private def anchorPt (a q α β γ δ : ℂ) : ℝ := -(localRadius a q α β γ δ / 2)

private def clampCutoff (a q α β γ δ : ℂ) : ℝ := -(localRadius a q α β γ δ / 4)

private def anchorInit (a q α β γ δ : ℂ) : ℂ × ℂ :=
  (localSeries a q α β γ δ (anchorPt a q α β γ δ : ℂ),
    deriv (localSeries a q α β γ δ) (anchorPt a q α β γ δ : ℂ))

private def propSol (a q α β γ δ : ℂ) (z : ℝ) : ℂ × ℂ :=
  TauCeti.linearPropagator (clampedGen a q α β γ δ (clampCutoff a q α β γ δ))
    z (anchorPt a q α β γ δ) (anchorInit a q α β γ δ)

/-- The global real-ray Heun function `G(a, q; α, β, γ, δ; z)` normalized by `G(0) = 1` and
`G'(0) = q / (a γ)`, continuing `Heun.localSeries` smoothly across `(-∞, 0]`. -/
def heunG (a q α β γ δ : ℂ) (z : ℝ) : ℂ :=
  if anchorPt a q α β γ δ ≤ z then localSeries a q α β γ δ (z : ℂ) else (propSol a q α β γ δ z).1

private lemma ofReal_mem_ball_localRadius {a q α β γ δ : ℂ} {t : ℝ}
    (ht : t ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ)) :
    (t : ℂ) ∈ Metric.ball (0 : ℂ) (localRadius a q α β γ δ) := by
  rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]

private lemma hasDerivAt_localSeries_ofReal {a q α β γ δ : ℂ} {t : ℝ}
    (ht : t ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ)) :
    HasDerivAt (fun s : ℝ ↦ localSeries a q α β γ δ (s : ℂ))
      (deriv (localSeries a q α β γ δ) (t : ℂ)) t :=
  ((analyticOnNhd_localSeries a q α β γ δ (t : ℂ)
    (ofReal_mem_ball_localRadius ht)).differentiableAt.hasDerivAt).comp_ofReal

private lemma hasDerivAt_deriv_localSeries_ofReal {a q α β γ δ : ℂ} {t : ℝ}
    (ht : t ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ)) :
    HasDerivAt (fun s : ℝ ↦ deriv (localSeries a q α β γ δ) (s : ℂ))
      (deriv (deriv (localSeries a q α β γ δ)) (t : ℂ)) t := by
  have hd := (localSeries_deriv2_series (ofReal_mem_ball_localRadius ht)).2
  exact (hd.deriv ▸ hd).comp_ofReal

@[simp]
theorem heunG_zero (a q α β γ δ : ℂ) : heunG a q α β γ δ 0 = 1 := by
  have hle : anchorPt a q α β γ δ ≤ 0 := by dsimp [anchorPt]; linarith [localRadius_pos a q α β γ δ]
  simp [heunG, hle]

/-- At `z = 0`, `Heun.heunG a q α β γ δ` has real derivative `q / (a * γ)`. -/
theorem hasDerivAt_heunG_zero (a q α β γ δ : ℂ) :
    HasDerivAt (heunG a q α β γ δ) (q / (a * γ)) 0 := by
  have hlt : anchorPt a q α β γ δ < 0 := by dsimp [anchorPt]; linarith [localRadius_pos a q α β γ δ]
  have hd := hasDerivAt_localSeries_ofReal (a := a) (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
    ⟨by linarith [localRadius_pos a q α β γ δ], localRadius_pos a q α β γ δ⟩
  rw [Complex.ofReal_zero, deriv_localSeries_zero] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hlt] with s hs; simp [heunG, le_of_lt hs]

@[simp]
theorem deriv_heunG_zero (a q α β γ δ : ℂ) : deriv (heunG a q α β γ δ) 0 = q / (a * γ) :=
  (hasDerivAt_heunG_zero a q α β γ δ).deriv

/-- Second real derivative of `Heun.heunG` at `z = 0`. -/
theorem deriv_deriv_heunG_zero (a q α β γ δ : ℂ) :
    deriv (deriv (heunG a q α β γ δ)) 0 = 2 * coeff a q α β γ δ 2 := by
  have hR := localRadius_pos a q α β γ δ
  have h0mem : (0 : ℝ) ∈ Ioo (anchorPt a q α β γ δ) (localRadius a q α β γ δ) :=
    ⟨by dsimp [anchorPt]; linarith, hR⟩
  have hev1 : deriv (heunG a q α β γ δ) =ᶠ[𝓝 0]
      fun s : ℝ ↦ deriv (localSeries a q α β γ δ) (s : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0mem] with t ht
    have hloc : heunG a q α β γ δ =ᶠ[𝓝 t] fun s : ℝ ↦ localSeries a q α β γ δ (s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; simp [heunG, le_of_lt hs.1]
    rw [hloc.deriv_eq,
      (hasDerivAt_localSeries_ofReal ⟨lt_trans (by dsimp [anchorPt]; linarith) ht.1, ht.2⟩).deriv]
  have hd2 := hasDerivAt_deriv_localSeries_ofReal
    (a := a) (q := q) (α := α) (β := β) (γ := γ) (δ := δ) ⟨by linarith, hR⟩
  rw [Complex.ofReal_zero, deriv_deriv_localSeries_zero] at hd2
  exact (hd2.congr_of_eventuallyEq hev1).deriv

private lemma overlap_eq_propagator {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z ∈ Ioo (-localRadius a q α β γ δ) (clampCutoff a q α β γ δ)) :
    (localSeries a q α β γ δ (z : ℂ), deriv (localSeries a q α β γ δ) (z : ℂ)) =
      propSol a q α β γ δ z := by
  set R := localRadius a q α β γ δ; set B := clampCutoff a q α β γ δ
  have hR := localRadius_pos a q α β γ δ
  have hB : B < 0 := by dsimp [B, clampCutoff]; linarith
  have hanch : anchorPt a q α β γ δ ∈ Ioo (-R) B := by
    dsimp [anchorPt, B, clampCutoff]; constructor <;> linarith
  refine eq_linearPropagator_apply_on_preconnected (continuous_clampedGen hray hB)
    isPreconnected_Ioo (u := fun t ↦ (localSeries a q α β γ δ (t : ℂ),
      deriv (localSeries a q α β γ δ) (t : ℂ))) (fun t ht ↦ ?_) hz hanch
  have htR : t ∈ Ioo (-R) R := ⟨ht.1, lt_trans ht.2 (by linarith)⟩
  have hode := localSeries_cleared_ode hray.a_ne_zero hray.nonResonant
    (ofReal_mem_ball_localRadius htR)
  obtain ⟨hz0, hz1, hza⟩ := ofReal_factors_ne_zero hray (ht.2.trans hB)
  have hdd_eq : deriv (deriv (localSeries a q α β γ δ)) (t : ℂ) =
      -potCoeff a q α β t * localSeries a q α β γ δ (t : ℂ) -
        driftCoeff a α β γ δ t * deriv (localSeries a q α β γ δ) (t : ℂ) := by
    dsimp [potCoeff, driftCoeff]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hz0 hz1) hza)
    have hclear : (t : ℂ) * ((t : ℂ) - 1) * ((t : ℂ) - a) *
        (-(α * β * (t : ℂ) - q) / ((t : ℂ) * ((t : ℂ) - 1) * ((t : ℂ) - a)) *
          localSeries a q α β γ δ (t : ℂ) -
          (γ / (t : ℂ) + δ / ((t : ℂ) - 1) + eta α β γ δ / ((t : ℂ) - a)) *
            deriv (localSeries a q α β γ δ) (t : ℂ)) =
        -((γ * ((t : ℂ) - 1) * ((t : ℂ) - a) + δ * (t : ℂ) * ((t : ℂ) - a) +
            eta α β γ δ * (t : ℂ) * ((t : ℂ) - 1)) * deriv (localSeries a q α β γ δ) (t : ℂ) +
          (α * β * (t : ℂ) - q) * localSeries a q α β γ δ (t : ℂ)) := by
      field_simp [hz0, hz1, hza]; ring
    linear_combination hode - hclear
  refine (((hasDerivAt_localSeries_ofReal htR).prodMk
    (hasDerivAt_deriv_localSeries_ofReal htR)).congr_deriv ?_).hasDerivWithinAt
  dsimp [clampedGen]; rw [min_eq_left (le_of_lt ht.2), companionCLM_apply, hdd_eq]

/-- Under `ValidNegRay a γ`, `Heun.heunG` agrees with `Heun.localSeries` on `(-R, R)`. -/
theorem heunG_eq_localSeries {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ)) :
    heunG a q α β γ δ z = localSeries a q α β γ δ (z : ℂ) := by
  by_cases hle : anchorPt a q α β γ δ ≤ z
  · simp only [heunG, hle, ↓reduceIte]
  · have hzB : z ∈ Ioo (-localRadius a q α β γ δ) (clampCutoff a q α β γ δ) :=
      ⟨hz.1, lt_trans (lt_of_not_ge hle)
        (by dsimp [anchorPt, clampCutoff]; linarith [localRadius_pos a q α β γ δ])⟩
    simp only [heunG, hle, ↓reduceIte, ← congrArg Prod.fst (overlap_eq_propagator hray hzB)]

private lemma heunG_eq_propagator_of_lt_cutoff {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z < clampCutoff a q α β γ δ) :
    heunG a q α β γ δ z = (propSol a q α β γ δ z).1 := by
  by_cases hle : anchorPt a q α β γ δ ≤ z
  · have hz_ov : z ∈ Ioo (-localRadius a q α β γ δ) (clampCutoff a q α β γ δ) :=
      ⟨lt_of_lt_of_le (by dsimp [anchorPt]; linarith [localRadius_pos a q α β γ δ]) hle, hz⟩
    simp only [heunG, hle, ↓reduceIte]
    exact congrArg Prod.fst (overlap_eq_propagator hray hz_ov)
  · simp only [heunG, hle, ↓reduceIte]

private lemma heunG_nhds_local {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ)) :
    (heunG a q α β γ δ =ᶠ[𝓝 z] fun t : ℝ ↦ localSeries a q α β γ δ (t : ℂ)) ∧
      (deriv (heunG a q α β γ δ) =ᶠ[𝓝 z]
        fun t : ℝ ↦ deriv (localSeries a q α β γ δ) (t : ℂ)) := by
  refine ⟨by filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using heunG_eq_localSeries hray ht,
    ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
  have hloc : heunG a q α β γ δ =ᶠ[𝓝 t] fun s : ℝ ↦ localSeries a q α β γ δ (s : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using heunG_eq_localSeries hray hs
  rw [hloc.deriv_eq, (hasDerivAt_localSeries_ofReal ht).deriv]

private lemma heunG_nhds_prop {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z < clampCutoff a q α β γ δ) :
    (heunG a q α β γ δ =ᶠ[𝓝 z] fun t ↦ (propSol a q α β γ δ t).1) ∧
      (deriv (heunG a q α β γ δ) =ᶠ[𝓝 z] fun t ↦ (propSol a q α β γ δ t).2) ∧
      HasDerivAt (fun t ↦ (propSol a q α β γ δ t).2)
        (-potCoeff a q α β z * (propSol a q α β γ δ z).1 -
          driftCoeff a α β γ δ z * (propSol a q α β γ δ z).2) z := by
  have hB : clampCutoff a q α β γ δ < 0 := by
    dsimp [clampCutoff]; linarith [localRadius_pos a q α β γ δ]
  have hM := continuous_clampedGen (q := q) (α := α) (β := β) (δ := δ) hray hB
  have hw_d : ∀ t : ℝ, HasDerivAt (propSol a q α β γ δ)
      (clampedGen a q α β γ δ (clampCutoff a q α β γ δ) t (propSol a q α β γ δ t)) t :=
    fun t ↦ TauCeti.hasDerivAt_linearPropagator_apply hM _ _ t
  have hev1 : heunG a q α β γ δ =ᶠ[𝓝 z] fun t ↦ (propSol a q α β γ δ t).1 := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with t ht using heunG_eq_propagator_of_lt_cutoff hray ht
  have hev2 : deriv (heunG a q α β γ δ) =ᶠ[𝓝 z] fun t ↦ (propSol a q α β γ δ t).2 := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with t ht
    have hloc : heunG a q α β γ δ =ᶠ[𝓝 t] fun s ↦ (propSol a q α β γ δ s).1 := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact heunG_eq_propagator_of_lt_cutoff hray hs
    have hd1 : HasDerivAt (fun s ↦ (propSol a q α β γ δ s).1) (propSol a q α β γ δ t).2 t :=
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hw_d t)).congr_deriv
        (by simp [clampedGen, min_eq_left ht.le, companionCLM_apply])
    rw [hloc.deriv_eq, hd1.deriv]
  have hd2 : HasDerivAt (fun t ↦ (propSol a q α β γ δ t).2)
      (-potCoeff a q α β z * (propSol a q α β γ δ z).1 -
        driftCoeff a α β γ δ z * (propSol a q α β γ δ z).2) z :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hw_d z)).congr_deriv
      (by simp [clampedGen, min_eq_left hz.le, companionCLM_apply])
  exact ⟨hev1, hev2, hd2⟩

/-- Under `ValidNegRay a γ`, `Heun.heunG a q α β γ δ` is `C^∞` on `Iio (localRadius ...)`. -/
theorem contDiffOn_heunG_Iio {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) :
    ContDiffOn ℝ ∞ (heunG a q α β γ δ) (Iio (localRadius a q α β γ δ)) := by
  set R := localRadius a q α β γ δ; set B := clampCutoff a q α β γ δ
  have hR := localRadius_pos a q α β γ δ
  have hB : B < 0 := by dsimp [B, clampCutoff]; linarith
  have h_loc : ContDiffOn ℝ ∞ (fun t : ℝ ↦ localSeries a q α β γ δ (t : ℂ)) (Ioo (-R) R) :=
    (((analyticOnNhd_localSeries a q α β γ δ).contDiffOn_of_completeSpace
      (n := ∞)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
      fun _ ht ↦ ofReal_mem_ball_localRadius ht
  have hM := continuous_clampedGen (q := q) (α := α) (β := β) (δ := δ) hray hB
  have hw1_smooth : ContDiffOn ℝ ∞ (fun t ↦ (propSol a q α β γ δ t).1) (Iio B) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp_contDiffOn
      (contDiffOn_of_hasDerivAt_clm isOpen_Iio (contDiffOn_clampedGen_Iio hray hB)
        fun t _ ↦ TauCeti.hasDerivAt_linearPropagator_apply hM _ _ t)
  intro z hz; rw [Set.mem_Iio] at hz
  by_cases hzB : z < B
  · exact ((hw1_smooth.contDiffAt (isOpen_Iio.mem_nhds hzB)).congr_of_eventuallyEq
      (heunG_nhds_prop hray hzB).1).contDiffWithinAt
  · have hz_oo : z ∈ Ioo (-R) R :=
      ⟨lt_of_lt_of_le (by dsimp [B, clampCutoff]; linarith) (le_of_not_gt hzB), hz⟩
    exact ((h_loc.contDiffAt (isOpen_Ioo.mem_nhds hz_oo)).congr_of_eventuallyEq
      (heunG_nhds_local hray hz_oo).1).contDiffWithinAt

/-- Under `ValidNegRay a γ`, `Heun.heunG a q α β γ δ` is `C^∞`-smooth on `Iic 0 = (-∞, 0]`. -/
theorem contDiffOn_heunG_Iic {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) :
    ContDiffOn ℝ ∞ (heunG a q α β γ δ) (Iic 0) :=
  (contDiffOn_heunG_Iio hray).mono fun _ hz ↦ lt_of_le_of_lt hz (localRadius_pos a q α β γ δ)

/-- Under `ValidNegRay a γ`, `Heun.heunG a q α β γ δ` is differentiable at every `z ≤ 0`. -/
theorem differentiableAt_heunG_of_nonpos {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z ≤ 0) : DifferentiableAt ℝ (heunG a q α β γ δ) z :=
  ((contDiffOn_heunG_Iio hray).contDiffAt
    (isOpen_Iio.mem_nhds (lt_of_le_of_lt hz (localRadius_pos a q α β γ δ)))).differentiableAt
    (by simp)

/-- Under `ValidNegRay a γ`, `deriv (Heun.heunG a q α β γ δ)` is differentiable at every `z ≤ 0`. -/
theorem differentiableAt_deriv_heunG_of_nonpos {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z ≤ 0) : DifferentiableAt ℝ (deriv (heunG a q α β γ δ)) z := by
  by_cases hzB : z < clampCutoff a q α β γ δ
  · obtain ⟨_, hev2, hd2⟩ := heunG_nhds_prop (q := q) (α := α) (β := β) (δ := δ) hray hzB
    exact (hd2.congr_of_eventuallyEq hev2).differentiableAt
  · have hR := localRadius_pos a q α β γ δ
    have hz_oo : z ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ) :=
      ⟨lt_of_lt_of_le (by dsimp [clampCutoff]; linarith) (le_of_not_gt hzB), lt_of_le_of_lt hz hR⟩
    exact ((hasDerivAt_deriv_localSeries_ofReal hz_oo).congr_of_eventuallyEq
      (heunG_nhds_local hray hz_oo).2).differentiableAt

/-- Under `ValidNegRay a γ`, `Heun.heunG` solves `heunOp ... = 0` for all `z < 0`. -/
theorem heunOp_heunG_eq_zero {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ} (hz : z < 0) :
    heunOp a q α β γ δ (heunG a q α β γ δ) z = 0 := by
  by_cases hzB : z < clampCutoff a q α β γ δ
  · obtain ⟨hev1, hev2, hd2⟩ := heunG_nhds_prop (q := q) (α := α) (β := β) (δ := δ) hray hzB
    rw [heunOp_apply, hev1.eq_of_nhds, hev2.eq_of_nhds, (hd2.congr_of_eventuallyEq hev2).deriv]
    dsimp [driftCoeff, potCoeff]; ring
  · have hR := localRadius_pos a q α β γ δ
    have hz_oo : z ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ) :=
      ⟨lt_of_lt_of_le (by dsimp [clampCutoff]; linarith) (le_of_not_gt hzB), hz.trans hR⟩
    obtain ⟨hev1, hev2⟩ := heunG_nhds_local (q := q) (α := α) (β := β) (δ := δ) hray hz_oo
    have hclear : clearedHeunOp a q α β γ δ (heunG a q α β γ δ) z = 0 := by
      rw [clearedHeunOp_apply, hev1.eq_of_nhds, hev2.eq_of_nhds,
        ((hasDerivAt_deriv_localSeries_ofReal hz_oo).congr_of_eventuallyEq hev2).deriv]
      exact localSeries_cleared_ode hray.a_ne_zero hray.nonResonant
        (ofReal_mem_ball_localRadius hz_oo)
    obtain ⟨hz0, hz1, hza⟩ := ofReal_factors_ne_zero hray hz
    rw [clearedHeunOp_eq_mul_heunOp _ hz0 hz1 hza] at hclear
    exact (mul_eq_zero.mp hclear).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hza)

/-- Under `ValidNegRay a γ`, `Heun.heunG` solves `clearedHeunOp ... = 0` for all `z ≤ 0`. -/
theorem clearedHeunOp_heunG_eq_zero {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z ≤ 0) : clearedHeunOp a q α β γ δ (heunG a q α β γ δ) z = 0 := by
  rcases lt_or_eq_of_le hz with hlt | rfl
  · obtain ⟨hz0, hz1, hza⟩ := ofReal_factors_ne_zero hray hlt
    rw [clearedHeunOp_eq_mul_heunOp _ hz0 hz1 hza, heunOp_heunG_eq_zero hray hlt, mul_zero]
  · simp only [clearedHeunOp_apply, Complex.ofReal_zero, zero_mul, zero_sub, mul_neg, neg_mul,
      neg_neg, zero_add, heunG_zero, deriv_heunG_zero, mul_one]
    have ha := hray.a_ne_zero; have hγ := hray.nonResonant.ne_zero
    field_simp [ha, hγ]; ring

/-- Global symmetry of `Heun.heunG` under exchanging `α` and `β`. -/
theorem heunG_comm_alpha_beta (a q α β γ δ : ℂ) (z : ℝ) :
    heunG a q α β γ δ z = heunG a q β α γ δ z := by
  have hrad := localRadius_comm_alpha_beta a q α β γ δ
  have hanch : anchorPt a q α β γ δ = anchorPt a q β α γ δ := by simp [anchorPt, hrad]
  have hcut : clampCutoff a q α β γ δ = clampCutoff a q β α γ δ := by simp [clampCutoff, hrad]
  have hser : localSeries a q α β γ δ = localSeries a q β α γ δ :=
    funext (localSeries_comm_alpha_beta a q α β γ δ)
  have hdr : driftCoeff a α β γ δ = driftCoeff a β α γ δ := by
    ext s; simp only [driftCoeff, eta_comm_alpha_beta α β γ δ]
  have hpot : potCoeff a q α β = potCoeff a q β α := by ext s; simp only [potCoeff, mul_comm α β]
  have hgen : clampedGen a q α β γ δ (clampCutoff a q α β γ δ) =
      clampedGen a q β α γ δ (clampCutoff a q β α γ δ) :=
    funext fun s ↦ by simp only [clampedGen, hcut, hdr, hpot]
  simp [heunG, propSol, anchorInit, hanch, hser, hgen]

private def conjProdCLM : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- Real-valuedness of `Heun.heunG` on `(-∞, 0]` under real-symmetric parameters. -/
theorem im_heunG_eq_zero_of_real {a q α β γ δ : ℂ} (hray : ValidNegRay a γ)
    (ha : a.im = 0) (hq : q.im = 0) (hγ : γ.im = 0) (hδ : δ.im = 0)
    (hsum : (α + β).im = 0) (hmul : (α * β).im = 0) {z : ℝ} (hz : z ≤ 0) :
    (heunG a q α β γ δ z).im = 0 := by
  have hconj_ser : ∀ t : ℝ, t ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ) →
      starRingEnd ℂ (localSeries a q α β γ δ (t : ℂ)) = localSeries a q α β γ δ (t : ℂ) := by
    intro t ht
    exact ((Complex.conjCLE.toContinuousLinearMap.hasSum
      (summable_coeff_mul_pow (ofReal_mem_ball_localRadius ht)).hasSum).congr_fun fun n ↦ by
        simp [map_mul, map_pow, conj_coeff_eq_self ha hq hγ hδ hsum hmul n,
          Complex.conj_ofReal]).tsum_eq.symm
  by_cases hle : anchorPt a q α β γ δ ≤ z
  · have hz_oo : z ∈ Ioo (-localRadius a q α β γ δ) (localRadius a q α β γ δ) :=
      ⟨lt_of_lt_of_le (by dsimp [anchorPt]; linarith [localRadius_pos a q α β γ δ]) hle,
        lt_of_le_of_lt hz (localRadius_pos a q α β γ δ)⟩
    rw [heunG_eq_localSeries hray hz_oo]
    exact Complex.conj_eq_iff_im.mp (hconj_ser z hz_oo)
  · set R := localRadius a q α β γ δ; set B := clampCutoff a q α β γ δ
    have hR := localRadius_pos a q α β γ δ
    have hB : B < 0 := by dsimp [B, clampCutoff]; linarith
    have hanch_oo : anchorPt a q α β γ δ ∈ Ioo (-R) R := by
      dsimp [anchorPt]; constructor <;> linarith
    have hinit_conj : conjProdCLM (anchorInit a q α β γ δ) = anchorInit a q α β γ δ := by
      ext
      · exact hconj_ser _ hanch_oo
      · dsimp [conjProdCLM, anchorInit]
        obtain ⟨hsum1, hd1⟩ := localSeries_deriv_series (ofReal_mem_ball_localRadius hanch_oo)
        rw [hd1.deriv]
        exact ((Complex.conjCLE.toContinuousLinearMap.hasSum hsum1.hasSum).congr_fun fun m ↦ by
          simp [map_mul, map_pow, conj_coeff_eq_self ha hq hγ hδ hsum hmul (m + 1),
            Complex.conj_ofReal]).tsum_eq.symm
    have hM := continuous_clampedGen (q := q) (α := α) (β := β) (δ := δ) hray hB
    have hcomm : ∀ t : ℝ, ∀ x : ℂ × ℂ,
        conjProdCLM (clampedGen a q α β γ δ B t x) =
          clampedGen a q α β γ δ B t (conjProdCLM x) := fun t x ↦ by
      have hP : starRingEnd ℂ (driftCoeff a α β γ δ (min t B)) =
          driftCoeff a α β γ δ (min t B) := by
        simp only [driftCoeff, map_add, map_div₀, map_sub, map_one, Complex.conj_eq_iff_im.mpr ha,
          Complex.conj_eq_iff_im.mpr hγ, Complex.conj_eq_iff_im.mpr hδ,
          Complex.conj_eq_iff_im.mpr (im_eta_eq_zero hsum hγ hδ), Complex.conj_ofReal]
      have hQ : starRingEnd ℂ (potCoeff a q α β (min t B)) = potCoeff a q α β (min t B) := by
        simp only [potCoeff, map_div₀, map_sub, map_mul, map_one, Complex.conj_eq_iff_im.mpr ha,
          Complex.conj_eq_iff_im.mpr hq, Complex.conj_eq_iff_im.mpr hmul, Complex.conj_ofReal]
      ext
      · simp [conjProdCLM, clampedGen, companionCLM_apply]
      · simp [conjProdCLM, clampedGen, companionCLM_apply, hP, hQ]
    have hw_bar : ∀ t : ℝ, HasDerivAt (fun τ ↦ conjProdCLM (propSol a q α β γ δ τ))
        (clampedGen a q α β γ δ B t (conjProdCLM (propSol a q α β γ δ t))) t := fun t ↦
      (conjProdCLM.hasFDerivAt.comp_hasDerivAt t
        (TauCeti.hasDerivAt_linearPropagator_apply hM _ _ t)).congr_deriv (hcomm t _)
    have heq_w := TauCeti.eq_linearPropagator_apply hM hw_bar z (anchorPt a q α β γ δ)
    have hw_anch : propSol a q α β γ δ (anchorPt a q α β γ δ) = anchorInit a q α β γ δ := by
      dsimp [propSol]; rw [TauCeti.linearPropagator_self hM]; rfl
    rw [hw_anch, hinit_conj] at heq_w
    simp only [heunG, hle, ↓reduceIte]
    exact Complex.conj_eq_iff_im.mp (congrArg Prod.fst heq_w)

/-- **Nonsingular Cauchy uniqueness on `(-∞, 0)`.** Any twice differentiable solution `Y` of
`heunOp a q α β γ δ Y = 0` on `(-∞, 0)` matching `Heun.heunG` to first order at some `z₀ < 0`
equals `Heun.heunG` everywhere on `(-∞, 0)`. -/
theorem eq_heunG_of_heunOp_eq_zero {a q α β γ δ : ℂ} (hray : ValidNegRay a γ) {Y : ℝ → ℂ}
    (hY : ∀ t < 0, DifferentiableAt ℝ Y t) (hY' : ∀ t < 0, DifferentiableAt ℝ (deriv Y) t)
    (hode : ∀ t < 0, heunOp a q α β γ δ Y t = 0) {z₀ : ℝ} (hz₀ : z₀ < 0)
    (hval : Y z₀ = heunG a q α β γ δ z₀) (hder : deriv Y z₀ = deriv (heunG a q α β γ δ) z₀)
    {z : ℝ} (hz : z < 0) : Y z = heunG a q α β γ δ z := by
  set B : ℝ := max z z₀ / 2
  have hB : B < 0 := by dsimp [B]; linarith [max_lt hz hz₀]
  have hzB : z ∈ Iio B := by rw [Set.mem_Iio]; dsimp [B]; linarith [le_max_left z z₀, max_lt hz hz₀]
  have hz₀B : z₀ ∈ Iio B := by
    rw [Set.mem_Iio]; dsimp [B]; linarith [le_max_right z z₀, max_lt hz hz₀]
  have hM := continuous_clampedGen (q := q) (α := α) (β := β) (δ := δ) hray hB
  have hsol : ∀ f : ℝ → ℂ, (∀ t < 0, DifferentiableAt ℝ f t) →
      (∀ t < 0, DifferentiableAt ℝ (deriv f) t) → (∀ t < 0, heunOp a q α β γ δ f t = 0) →
      ∀ t ∈ Iio B, HasDerivWithinAt (fun s ↦ (f s, deriv f s))
        (clampedGen a q α β γ δ B t (f t, deriv f t)) (Iio B) t := by
    intro f hf hf' hf_ode t ht
    have ht0 : t < 0 := ht.trans hB
    refine (((hf t ht0).hasDerivAt.prodMk (hf' t ht0).hasDerivAt).congr_deriv ?_).hasDerivWithinAt
    rw [clampedGen, min_eq_left (le_of_lt ht), companionCLM_apply]
    ext; · rfl
    have h0 := hf_ode t ht0; rw [heunOp_apply] at h0; dsimp [potCoeff, driftCoeff]
    linear_combination h0
  have h1 := eq_linearPropagator_apply_on_preconnected hM isPreconnected_Iio
    (hsol Y hY hY' hode) hzB hz₀B
  have h2 := eq_linearPropagator_apply_on_preconnected hM isPreconnected_Iio
    (hsol (heunG a q α β γ δ) (fun _ ht ↦ differentiableAt_heunG_of_nonpos hray ht.le)
      (fun _ ht ↦ differentiableAt_deriv_heunG_of_nonpos hray ht.le)
      (fun _ ht ↦ heunOp_heunG_eq_zero hray ht)) hzB hz₀B
  rw [hval, hder] at h1
  exact congrArg Prod.fst (h1.trans h2.symm)

/-! ### 5. Degree-One Polynomial Truncation at `α = -1` and Uniqueness on `(-∞, 0]` -/

/-- Under `a ≠ 0`, `γ ≠ 0`, and `a * γ * b = q`, `coeff a q (-1) β γ δ 1 = b`. -/
theorem coeff_one_neg_one_of_trunc {a q β γ δ b : ℂ} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (hb₁ : a * γ * b = q) : coeff a q (-1) β γ δ 1 = b := by
  rw [coeff_one, ← hb₁, mul_div_cancel_left₀ b (mul_ne_zero ha hγ)]

/-- Under the two degree-one truncation equations at `α = -1`, `coeff a q (-1) β γ δ n = 0` for all
`n ≥ 2`. -/
theorem coeff_eq_zero_of_two_le_neg_one {a q β γ δ b : ℂ} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (hb₁ : a * γ * b = q) (hb₂ : ((a + 1) * γ + a * δ + eta (-1) β γ δ + q) * b = -β) :
    ∀ n : ℕ, 2 ≤ n → coeff a q (-1) β γ δ n = 0 := by
  have hc1 := coeff_one_neg_one_of_trunc (β := β) (δ := δ) ha hγ hb₁
  have hc2 : coeff a q (-1) β γ δ 2 = 0 := by
    rw [coeff_add_two a q (-1) β γ δ 0, coeff_zero, hc1,
      show (((0 : ℕ) + 1 : ℂ) * ((a + 1) * ((0 : ℕ) + γ) + a * δ + eta (-1) β γ δ) + q) * b -
        ((0 : ℕ) + (-1 : ℂ)) * ((0 : ℕ) + β) * 1 = 0 by push_cast; linear_combination hb₂,
      zero_div]
  have hc3 : coeff a q (-1) β γ δ 3 = 0 := by
    rw [coeff_add_two a q (-1) β γ δ 1, hc2, hc1,
      show (((1 : ℕ) + 1 : ℂ) * ((a + 1) * ((1 : ℕ) + γ) + a * δ + eta (-1) β γ δ) + q) * 0 -
        ((1 : ℕ) + (-1 : ℂ)) * ((1 : ℕ) + β) * b = 0 by push_cast; ring, zero_div]
  have hpair : ∀ k : ℕ, coeff a q (-1) β γ δ (k + 2) = 0 ∧ coeff a q (-1) β γ δ (k + 3) = 0 := by
    intro k; induction k with
    | zero => exact ⟨hc2, hc3⟩
    | succ k ih =>
      exact ⟨ih.2, by rw [show k + 1 + 3 = (k + 2) + 2 by omega, coeff_add_two, ih.1, ih.2]; simp⟩
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact (hpair k).1

/-- Under the degree-one truncation equations at `α = -1`, `Heun.localSeries` equals `1 + b * z`. -/
theorem localSeries_neg_one_eq_linear {a q β γ δ b : ℂ} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (hb₁ : a * γ * b = q) (hb₂ : ((a + 1) * γ + a * δ + eta (-1) β γ δ + q) * b = -β) (z : ℂ) :
    localSeries a q (-1) β γ δ z = 1 + b * z := by
  rw [localSeries_def, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_zero,
      coeff_one_neg_one_of_trunc ha hγ hb₁]; ring
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    rw [coeff_eq_zero_of_two_le_neg_one ha hγ hb₁ hb₂ n hn, zero_mul]

private lemma hasDerivAt_affine_ofReal (b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + b * (s : ℂ)) b t :=
  (((hasDerivAt_id t).ofReal_comp.const_mul b).const_add (1 : ℂ)).congr_deriv (mul_one b)

/-- Under `ValidNegRay a γ` and the two truncation equations at `α = -1`,
`Heun.heunG a q (-1) β γ δ z = 1 + b * z` for every `z ≤ 0`. -/
theorem heunG_neg_one_eq_linear {a q β γ δ b : ℂ} (hray : ValidNegRay a γ)
    (hb₁ : a * γ * b = q) (hb₂ : ((a + 1) * γ + a * δ + eta (-1) β γ δ + q) * b = -β)
    {z : ℝ} (hz : z ≤ 0) : heunG a q (-1) β γ δ z = 1 + b * (z : ℂ) := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp
  · let L : ℝ → ℂ := fun t ↦ 1 + b * (t : ℂ)
    have hL_d : ∀ t : ℝ, deriv L t = b := fun t ↦ (hasDerivAt_affine_ofReal b t).deriv
    have hL_dd : ∀ t : ℝ, deriv (deriv L) t = 0 := fun t ↦ by rw [funext hL_d, deriv_const]
    have hL_ode : ∀ t < 0, heunOp a q (-1) β γ δ L t = 0 := fun t ht ↦ by
      obtain ⟨hz0, hz1, hza⟩ := ofReal_factors_ne_zero hray ht
      have hclear : clearedHeunOp a q (-1) β γ δ L t = 0 := by
        rw [clearedHeunOp_apply, hL_d t, hL_dd t]; dsimp [L]
        simp only [eta_apply] at hb₂ ⊢; linear_combination hb₁ - (t : ℂ) * hb₂
      rw [clearedHeunOp_eq_mul_heunOp L hz0 hz1 hza] at hclear
      exact (mul_eq_zero.mp hclear).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hza)
    set z₀ := anchorPt a q (-1) β γ δ
    have hz₀_lt : z₀ < 0 := by dsimp [z₀, anchorPt]; linarith [localRadius_pos a q (-1) β γ δ]
    have hz₀_oo : z₀ ∈ Ioo (-localRadius a q (-1) β γ δ) (localRadius a q (-1) β γ δ) := by
      dsimp [z₀, anchorPt]; constructor <;> linarith [localRadius_pos a q (-1) β γ δ]
    have hev : heunG a q (-1) β γ δ =ᶠ[𝓝 z₀] L := by
      filter_upwards [isOpen_Ioo.mem_nhds hz₀_oo] with t ht
      rw [heunG_eq_localSeries hray ht,
        localSeries_neg_one_eq_linear hray.a_ne_zero hray.nonResonant.ne_zero hb₁ hb₂]
    exact (eq_heunG_of_heunOp_eq_zero hray
      (fun t _ ↦ (hasDerivAt_affine_ofReal b t).differentiableAt)
      (fun _ _ ↦ by rw [funext hL_d]; exact differentiableAt_const b) hL_ode hz₀_lt
      hev.eq_of_nhds.symm hev.symm.deriv_eq hlt).symm

/-- Converse of degree-one truncation on `(-∞, 0]` at `α = -1`. -/
theorem eq_of_heunG_neg_one_eq_linear {a q β γ δ b : ℂ} (hray : ValidNegRay a γ)
    (hlin : ∀ z : ℝ, z ≤ 0 → heunG a q (-1) β γ δ z = 1 + b * (z : ℂ)) :
    a * γ * b = q ∧ ((a + 1) * γ + a * δ + eta (-1) β γ δ + q) * b = -β := by
  let L : ℝ → ℂ := fun t ↦ 1 + b * (t : ℂ)
  have hpoly : ∀ t : ℝ, t < 0 →
      (a * γ * b - q) - (((a + 1) * γ + a * δ + eta (-1) β γ δ + q) * b + β) * (t : ℂ) = 0 := by
    intro t ht
    have hev2 : deriv (heunG a q (-1) β γ δ) =ᶠ[𝓝 t] fun _ ↦ b := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      have hloc : heunG a q (-1) β γ δ =ᶠ[𝓝 s] L := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with u hu using hlin u hu.le
      rw [hloc.deriv_eq, (hasDerivAt_affine_ofReal b s).deriv]
    have h0 := clearedHeunOp_heunG_eq_zero (α := -1) (β := β) (δ := δ) (q := q) hray ht.le
    rw [clearedHeunOp_apply, hlin t ht.le, hev2.eq_of_nhds, hev2.deriv_eq, deriv_const] at h0
    have hid : ((t : ℂ) * ((t : ℂ) - 1) * ((t : ℂ) - a) * 0 +
        (γ * ((t : ℂ) - 1) * ((t : ℂ) - a) + δ * (t : ℂ) * ((t : ℂ) - a) +
          eta (-1) β γ δ * (t : ℂ) * ((t : ℂ) - 1)) * b +
        ((-1) * β * (t : ℂ) - q) * (1 + b * (t : ℂ))) =
      (a * γ * b - q) - (((a + 1) * γ + a * δ + eta (-1) β γ δ + q) * b + β) * (t : ℂ) := by
      simp only [eta_apply]; ring
    exact hid ▸ h0
  have hm1 := hpoly (-1) (by norm_num); have hm2 := hpoly (-2) (by norm_num)
  push_cast at hm1 hm2
  exact ⟨by linear_combination 2 * hm1 - hm2, by linear_combination hm2 - hm1⟩

/-- Necessary and sufficient algebraic characterization of degree-one polynomial Heun solutions on
`(-∞, 0]` at `α = -1`. -/
theorem heunG_neg_one_eq_linear_iff {a q β γ δ b : ℂ} (hray : ValidNegRay a γ) :
    (∀ z : ℝ, z ≤ 0 → heunG a q (-1) β γ δ z = 1 + b * (z : ℂ)) ↔
      a * γ * b = q ∧ ((a + 1) * γ + a * δ + eta (-1) β γ δ + q) * b = -β :=
  ⟨eq_of_heunG_neg_one_eq_linear hray,
    fun ⟨hb₁, hb₂⟩ _ hz ↦ heunG_neg_one_eq_linear hray hb₁ hb₂ hz⟩

/-! ### 6. Base-Case Witnesses and Hypothesis-Sharpness Checks -/

private lemma coeff_zero_q_zero_alpha (a β γ δ : ℂ) :
    ∀ n : ℕ, coeff a 0 0 β γ δ (n + 1) = 0 ∧ coeff a 0 0 β γ δ (n + 2) = 0
  | 0 => by simp
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := coeff_zero_q_zero_alpha a β γ δ k
    exact ⟨ih2, by rw [show k + 1 + 2 = (k + 1) + 2 from rfl, coeff_add_two, ih1, ih2]; simp⟩

/-- When `ValidNegRay a γ` holds and `q = 0 = α`, `Heun.heunG a 0 0 β γ δ z = 1` for all `z ≤ 0`. -/
theorem heunG_zero_q_zero_alpha_of_validNegRay {a β γ δ : ℂ} (hray : ValidNegRay a γ) {z : ℝ}
    (hz : z ≤ 0) : heunG a 0 0 β γ δ z = 1 := by
  have hser : ∀ w : ℂ, localSeries a 0 0 β γ δ w = 1 := fun w ↦ by
    rw [localSeries_def, tsum_eq_single 0]; · simp
    intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [(coeff_zero_q_zero_alpha a β γ δ k).1, zero_mul]
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp
  · set z₀ := anchorPt a 0 0 β γ δ
    have hz₀_lt : z₀ < 0 := by dsimp [z₀, anchorPt]; linarith [localRadius_pos a 0 0 β γ δ]
    have hz₀_oo : z₀ ∈ Ioo (-localRadius a 0 0 β γ δ) (localRadius a 0 0 β γ δ) := by
      dsimp [z₀, anchorPt]; constructor <;> linarith [localRadius_pos a 0 0 β γ δ]
    have hev : heunG a 0 0 β γ δ =ᶠ[𝓝 z₀] fun _ : ℝ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz₀_oo] with t ht
      rw [heunG_eq_localSeries hray ht, hser]
    exact (eq_heunG_of_heunOp_eq_zero hray (fun _ _ ↦ differentiableAt_const 1)
      (fun _ _ ↦ by rw [deriv_const']; exact differentiableAt_const 0)
      (fun _ _ ↦ by simp [heunOp_apply, deriv_const']) hz₀_lt hev.eq_of_nhds.symm
      hev.symm.deriv_eq hlt).symm

/-- Constant-solution witness: `Heun.heunG 2 0 0 β 1 1 z = 1` for all `β : ℂ` and `z ≤ 0`. -/
theorem heunG_zero_q_zero_alpha (β : ℂ) {z : ℝ} (hz : z ≤ 0) : heunG 2 0 0 β 1 1 z = 1 :=
  heunG_zero_q_zero_alpha_of_validNegRay (ValidNegRay.of_re_pos (by norm_num) (by norm_num)) hz

/-- Non-constant degree-one polynomial witness: `Heun.heunG 2 (-1) (-1) 2 1 1 z = 1 - z / 2` for
all `z ≤ 0`. -/
theorem heunG_degree_one_witness {z : ℝ} (hz : z ≤ 0) :
    heunG 2 (-1) (-1) 2 1 1 z = 1 - (z : ℂ) / 2 := by
  have h := heunG_neg_one_eq_linear (a := 2) (q := -1) (β := 2) (γ := 1) (δ := 1)
    (b := -(1 / 2 : ℂ)) (ValidNegRay.of_re_pos (by norm_num) (by norm_num))
    (by norm_num) (by simp only [eta_apply]; ring) hz
  linear_combination h

/-- Non-degeneracy of the degree-one witness: `Heun.heunG 2 (-1) (-1) 2 1 1 (-2) ≠ 1`. -/
theorem heunG_degree_one_witness_ne_one : heunG 2 (-1) (-1) 2 1 1 (-2) ≠ 1 := by
  rw [heunG_degree_one_witness (by norm_num : (-2 : ℝ) ≤ 0)]; push_cast; norm_num

/-- Sharpness of `q = 0` for constant solutions: when `q ≠ 0` and `(-1 : ℂ) ≠ a`, the constant
function `1` fails to solve `heunOp a q 0 β γ δ (fun _ ↦ 1) (-1) = 0`. -/
theorem heunOp_const_one_ne_zero {a q β γ δ : ℂ} (ha : (-1 : ℂ) ≠ a) (hq : q ≠ 0) :
    heunOp a q 0 β γ δ (fun _ ↦ 1) (-1) ≠ 0 := by
  rw [heunOp_apply, deriv_const', deriv_const']
  push_cast; simp only [mul_zero, zero_mul, zero_add, zero_sub, mul_one]
  exact div_ne_zero (neg_ne_zero.mpr hq)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (sub_ne_zero.mpr ha))

end Heun
