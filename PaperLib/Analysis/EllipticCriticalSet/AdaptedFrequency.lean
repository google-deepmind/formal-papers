/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.EllipticApproximation

import Mathlib.Data.Nat.Log
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Caccioppoli.Divergence
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.CurvedBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Line
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Morrey
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Adapted Solid-Ball Frequency, Doubling Transfer, and Upgraded Harmonic Approximation

This module develops the $A(x)^{1/2}$-adapted solid-ball oscillation and doubling frequency for
weak solutions $u$ of variable-coefficient divergence-form elliptic equations
$\mathrm{div}(A \nabla u) = 0$, proves doubling comparability and dyadic monotonicity under
standard Lean axioms, and establishes a general-radius upgraded harmonic approximation with
$L^\infty(\overline{B_{r_0}})$ error strictly smaller than $\varepsilon^{2/(d+2)}$.

## Main definitions

- `adaptedOsc`, `adaptedFreq`, `freqErrExp`, `modFreq`: $A(x)^{1/2}$-adapted solid-ball $L^2$
  oscillation, raw doubling frequency, error exponent $2\alpha/(d+2)$, and modified frequency
  $\Theta(x, r) = \widetilde{N}_u(x, r) + C_{\mathrm{mod}} r^{\beta}$.
- `Internal.ellipticDyadicShift`: elliptic dyadic scale shift $k_\lambda$ ensuring
  $\lambda^{-1/2} \le 2^{k_\lambda}$.

## Main results

- `integral_ball_ellipticSqrtCLM_sandwich`: two-sided change-of-variables sandwich for integrals
  over $A(x)^{1/2}$-adapted balls.
- `adaptedOsc_pos_and_doubling`, `adaptedFreq_le_raw_bound`, `adaptedOsc_mono_le`: positivity,
  doubling comparability, and radius monotonicity for `adaptedOsc` and `adaptedFreq`.
- `exists_upgraded_harmonic_approx`: general-radius frozen-coefficient harmonic approximation on
  $0 < r_0 < r_1 < R_1 < R_2$ with $C^1(\overline{B_{r_1}})$ gradient error
  $O(\varepsilon^{2\alpha/(d+2\alpha)} S)$ and $L^\infty(\overline{B_{r_0}})$ error
  $O(\varepsilon^{(2 + d p_1)/(d+2)} S)$.
- `exists_monotone_adapted_freq`, `modFreq_le_two_pow_mul`: positivity, uniform two-sided bounds,
  and dyadic monotonicity of `modFreq`.

## References

- Q. Han and F. Lin, *Elliptic Partial Differential Equations*, Courant Lecture Notes,
  American Mathematical Society, 2000.
- J. Cheeger, A. Naber, and D. Valtorta, *Critical sets of elliptic equations*, Comm. Pure Appl.
  Math. 68 (2015), no. 2, 173–209.
-/

public section

noncomputable section

namespace PaperLib.Analysis.EllipticCriticalSet

open MeasureTheory Metric Set Filter Topology InnerProductSpace Matrix TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Gradient Laplacian RealInnerProductSpace BigOperators ENNReal NNReal

section AdaptedFrequencyDefs

variable {d : ℕ}

/-- $A(x)^{1/2}$-adapted solid-ball $L^2$ oscillation of $u$ around $x$ at radius $r$. -/
@[expose]
def adaptedOsc
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  harmonicSolidOsc (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) r

/-- Raw $A(x)^{1/2}$-adapted solid-ball doubling frequency of $u$ at $(x, r)$. -/
@[expose]
def adaptedFreq
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  Real.log (adaptedOsc A u x (2 * r) / adaptedOsc A u x r) / (2 * Real.log 2)

/-- Positive error exponent $2\alpha/(d + 2)$ for the harmonic-approximation oscillation error. -/
@[expose]
def freqErrExp (d : ℕ) (α : ℝ) : ℝ :=
  2 * α / ((d : ℝ) + 2)

/-- At $\alpha = 0$, the frequency error exponent vanishes. -/
@[simp]
theorem freqErrExp_zero (d : ℕ) : freqErrExp d 0 = 0 := by
  dsimp only [freqErrExp]; rw [mul_zero, zero_div]

/-- Strict positivity of `freqErrExp d α` for $\alpha > 0$. -/
theorem freqErrExp_pos (d : ℕ) {α : ℝ} (hα : 0 < α) : 0 < freqErrExp d α := by
  dsimp only [freqErrExp]; positivity

/-- Upper bound `freqErrExp d α ≤ α` for $\alpha \ge 0$. -/
theorem freqErrExp_le (d : ℕ) {α : ℝ} (hα : 0 ≤ α) : freqErrExp d α ≤ α := by
  dsimp only [freqErrExp]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)]
  nlinarith only [hα, Nat.cast_nonneg (α := ℝ) d]

/-- Dyadically monotone modified frequency
$\Theta(x, r) = \widetilde{N}_u(x, r) + C_{\mathrm{mod}} r^{\beta}$. -/
@[expose]
def modFreq (C_mod β : ℝ) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  adaptedFreq A u x r + C_mod * r ^ β

/-- When $C_{\mathrm{mod}} = 0$, `modFreq` coincides with `adaptedFreq`. -/
@[simp]
theorem modFreq_zero_const (β : ℝ) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    modFreq 0 β A u x r = adaptedFreq A u x r := by dsimp only [modFreq]; rw [zero_mul, add_zero]

namespace Internal

/-- Elliptic dyadic scale shift $k_\lambda = \lceil \log_2 \lceil \lambda^{-1/2} \rceil \rceil$
ensuring $\lambda^{-1/2} \le 2^{k_\lambda}$. -/
@[expose]
def ellipticDyadicShift (lam : ℝ) : ℕ := Nat.clog 2 (Nat.ceil (Real.sqrt lam)⁻¹)

/-- At unit ellipticity $\lambda = 1$, the dyadic scale shift vanishes. -/
@[simp]
theorem ellipticDyadicShift_one : ellipticDyadicShift 1 = 0 := by unfold ellipticDyadicShift; simp

/-- Lower bound $\lambda^{-1/2} \le 2^{k_\lambda}$ for `ellipticDyadicShift`. -/
theorem inv_sqrt_le_two_pow_ellipticDyadicShift {lam : ℝ} :
    (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ (ellipticDyadicShift lam) := by
  unfold ellipticDyadicShift
  exact (Nat.le_ceil _).trans
    (by exact_mod_cast Nat.le_pow_clog one_lt_two (Nat.ceil (Real.sqrt lam)⁻¹))

/-- Positivity lower bound $1 \le 2^{k_\lambda}$. -/
theorem one_le_two_pow_ellipticDyadicShift (lam : ℝ) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (ellipticDyadicShift lam) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- Upper bound $2^{k_\lambda} \le 4 \lambda^{-1/2}$ for $\lambda \in (0, 1]$. -/
theorem two_pow_ellipticDyadicShift_le {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    (2 : ℝ) ^ (ellipticDyadicShift lam) ≤ 4 * (Real.sqrt lam)⁻¹ := by
  unfold ellipticDyadicShift
  have hx1 : 1 ≤ (Real.sqrt lam)⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.mpr hlam)).mpr (Real.sqrt_le_one.mpr hlam1)
  set n := Nat.ceil (Real.sqrt lam)⁻¹
  cases hk : Nat.clog 2 n with
  | zero => rw [pow_zero]; linarith only [hx1]
  | succ m =>
    have hlt : 2 ^ m < n := by
      by_contra hle; push Not at hle
      have hc : Nat.clog 2 n ≤ m := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle; omega
    have hltR : (2 : ℝ) ^ m < (n : ℝ) := by exact_mod_cast hlt
    have hceil : (n : ℝ) < (Real.sqrt lam)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [pow_succ]; linarith only [hltR, hceil, hx1]

end Internal

/-- Iterated dyadic monotonicity of `modFreq` along powers of $2$. -/
theorem modFreq_le_two_pow_mul {d : ℕ} {C_mod β r_freq : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hmono : ∀ r : ℝ, 0 < r → r ≤ r_freq →
      modFreq C_mod β A u x r ≤ modFreq C_mod β A u x (2 * r))
    {r : ℝ} (hr : 0 < r) (m : ℕ) (hm : (2 : ℝ) ^ m * r ≤ 2 * r_freq) :
    modFreq C_mod β A u x r ≤ modFreq C_mod β A u x ((2 : ℝ) ^ m * r) := by
  induction m with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    have hpow : (2 : ℝ) ^ (k + 1) * r = 2 * ((2 : ℝ) ^ k * r) := by rw [pow_succ]; ring
    have hhalf : (2 : ℝ) ^ k * r ≤ r_freq := by linarith only [hm, hpow]
    have hpos_k : 0 < (2 : ℝ) ^ k * r := mul_pos (pow_pos zero_lt_two k) hr
    have hstep := hmono ((2 : ℝ) ^ k * r) hpos_k hhalf
    rw [← hpow] at hstep
    exact (ih (by linarith only [hhalf, hpos_k])).trans hstep

end AdaptedFrequencyDefs

section SolidOscAndEllipticGeometry

variable {d : ℕ}

private lemma harmonicSolidOsc_eq (h : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    harmonicSolidOsc h r = (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, (h x - h 0) ^ 2 := by rfl

private lemma exists_pos_rpow_lt {C p t : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r → C * s ^ p < t := by
  have hC1 : 0 < C + 1 := by linarith only [hC]
  refine ⟨(t / (C + 1)) ^ p⁻¹, Real.rpow_pos_of_pos (div_pos ht hC1) _, fun s hs hsr ↦ ?_⟩
  have hpow : s ^ p ≤ t / (C + 1) := (Real.rpow_le_rpow hs.le hsr hp.le).trans_eq
    (by rw [← Real.rpow_mul (div_pos ht hC1).le, inv_mul_cancel₀ hp.ne', Real.rpow_one])
  calc C * s ^ p ≤ C * (t / (C + 1)) := mul_le_mul_of_nonneg_left hpow hC
    _ < (C + 1) * (t / (C + 1)) := mul_lt_mul_of_pos_right (by linarith only []) (div_pos ht hC1)
    _ = t := mul_div_cancel₀ t hC1.ne'

private lemma volume_real_ball_eq (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_center volume x r, show r = r * 1 from (mul_one r).symm,
    Measure.addHaar_ball_mul_of_pos volume 0 hr 1, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_one]; rfl

private lemma volume_real_ball_pos (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private lemma abs_log_div_le_of_sq_bounds {a b η : ℝ} (ha : 0 < a) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hlo : (1 - η) ^ 2 * a ≤ b) (hhi : b ≤ (1 + η) ^ 2 * a) :
    0 < b ∧ |Real.log (b / a)| ≤ 8 * η := by
  have h1m : 0 < 1 - η := by linarith only [hη]
  have hb : 0 < b := lt_of_lt_of_le (mul_pos (sq_pos_of_pos h1m) ha) hlo
  have hlog_hi : Real.log (b / a) ≤ 8 * η := by
    have h1 := Real.log_le_log (div_pos hb ha) ((div_le_iff₀ ha).mpr hhi); rw [Real.log_pow] at h1
    linarith only [h1, Real.log_le_sub_one_of_pos (by linarith only [hη0] : 0 < 1 + η), hη0]
  have hlog_lo : -(8 * η) ≤ Real.log (b / a) := by
    have h1 := Real.log_le_log (sq_pos_of_pos h1m) ((le_div_iff₀ ha).mpr hlo)
    rw [Real.log_pow, show Real.log (1 - η) = -Real.log ((1 - η)⁻¹) by rw [Real.log_inv]; ring]
      at h1
    have h3 : Real.log ((1 - η)⁻¹) ≤ η / (1 - η) := by
      linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr h1m),
        show (1 - η)⁻¹ - 1 = η / (1 - η) by field_simp [h1m.ne']; ring]
    have h4 : η / (1 - η) ≤ 2 * η := by rw [div_le_iff₀ h1m]; nlinarith only [hη0, hη]
    linarith only [h1, h3, h4, hη0]
  exact ⟨hb, abs_le.mpr ⟨hlog_lo, hlog_hi⟩⟩

private lemma setIntegral_norm_le_sqrt_mul_sqrt {F : Type*} [NormedAddCommGroup F]
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} (hs : volume s ≠ ⊤)
    (hf1 : IntegrableOn (fun x ↦ ‖f x‖) s volume)
    (hf2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) s volume) :
    (∫ x in s, ‖f x‖) ≤ Real.sqrt (volume.real s) * Real.sqrt (∫ x in s, ‖f x‖ ^ 2) := by
  have hI1 : 0 ≤ ∫ x in s, ‖f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hI2 : 0 ≤ ∫ x in s, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (∫ x in s, ‖f x‖) ^ 2 ≤ volume.real s * ∫ x in s, ‖f x‖ ^ 2 := by
    by_cases hV0 : volume.real s = 0
    · have hms : volume s = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hV0; exact hV0.resolve_right hs
      simp [Measure.restrict_eq_zero.mpr hms]
    · have hVpos : 0 < volume.real s := lt_of_le_of_ne measureReal_nonneg (Ne.symm hV0)
      let t := (∫ x in s, ‖f x‖) / volume.real s
      have hquad : 0 ≤ ∫ x in s, (‖f x‖ - t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      rw [show (fun x ↦ (‖f x‖ - t) ^ 2) = fun x ↦ (‖f x‖ ^ 2 - 2 * t * ‖f x‖) + t ^ 2 from
          funext fun x ↦ by ring,
        integral_add (hf2.fun_sub (hf1.const_mul _)) (integrableOn_const hs),
        integral_sub hf2 (hf1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul]
        at hquad
      rw [mul_comm]; exact (div_le_iff₀ hVpos).mp (by
        linarith only [hquad, show 2 * t * (∫ x in s, ‖f x‖) - volume.real s * t ^ 2 =
          (∫ x in s, ‖f x‖) ^ 2 / volume.real s by dsimp only [t]; field_simp [hVpos.ne']; ring])
  nlinarith only [hsq, show (Real.sqrt (volume.real s) * Real.sqrt (∫ x in s, ‖f x‖ ^ 2)) ^ 2 =
      volume.real s * ∫ x in s, ‖f x‖ ^ 2 by rw [mul_pow, Real.sq_sqrt measureReal_nonneg,
      Real.sq_sqrt hI2], hI1,
    mul_nonneg (Real.sqrt_nonneg (volume.real s)) (Real.sqrt_nonneg (∫ x in s, ‖f x‖ ^ 2))]

private lemma sqrt_integral_sq_sub_le {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn (fun x ↦ f x ^ 2) s volume)
    (hg : IntegrableOn (fun x ↦ g x ^ 2) s volume)
    (hfg : IntegrableOn (fun x ↦ f x * g x) s volume) :
    |Real.sqrt (∫ x in s, f x ^ 2) - Real.sqrt (∫ x in s, g x ^ 2)| ≤
      Real.sqrt (∫ x in s, (f x - g x) ^ 2) := by
  have htri : ∀ {p q : EuclideanSpace ℝ (Fin d) → ℝ},
      IntegrableOn (fun x ↦ p x ^ 2) s volume → IntegrableOn (fun x ↦ q x ^ 2) s volume →
      IntegrableOn (fun x ↦ p x * q x) s volume → Real.sqrt (∫ x in s, p x ^ 2) ≤
        Real.sqrt (∫ x in s, q x ^ 2) + Real.sqrt (∫ x in s, (p x - q x) ^ 2) := by
    intro p q hp hq hpq
    set A := ∫ x in s, q x ^ 2; set B := ∫ x in s, (p x - q x) ^ 2
    set C := ∫ x in s, q x * (p x - q x)
    have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    have hdiff : IntegrableOn (fun x ↦ (p x - q x) ^ 2) s volume :=
      (show (fun x ↦ (p x - q x) ^ 2) = fun x ↦ (p x ^ 2 - 2 * (p x * q x)) + q x ^ 2 from
        funext fun x ↦ by ring) ▸ (hp.fun_sub (hpq.const_mul 2)).fun_add hq
    have hcross : IntegrableOn (fun x ↦ q x * (p x - q x)) s volume :=
      (show (fun x ↦ q x * (p x - q x)) = fun x ↦ p x * q x - q x ^ 2 from
        funext fun x ↦ by ring) ▸ hpq.fun_sub hq
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * C + B := by
      have hnn : 0 ≤ ∫ x in s, (t * q x + (p x - q x)) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      rwa [show (fun x ↦ (t * q x + (p x - q x)) ^ 2) =
          fun x ↦ (t ^ 2 * q x ^ 2 + (2 * t) * (q x * (p x - q x))) + (p x - q x) ^ 2 from
          funext fun x ↦ by ring,
        integral_add ((hq.const_mul _).fun_add (hcross.const_mul _)) hdiff,
        integral_add (hq.const_mul _) (hcross.const_mul _),
        integral_const_mul, integral_const_mul] at hnn
    have hC_sq : C ^ 2 ≤ A * B := by
      rcases hA.eq_or_lt with hA0 | hApos
      · by_contra hgt; push Not at hgt
        have hC_ne : C ≠ 0 := fun h0 ↦ by
          rw [h0, zero_pow two_ne_zero, ← hA0, zero_mul] at hgt; linarith
        have h := hquad (-(B + 1) / (2 * C))
        rw [← hA0, mul_zero, zero_add,
          show 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) by field_simp [hC_ne]] at h
        linarith only [h]
      · have h := hquad (-C / A)
        rw [show (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A by
          field_simp [hApos.ne']; ring, div_nonneg_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith only [h1]
        · linarith only [h2, hApos]
    have hcs : C ≤ Real.sqrt A * Real.sqrt B := by
      nlinarith only [hC_sq, show (Real.sqrt A * Real.sqrt B) ^ 2 = A * B by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB],
        mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
    have hexp : ∫ x in s, p x ^ 2 = A + 2 * C + B := by
      rw [show (fun x ↦ p x ^ 2) =
          fun x ↦ (q x ^ 2 + 2 * (q x * (p x - q x))) + (p x - q x) ^ 2 from funext fun x ↦ by ring,
        integral_add (hq.fun_add (hcross.const_mul 2)) hdiff,
        integral_add hq (hcross.const_mul 2), integral_const_mul]
    have hle : ∫ x in s, p x ^ 2 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; linarith only [hcs]
    exact (Real.sqrt_le_sqrt hle).trans_eq
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)))
  have h1 := htri hf hg hfg
  have h2 := htri hg hf (by simpa only [mul_comm] using hfg)
  rw [show (∫ x in s, (g x - f x) ^ 2) = ∫ x in s, (f x - g x) ^ 2 from
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

/-- Minkowski-type $L^\infty$ stability for the square root of `harmonicSolidOsc`. -/
theorem sqrt_harmonicSolidOsc_sub_le_of_linf {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E) (h0 : f 0 = g 0)
    (hf : ContinuousOn f (closedBall 0 R)) (hg : ContinuousOn g (closedBall 0 R))
    (hdiff : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |f w - g w| ≤ E) :
    |Real.sqrt (harmonicSolidOsc f R) - Real.sqrt (harmonicSolidOsc g R)| ≤ E := by
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) R)
  have hV : 0 < V := volume_real_ball_pos 0 hR
  have hIf : IntegrableOn (fun w ↦ (f w - f 0) ^ 2) (ball 0 R) volume :=
    (((hf.sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hIg : IntegrableOn (fun w ↦ (g w - g 0) ^ 2) (ball 0 R) volume :=
    (((hg.sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hIfg : IntegrableOn (fun w ↦ (f w - f 0) * (g w - g 0)) (ball 0 R) volume :=
    (((hf.sub continuousOn_const).mul (hg.sub continuousOn_const)).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hId : IntegrableOn (fun w ↦ ((f w - f 0) - (g w - g 0)) ^ 2) (ball 0 R) volume :=
    ((((hf.sub continuousOn_const).sub (hg.sub continuousOn_const)).pow 2).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hd_le : ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) R, ((f w - f 0) - (g w - g 0)) ^ 2 ≤
      V * E ^ 2 := by
    have hmono := setIntegral_mono_on hId (integrableOn_const (C := E ^ 2) measure_ball_lt_top.ne)
      measurableSet_ball fun w hw ↦ by
        rw [h0, show (f w - g 0) - (g w - g 0) = f w - g w by ring, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff w hw) 2
    rwa [setIntegral_const, smul_eq_mul] at hmono
  have hsqrt_le : Real.sqrt (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ((f w - f 0) - (g w - g 0)) ^ 2) ≤ Real.sqrt V * E :=
    (Real.sqrt_le_sqrt hd_le).trans_eq (by rw [Real.sqrt_mul hV.le, Real.sqrt_sq hE])
  rw [harmonicSolidOsc_eq, harmonicSolidOsc_eq, Real.sqrt_mul (inv_nonneg.mpr hV.le),
    Real.sqrt_mul (inv_nonneg.mpr hV.le), ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt V⁻¹ * |Real.sqrt (∫ w in ball 0 R, (f w - f 0) ^ 2) -
          Real.sqrt (∫ w in ball 0 R, (g w - g 0) ^ 2)|
      ≤ Real.sqrt V⁻¹ * (Real.sqrt V * E) :=
          mul_le_mul_of_nonneg_left ((sqrt_integral_sq_sub_le hIf hIg hIfg).trans hsqrt_le)
            (Real.sqrt_nonneg _)
    _ = E := by
          rw [Real.sqrt_inv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hV).ne', one_mul]

/-- Exact dilation invariance
`harmonicSolidOsc (fun y ↦ f (s • y)) R = harmonicSolidOsc f (s * R)`. -/
theorem harmonicSolidOsc_comp_smul (f : EuclideanSpace ℝ (Fin d) → ℝ) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    harmonicSolidOsc (fun y ↦ f (s • y)) R = harmonicSolidOsc f (s * R) := by
  rw [harmonicSolidOsc_eq, harmonicSolidOsc_eq, smul_zero]
  have hint := setIntegral_ball_comp_add_smul (fun y ↦ (f y - f 0) ^ 2) 0 0 hs (r := R)
  simp only [zero_add, smul_zero] at hint
  rw [hint, ← mul_assoc, volume_real_ball_eq 0 hR, volume_real_ball_eq 0 (mul_pos hs hR),
    mul_pow, mul_inv, mul_inv, mul_inv]; ring

/-- Affine value scaling identity for `harmonicSolidOsc`. -/
theorem harmonicSolidOsc_const_mul_sub_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c c₀ R : ℝ) :
    harmonicSolidOsc (fun y ↦ c * (f y - c₀)) R = c ^ 2 * harmonicSolidOsc f R := by
  rw [harmonicSolidOsc_eq, harmonicSolidOsc_eq,
    show (fun y ↦ (c * (f y - c₀) - c * (f 0 - c₀)) ^ 2) =
      fun y ↦ c ^ 2 * (f y - f 0) ^ 2 from funext fun y ↦ by ring, integral_const_mul]; ring

/-- Extract pointwise symmetry and quadratic-form bounds from `IsUniformlyEllipticMatrixField`. -/
theorem elliptic_quad_at {lam : ℝ} {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hA : IsUniformlyEllipticMatrixField lam A U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (A x).IsSymm ∧ (∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), (A x).toQuadraticForm' ξ ≤ lam⁻¹ * ‖ξ‖ ^ 2) := by
  have hA' := isUniformlyEllipticMatrixField_iff.mp hA
  have hq_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∑ i, ∑ j, A x i j * ξ i * ξ j) = (A x).toQuadraticForm' ξ := fun ξ ↦ by
    rw [Matrix.toQuadraticForm'_apply]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hA'.2.2.1 x hx, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · simpa only [hq_eq ξ] using (hA'.2.2.2 x hx ξ).1
  · simpa only [hq_eq ξ] using (hA'.2.2.2 x hx ξ).2

private lemma integral_comp_cle (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ y, g (e y)) = |(LinearMap.det e.toLinearMap)⁻¹| * ∫ x, g x := by
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  let em := e.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map em volume =
      ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| • volume := by
    simpa [em] using Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
  have h1 := integral_map_equiv (μ := volume) em g
  change (∫ y, g y ∂Measure.map em volume) = ∫ x, g (e x) at h1
  rw [← h1, hmap, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Two-sided change-of-variables sandwich and Jacobian determinant bounds for integrals over
$A(x)^{1/2}$-adapted balls. -/
theorem integral_ball_ellipticSqrtCLM_sandwich {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hA : IsUniformlyEllipticMatrixField lam A U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (Real.sqrt lam) ^ d ≤ |(ellipticSqrt (A x)).det|⁻¹ ∧
    |(ellipticSqrt (A x)).det|⁻¹ ≤ (Real.sqrt lam)⁻¹ ^ d ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ}, 0 < r → (∀ y, 0 ≤ f y) →
        IntegrableOn f (ball x ((Real.sqrt lam)⁻¹ * r)) volume →
        |(ellipticSqrt (A x)).det|⁻¹ * (∫ y in ball x (Real.sqrt lam * r), f y) ≤
          (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) r, f (x + ellipticSqrtCLM (A x) w)) ∧
        (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) r, f (x + ellipticSqrtCLM (A x) w)) ≤
          |(ellipticSqrt (A x)).det|⁻¹ * (∫ y in ball x ((Real.sqrt lam)⁻¹ * r), f y) := by
  have hlam : 0 < lam := (isUniformlyEllipticMatrixField_iff.mp hA).1
  obtain ⟨hsymm, hlow, hupp⟩ := elliptic_quad_at hA hx
  let e := (ellipticSqrt (A x)).toEuclideanCLE (ellipticSqrt_det_ne_zero hsymm hlam hlow)
  let J : ℝ := |(ellipticSqrt (A x)).det|⁻¹
  have hJ_eq : |(LinearMap.det e.toLinearMap)⁻¹| = J := by
    rw [show e.toLinearMap = ↑↑e from rfl, Matrix.det_toEuclideanCLE, abs_inv]
  have hJ_pos : 0 < J := by
    dsimp only [J]; rw [← abs_inv]
    exact abs_pos.mpr (inv_ne_zero (ellipticSqrt_det_ne_zero hsymm hlam hlow))
  have he_eq : ∀ w, e w = ellipticSqrtCLM (A x) w := fun w ↦ by
    simp only [e, Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply, ellipticSqrtCLM_def]
  have hsub_in : ∀ {r : ℝ}, 0 < r →
      ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt lam * r) ⊆ e '' ball 0 r :=
    fun {r} _ v hv ↦ ⟨e.symm v, by
      rw [mem_ball_zero_iff] at hv ⊢
      have hlb := sqrt_mul_norm_le_ellipticSqrtCLM hsymm hlam hlow (e.symm v)
      rw [← he_eq, e.apply_symm_apply] at hlb
      exact lt_of_mul_lt_mul_left (hlb.trans_lt hv) (Real.sqrt_pos.mpr hlam).le,
      e.apply_symm_apply v⟩
  have hsub_out : ∀ {r : ℝ}, 0 < r →
      e '' ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ ball 0 ((Real.sqrt lam)⁻¹ * r) := by
    rintro r _ _ ⟨w, hw, rfl⟩; rw [mem_ball_zero_iff] at hw ⊢; rw [he_eq]
    exact (norm_ellipticSqrtCLM_le_inv_sqrt_mul hsymm hlam hlow hupp w).trans_lt
      (mul_lt_mul_of_pos_left hw (inv_pos.mpr (Real.sqrt_pos.mpr hlam)))
  have he_img_open : ∀ r : ℝ, IsOpen (e '' ball (0 : EuclideanSpace ℝ (Fin d)) r) := fun r ↦
    e.toHomeomorph.isOpenMap _ isOpen_ball
  have he_ind : ∀ (r : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) r, g (e w)) = J * ∫ v in e '' ball 0 r, g v := by
    intro r g
    have h1 := integral_comp_cle e (fun v ↦ Set.indicator (e '' ball 0 r) g v)
    have hind : (fun w ↦ Set.indicator (e '' ball 0 r) g (e w)) =
        Set.indicator (ball 0 r) (fun w ↦ g (e w)) := by
      ext w; by_cases hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r
      · rw [Set.indicator_of_mem (Set.mem_image_of_mem e hw), Set.indicator_of_mem hw]
      · have hne : e w ∉ e '' ball 0 r := fun ⟨u, hu, heu⟩ ↦ hw (e.injective heu ▸ hu)
        rw [Set.indicator_of_notMem hne, Set.indicator_of_notMem hw]
    rwa [hind, integral_indicator measurableSet_ball,
      integral_indicator (he_img_open r).measurableSet, hJ_eq] at h1
  have hvol_eq : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      J * volume.real (e '' ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [setIntegral_const, smul_eq_mul] using he_ind 1 (fun _ ↦ (1 : ℝ))
  have hvol1_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_ball_pos 0 zero_lt_one
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hfin_out : volume (ball (0 : EuclideanSpace ℝ (Fin d)) ((Real.sqrt lam)⁻¹ * 1)) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hV_lo : (Real.sqrt lam) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume.real (e '' ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hm := measureReal_mono (hsub_in zero_lt_one)
      (ne_top_of_le_ne_top hfin_out (measure_mono (hsub_out zero_lt_one)))
    rwa [mul_one, volume_real_ball_eq 0 hsq_pos] at hm
  have hV_hi : volume.real (e '' ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      (Real.sqrt lam)⁻¹ ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hm := measureReal_mono (hsub_out zero_lt_one) hfin_out
    rwa [mul_one, volume_real_ball_eq 0 (inv_pos.mpr hsq_pos)] at hm
  have hJ_lo : (Real.sqrt lam) ^ d ≤ J := by
    have h1 : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        J * ((Real.sqrt lam)⁻¹ ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
      conv_lhs => rw [hvol_eq]
      exact mul_le_mul_of_nonneg_left hV_hi hJ_pos.le
    refine le_of_mul_le_mul_right ?_ hvol1_pos
    calc (Real.sqrt lam) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        ≤ (Real.sqrt lam) ^ d * (J * ((Real.sqrt lam)⁻¹ ^ d *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = J * (((Real.sqrt lam) * (Real.sqrt lam)⁻¹) ^ d *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by rw [mul_pow]; ring
      _ = J * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [mul_inv_cancel₀ hsq_pos.ne', one_pow, one_mul]
  have hJ_hi : J ≤ (Real.sqrt lam)⁻¹ ^ d := by
    have h1 : J * ((Real.sqrt lam) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      conv_rhs => rw [hvol_eq]
      exact mul_le_mul_of_nonneg_left hV_lo hJ_pos.le
    refine le_of_mul_le_mul_right ?_ hvol1_pos
    calc J * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        = J * (((Real.sqrt lam)⁻¹ * Real.sqrt lam) ^ d *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          rw [inv_mul_cancel₀ hsq_pos.ne', one_pow, one_mul]
      _ = (Real.sqrt lam)⁻¹ ^ d * (J * ((Real.sqrt lam) ^ d *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by rw [mul_pow]; ring
      _ ≤ (Real.sqrt lam)⁻¹ ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨hJ_lo, hJ_hi, fun f {r} hr hf_nn hf_int ↦ ?_⟩
  let S := (fun v ↦ x + v) '' (e '' ball (0 : EuclideanSpace ℝ (Fin d)) r)
  have hS_open : IsOpen S := (Homeomorph.addLeft x).isOpenMap _ (he_img_open r)
  have hS_eq : (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) r, f (x + ellipticSqrtCLM (A x) w)) =
      J * ∫ y in S, f y := by
    have h1 := he_ind r (fun v ↦ f (x + v))
    simp_rw [← he_eq]; rw [h1]; congr 1
    have hind2 : Set.indicator (e '' ball 0 r) (fun v ↦ f (x + v)) =
        fun v ↦ Set.indicator S f (x + v) := by
      ext v; by_cases hv : v ∈ e '' ball (0 : EuclideanSpace ℝ (Fin d)) r
      · rw [Set.indicator_of_mem hv,
          Set.indicator_of_mem (Set.mem_image_of_mem (fun u ↦ x + u) hv)]
      · have hne : x + v ∉ S := fun ⟨u, hu, hxu⟩ ↦ hv (add_left_cancel hxu ▸ hu)
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hne]
    rw [← integral_indicator (he_img_open r).measurableSet, hind2,
      integral_add_left_eq_self (Set.indicator S f) x, integral_indicator hS_open.measurableSet]
  have hball_in : ball x (Real.sqrt lam * r) ⊆ S := fun y hy ↦
    ⟨y - x, hsub_in hr (by simpa [mem_ball, dist_eq_norm] using hy), add_sub_cancel x y⟩
  have hball_out : S ⊆ ball x ((Real.sqrt lam)⁻¹ * r) := by
    rintro _ ⟨v, hv, rfl⟩; simpa [mem_ball, dist_eq_norm] using hsub_out hr hv
  rw [hS_eq]
  exact ⟨mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hf_int.mono_set hball_out) (ae_of_all _ hf_nn)
        hball_in.eventuallySubset) hJ_pos.le,
    mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hf_int (ae_of_all _ hf_nn) hball_out.eventuallySubset) hJ_pos.le⟩

end SolidOscAndEllipticGeometry

section DoublingAndUpgradedApprox

variable {d : ℕ}

private lemma setIntegral_ball_two_pow_mul_le {u : EuclideanSpace ℝ (Fin d) → ℝ} {N₀ : ℝ}
    (hdoub : HasNormalizedBallL2DoublingOn u 0 1 N₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 2)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : (2 : ℝ) ^ k * r ≤ 1) :
    (∫ y in ball x ((2 : ℝ) ^ k * r), (u y - u x) ^ 2) ≤
      ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ k * ∫ y in ball x r, (u y - u x) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have heq : (2 : ℝ) ^ (m + 1) * r = 2 * ((2 : ℝ) ^ m * r) := by rw [pow_succ]; ring
    have hm_lt : (2 : ℝ) ^ m * r < 1 := by
      linarith only [hk, show 0 < (2 : ℝ) ^ m * r from mul_pos (pow_pos zero_lt_two m) hr, heq]
    have hstep := hdoub.2.2 x (by simpa using hx) ((2 : ℝ) ^ m * r)
      ⟨mul_pos (pow_pos zero_lt_two m) hr, hm_lt⟩
    rw [← heq] at hstep
    calc (∫ y in ball x ((2 : ℝ) ^ (m + 1) * r), (u y - u x) ^ 2)
        ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * N₀) * ∫ y in ball x ((2 : ℝ) ^ m * r), (u y - u x) ^ 2 :=
          hstep
      _ ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * N₀) *
            (((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ m * ∫ y in ball x r, (u y - u x) ^ 2) :=
          mul_le_mul_of_nonneg_left (ih hm_lt.le) (by positivity)
      _ = ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m + 1) * ∫ y in ball x r, (u y - u x) ^ 2 := by
          rw [pow_succ']; ring

private lemma integrableOn_sub_sq_ball {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (ball 0 4)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 2)
    {R : ℝ} (hR : R ≤ 1) : IntegrableOn (fun y ↦ (u y - u x) ^ 2) (ball x R) volume := by
  have hsub : closedBall x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 4 := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    have hxy : ‖y - x‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - x) x
    linarith only [htri, hxy, hx, hR]
  exact (((hu.mono hsub).sub continuousOn_const).pow 2).integrableOn_compact
    (isCompact_closedBall x R) |>.mono_set ball_subset_closedBall

/-- Positivity and upper doubling comparability for `adaptedOsc` under normalized Euclidean
$L^2$ doubling. -/
theorem adaptedOsc_pos_and_doubling {lam N₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsUniformlyEllipticMatrixField lam A (ball 0 4)) (hu : ContinuousOn u (ball 0 4))
    (hdoub : HasNormalizedBallL2DoublingOn u 0 1 N₀)
    (hnc : ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
      ∃ q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u p ≠ u q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 2)
    {r L : ℝ} (hr : 0 < r) (hL1 : 1 ≤ L) (m : ℕ) (hLm : L ≤ (2 : ℝ) ^ m)
    (hr_sm : (2 : ℝ) ^ (m + 2 * Internal.ellipticDyadicShift lam) * r ≤ 1) :
    0 < adaptedOsc A u x r ∧ adaptedOsc A u x (L * r) ≤
      L⁻¹ ^ d * ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m + 2 * Internal.ellipticDyadicShift lam) *
        adaptedOsc A u x r := by
  have hlam : 0 < lam := (isUniformlyEllipticMatrixField_iff.mp hA).1
  have hsq_le1 : Real.sqrt lam ≤ 1 :=
    Real.sqrt_le_one.mpr (isUniformlyEllipticMatrixField_iff.mp hA).2.1
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  set kL := Internal.ellipticDyadicShift lam
  have hk_ge : (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ kL :=
    Internal.inv_sqrt_le_two_pow_ellipticDyadicShift
  obtain ⟨hJ_lo, -, hsand⟩ :=
    integral_ball_ellipticSqrtCLM_sandwich hA (ball_subset_ball (by norm_num) hx)
  set J := |(ellipticSqrt (A x)).det|⁻¹
  have hJ_pos : 0 < J := lt_of_lt_of_le (pow_pos hsq_pos d) hJ_lo
  have h2pow_le1 : (2 : ℝ) ^ (m + 2 * kL) * (Real.sqrt lam * r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le1 hr.le) (by positivity)).trans
      (by simpa only [one_mul] using hr_sm)
  have hL_rad_le :
      (Real.sqrt lam)⁻¹ * (L * r) ≤ (2 : ℝ) ^ (m + 2 * kL) * (Real.sqrt lam * r) := by
    have hinv_le : (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ (2 * kL) * Real.sqrt lam := by
      have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk_ge 2) hsq_pos.le
      rwa [show ((Real.sqrt lam)⁻¹) ^ 2 * Real.sqrt lam = (Real.sqrt lam)⁻¹ by
        field_simp [hsq_pos.ne'], ← pow_mul, mul_comm kL 2] at hmul
    calc (Real.sqrt lam)⁻¹ * (L * r)
        ≤ ((2 : ℝ) ^ (2 * kL) * Real.sqrt lam) * ((2 : ℝ) ^ m * r) :=
          mul_le_mul hinv_le (mul_le_mul_of_nonneg_right hLm hr.le) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (m + 2 * kL) * (Real.sqrt lam * r) := by rw [pow_add]; ring
  have hr_rad_le1 : (Real.sqrt lam)⁻¹ * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hL1)
      (inv_nonneg.mpr hsq_pos.le)).trans (hL_rad_le.trans h2pow_le1)
  have hsq_r_le1 : Real.sqrt lam * r ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (hsq_le1.trans ((one_le_inv₀ hsq_pos).mpr hsq_le1)) hr.le).trans hr_rad_le1
  have hpos_eucl : 0 < ∫ y in ball x (Real.sqrt lam * r), (u y - u x) ^ 2 :=
    setIntegral_ball_sub_sq_pos_of_hasNormalizedBallL2DoublingOn hdoub (by simpa using hu)
      (by simpa using hnc) (by simpa using hx) (mul_pos hsq_pos hr) hsq_r_le1
  obtain ⟨hlo_r, -⟩ := hsand (fun y ↦ (u y - u x) ^ 2) hr (fun _ ↦ sq_nonneg _)
    (integrableOn_sub_sq_ball hu hx hr_rad_le1)
  obtain ⟨-, hhi_Lr⟩ := hsand (fun y ↦ (u y - u x) ^ 2) (mul_pos (by linarith only [hL1]) hr)
    (fun _ ↦ sq_nonneg _) (integrableOn_sub_sq_ball hu hx (hL_rad_le.trans h2pow_le1))
  have hosc_pos : 0 < adaptedOsc A u x r := by
    dsimp only [adaptedOsc]; rw [harmonicSolidOsc_eq, map_zero, add_zero]
    exact mul_pos (inv_pos.mpr (volume_real_ball_pos 0 hr))
      (lt_of_lt_of_le (mul_pos hJ_pos hpos_eucl) hlo_r)
  have hd_big := setIntegral_ball_two_pow_mul_le hdoub hx (mul_pos hsq_pos hr) (m + 2 * kL)
    h2pow_le1
  have hmono_eucl : (∫ y in ball x ((Real.sqrt lam)⁻¹ * (L * r)), (u y - u x) ^ 2) ≤
      ∫ y in ball x ((2 : ℝ) ^ (m + 2 * kL) * (Real.sqrt lam * r)), (u y - u x) ^ 2 :=
    setIntegral_mono_set (integrableOn_sub_sq_ball hu hx h2pow_le1)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (ball_subset_ball hL_rad_le).eventuallySubset
  have hint_le : (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) (L * r),
        (u (x + ellipticSqrtCLM (A x) w) - u x) ^ 2) ≤
      ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m + 2 * kL) *
        ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) r,
          (u (x + ellipticSqrtCLM (A x) w) - u x) ^ 2 :=
    calc _ ≤ J * ∫ y in ball x ((Real.sqrt lam)⁻¹ * (L * r)), (u y - u x) ^ 2 := hhi_Lr
      _ ≤ J * ∫ y in ball x ((2 : ℝ) ^ (m + 2 * kL) * (Real.sqrt lam * r)), (u y - u x) ^ 2 :=
          mul_le_mul_of_nonneg_left hmono_eucl hJ_pos.le
      _ ≤ J * (((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m + 2 * kL) *
            ∫ y in ball x (Real.sqrt lam * r), (u y - u x) ^ 2) :=
          mul_le_mul_of_nonneg_left hd_big hJ_pos.le
      _ = ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m + 2 * kL) *
            (J * ∫ y in ball x (Real.sqrt lam * r), (u y - u x) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo_r (by positivity)
  refine ⟨hosc_pos, ?_⟩
  dsimp only [adaptedOsc]; rw [harmonicSolidOsc_eq, harmonicSolidOsc_eq, map_zero, add_zero]
  rw [show (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (L * r)))⁻¹ =
      L⁻¹ ^ d * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ by
    rw [volume_real_ball_eq 0 (mul_pos (by linarith only [hL1]) hr), volume_real_ball_eq 0 hr,
      mul_pow, mul_inv, mul_inv, mul_inv, inv_pow]; ring]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

/-- Uniform upper bound on `adaptedFreq` from normalized Euclidean $L^2$ doubling. -/
theorem adaptedFreq_le_raw_bound {lam N₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsUniformlyEllipticMatrixField lam A (ball 0 4)) (hu : ContinuousOn u (ball 0 4))
    (hdoub : HasNormalizedBallL2DoublingOn u 0 1 N₀)
    (hnc : ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
      ∃ q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u p ≠ u q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 2) {r : ℝ} (hr : 0 < r)
    (hr_sm : (2 : ℝ) ^ (1 + 2 * Internal.ellipticDyadicShift lam) * r ≤ 1) :
    adaptedFreq A u x r ≤ N₀ + (Internal.ellipticDyadicShift lam : ℝ) * ((d : ℝ) + 2 * N₀) := by
  set kL := Internal.ellipticDyadicShift lam
  obtain ⟨hpos, hdb⟩ := adaptedOsc_pos_and_doubling hA hu hdoub hnc hx hr one_le_two 1
    (by norm_num) hr_sm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  dsimp only [adaptedFreq]; rw [div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)]
  have hrat : adaptedOsc A u x (2 * r) / adaptedOsc A u x r ≤
      (2 : ℝ) ^ (2 * (N₀ + (kL : ℝ) * ((d : ℝ) + 2 * N₀))) := by
    rw [div_le_iff₀ hpos]; refine hdb.trans_eq ?_; congr 1
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast _ (1 + 2 * kL), ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  have hpos2 : 0 < adaptedOsc A u x (2 * r) :=
    (adaptedOsc_pos_and_doubling hA hu hdoub hnc hx (mul_pos zero_lt_two hr) le_rfl 0
      (by norm_num) (by simpa using (show (2 : ℝ) ^ (2 * kL) * (2 * r) ≤ 1 from
        (show (2 : ℝ) ^ (2 * kL) * (2 * r) = (2 : ℝ) ^ (1 + 2 * kL) * r by
          rw [pow_add]; ring) ▸ hr_sm))).1
  calc Real.log (adaptedOsc A u x (2 * r) / adaptedOsc A u x r)
      ≤ Real.log ((2 : ℝ) ^ (2 * (N₀ + (kL : ℝ) * ((d : ℝ) + 2 * N₀)))) :=
        Real.log_le_log (div_pos hpos2 hpos) hrat
    _ = (N₀ + (kL : ℝ) * ((d : ℝ) + 2 * N₀)) * (2 * Real.log 2) := by
        rw [Real.log_rpow zero_lt_two]; ring

/-- Radius monotonicity of `adaptedOsc` up to the volume factor $(r_2 / r_1)^d$. -/
theorem adaptedOsc_mono_le {lam : ℝ} {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hA : IsUniformlyEllipticMatrixField lam A (ball 0 4))
    (hu : ContinuousOn u (ball 0 4)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 2)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : (Real.sqrt lam)⁻¹ * r₂ ≤ 1) :
    adaptedOsc A u x r₁ ≤ (r₂ / r₁) ^ d * adaptedOsc A u x r₂ := by
  have hlam : 0 < lam := (isUniformlyEllipticMatrixField_iff.mp hA).1
  obtain ⟨hsymm, hlow, hupp⟩ := elliptic_quad_at hA (ball_subset_ball (by norm_num) hx)
  have hmaps : MapsTo (fun w ↦ x + ellipticSqrtCLM (A x) w) (closedBall 0 r₂) (ball 0 4) := by
    intro w hw; rw [mem_ball_zero_iff] at hx ⊢
    have hAw' : ‖ellipticSqrtCLM (A x) w‖ ≤ 1 :=
      ((norm_ellipticSqrtCLM_le_inv_sqrt_mul hsymm hlam hlow hupp w).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) (by positivity))).trans hr₂
    exact (norm_add_le x _).trans_lt (by linarith only [hx, hAw'])
  have hint2 : IntegrableOn (fun w ↦ (u (x + ellipticSqrtCLM (A x) w) - u x) ^ 2)
      (ball 0 r₂) volume :=
    ((((hu.comp (continuousOn_const.add (ellipticSqrtCLM (A x)).continuous.continuousOn) hmaps).sub
      continuousOn_const).pow 2).integrableOn_compact (isCompact_closedBall 0 r₂)).mono_set
        ball_subset_closedBall
  have hmono := setIntegral_mono_set hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)
    (ball_subset_ball h12).eventuallySubset
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  dsimp only [adaptedOsc]; rw [harmonicSolidOsc_eq, harmonicSolidOsc_eq, map_zero, add_zero]
  rw [show (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r₁))⁻¹ =
      (r₂ / r₁) ^ d * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r₂))⁻¹ by
    rw [volume_real_ball_eq 0 hr₁, volume_real_ball_eq 0 hr₂_pos, div_pow]
    have hV1 : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (volume_real_ball_pos 0 zero_lt_one).ne'
    have hr₁_ne := pow_ne_zero d hr₁.ne'; have hr₂_ne := pow_ne_zero d hr₂_pos.ne'
    field_simp [hV1, hr₁_ne, hr₂_ne], mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (volume_real_ball_pos 0 hr₂_pos).le))
    (by positivity)

private lemma norm_le_of_holder_and_l2_pow {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} {y : EuclideanSpace ℝ (Fin d)}
    {δ β L E₀ ε p₁ : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hL : 0 ≤ L) (hE₀ : 0 ≤ E₀)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ < 1)
    (hf_cont : ContinuousOn f (ball y δ))
    (hhol : ∀ z ∈ ball y δ, ‖f y - f z‖ ≤ L * ε ^ p₁ * ‖y - z‖ ^ β)
    (hl2 : ∫ z in ball y δ, ‖f z‖ ^ 2 ≤ (E₀ * ε) ^ 2) :
    ‖f y‖ ≤ (L * δ ^ β +
        (Real.sqrt (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * δ ^ d))⁻¹ * E₀) *
      ε ^ ((2 * β + (d : ℝ) * p₁) / ((d : ℝ) + 2 * β)) := by
  let vol1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol1_pos : 0 < vol1 := volume_real_ball_pos 0 zero_lt_one
  have hdenom_pos : (0 : ℝ) < (d : ℝ) + 2 * β := by positivity
  have hq_pos : 0 < (2 * β + (d : ℝ) * p₁) / ((d : ℝ) + 2 * β) := by positivity
  have hfbdd : ∀ z ∈ ball y δ, ‖f z‖ ≤ ‖f y‖ + L * ε ^ p₁ * δ ^ β := fun z hz ↦ by
    have hlt : ‖y - z‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hz).le
    have h1 : ‖f y - f z‖ ≤ L * ε ^ p₁ * δ ^ β := (hhol z hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hlt hβ.le) (by positivity))
    have htri := norm_sub_norm_le (f z) (f y); rw [norm_sub_rev] at htri; linarith only [h1, htri]
  have hint_ball : ∀ r : ℝ, r ≤ δ → IntegrableOn (fun z ↦ ‖f z‖) (ball y r) volume ∧
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (ball y r) volume := fun r hr ↦ by
    have hsub := ball_subset_ball (x := y) hr
    refine ⟨IntegrableOn.of_bound measure_ball_lt_top
        ((hf_cont.mono hsub).norm.aestronglyMeasurable measurableSet_ball)
        (‖f y‖ + L * ε ^ p₁ * δ ^ β) ?_, IntegrableOn.of_bound measure_ball_lt_top
        (((hf_cont.mono hsub).norm.pow 2).aestronglyMeasurable measurableSet_ball)
        ((‖f y‖ + L * ε ^ p₁ * δ ^ β) ^ 2) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_eq_abs, abs_norm]; exact hfbdd z (hsub hz)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfbdd z (hsub hz)) 2
  rcases hε0.eq_or_lt with rfl | hε_pos
  · have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z ↦ sq_nonneg ‖f z‖)
      (hint_ball δ le_rfl).2).mp (le_antisymm (by simpa using hl2)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [Measure.eqOn_open_of_ae_eq (hae.mono fun z hz ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
      isOpen_ball hf_cont continuousOn_const (mem_ball_self hδ), norm_zero,
      Real.zero_rpow hq_pos.ne', mul_zero]
  · let t : ℝ := ε ^ (2 * (1 - p₁) / ((d : ℝ) + 2 * β)); let r : ℝ := δ * t
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hε_pos _
    have hr_pos : 0 < r := mul_pos hδ ht_pos
    have hr_leδ : r ≤ δ := mul_le_of_le_one_right hδ.le
      (Real.rpow_le_one hε0 hε1 (div_nonneg (by linarith only [hp₁1]) hdenom_pos.le))
    have hsub : ball y r ⊆ ball y δ := ball_subset_ball hr_leδ
    have hpw : ∀ z ∈ ball y r, ‖f y‖ ≤ L * ε ^ p₁ * r ^ β + ‖f z‖ := fun z hz ↦ by
      have hdist : ‖y - z‖ ≤ r := by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hz).le
      have h1 := (hhol z (hsub hz)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hβ.le) (by positivity))
      linarith only [h1, norm_le_norm_sub_add (f y) (f z)]
    have hVr_pos : 0 < volume.real (ball y r) := volume_real_ball_pos y hr_pos
    have hVr_eq : volume.real (ball y r) = vol1 * δ ^ d * t ^ d := by
      rw [volume_real_ball_eq y hr_pos]; dsimp only [r, vol1]; rw [mul_pow]; ring
    have hmono := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      ((integrableOn_const (C := L * ε ^ p₁ * r ^ β) measure_ball_lt_top.ne).fun_add
        (hint_ball r hr_leδ).1) measurableSet_ball hpw
    rw [setIntegral_const, smul_eq_mul,
      integral_add (integrableOn_const measure_ball_lt_top.ne) (hint_ball r hr_leδ).1,
      setIntegral_const, smul_eq_mul] at hmono
    have hl2_r : ∫ z in ball y r, ‖f z‖ ^ 2 ≤ (E₀ * ε) ^ 2 :=
      (setIntegral_mono_set (hint_ball δ le_rfl).2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        hsub.eventuallySubset).trans hl2
    have hI1_le : ∫ z in ball y r, ‖f z‖ ≤ Real.sqrt (volume.real (ball y r)) * (E₀ * ε) :=
      (setIntegral_norm_le_sqrt_mul_sqrt measure_ball_lt_top.ne (hint_ball r hr_leδ).1
        (hint_ball r hr_leδ).2).trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hl2_r).trans_eq
          (Real.sqrt_sq (mul_nonneg hE₀ hε0))) (Real.sqrt_nonneg _))
    have hdiv : ‖f y‖ ≤
        L * (ε ^ p₁ * r ^ β) + E₀ * ((Real.sqrt (volume.real (ball y r)))⁻¹ * ε) := by
      set Vr := volume.real (ball y r)
      have hmul : Vr * (Real.sqrt Vr)⁻¹ = Real.sqrt Vr := by
        calc Vr * (Real.sqrt Vr)⁻¹ = Real.sqrt Vr * Real.sqrt Vr * (Real.sqrt Vr)⁻¹ := by
              rw [Real.mul_self_sqrt hVr_pos.le]
          _ = Real.sqrt Vr := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hVr_pos).ne' _
      refine le_of_mul_le_mul_left ?_ hVr_pos
      rw [mul_add, show Vr * (E₀ * ((Real.sqrt Vr)⁻¹ * ε)) =
        (Vr * (Real.sqrt Vr)⁻¹) * (E₀ * ε) by ring, hmul]
      linarith only [hmono, hI1_le,
        show Vr * (L * (ε ^ p₁ * r ^ β)) = Vr * (L * ε ^ p₁ * r ^ β) by ring]
    have hexp1 : ε ^ p₁ * r ^ β = δ ^ β * ε ^ ((2 * β + (d : ℝ) * p₁) / ((d : ℝ) + 2 * β)) := by
      rw [show r ^ β = δ ^ β * t ^ β from Real.mul_rpow hδ.le ht_pos.le,
        show t ^ β = ε ^ (2 * (1 - p₁) * β / ((d : ℝ) + 2 * β)) by
          dsimp only [t]; rw [← Real.rpow_mul hε0]; congr 1; ring,
        mul_left_comm, ← Real.rpow_add hε_pos]; congr 2; field_simp [hdenom_pos.ne']; ring
    have hexp2 : (Real.sqrt (volume.real (ball y r)))⁻¹ * ε =
        (Real.sqrt (vol1 * δ ^ d))⁻¹ * ε ^ ((2 * β + (d : ℝ) * p₁) / ((d : ℝ) + 2 * β)) := by
      have htd : Real.sqrt (t ^ d) = ε ^ ((d : ℝ) * (1 - p₁) / ((d : ℝ) + 2 * β)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t d, ← Real.rpow_mul ht_pos.le]
        dsimp only [t]; rw [← Real.rpow_mul hε0]; congr 1; ring
      rw [hVr_eq, Real.sqrt_mul (by positivity), htd, mul_inv, mul_assoc, ← Real.rpow_neg hε0]
      congr 1; conv_lhs => arg 2; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε_pos]; congr 1; field_simp [hdenom_pos.ne']; ring
    rw [hexp1, hexp2] at hdiv; linarith only [hdiv]

private lemma exists_harmonic_of_energyFormH1_eq_zero {n : ℕ} {R₁ : ℝ}
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 R₁) (w : W1p volume B 2)
    (hw_eq : ∀ v : W1p0 volume B 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 w
        (v : W1p volume B 2) = 0) :
    ∃ h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HarmonicOnNhd h₀ (ball 0 R₁) ∧
      (W1p.value w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict B] h₀ ∧
      (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict B] ∇ h₀ := by
  have h1_coerc (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix _ _ ℝ) ξ) := by
    have h1 := toQuadraticForm'_one (n := Fin (n + 1)) ξ
    rw [Matrix.toQuadraticForm'_apply] at h1; rw [h1, one_mul]
  obtain ⟨h₀, hh₀_cd, hw_val, hw_grad, hh₀_div⟩ :=
    UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero
      (Omega := B) (A := 1) zero_lt_one h1_coerc hw_eq
  refine ⟨h₀, fun x hx ↦ ⟨(hh₀_cd.of_le (by simp)).contDiffAt (B.isOpen.mem_nhds (hB ▸ hx)),
    ?_⟩, hw_val, hw_grad⟩
  filter_upwards [B.isOpen.mem_nhds (hB ▸ hx)] with z hz
  have hh₀_2 : ContDiffOn ℝ 2 h₀ B := hh₀_cd.of_le (by simp)
  rw [show Δ h₀ z = divMatrixGradient (fun _ ↦ 1) h₀ z by
    rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hh₀_2 hz,
      laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
        (((hh₀_2.fderiv_of_isOpen B.isOpen (by norm_num)).differentiableOn
          one_ne_zero).differentiableAt (B.isOpen.mem_nhds hz))]
    simp [Matrix.one_apply], hh₀_div z hz, Pi.zero_apply]

private lemma exists_h1_and_holder_grad_bound {n : ℕ}
    {lam₁ α r₂ R₁ R₂ : ℝ} (hlam : 0 < lam₁) (hα0 : 0 < α) (hα1 : α < 1)
    (_ : 0 < r₂) (hr₂R₁ : r₂ < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ C_sch : ℝ, 0 < C_sch ∧
      ∀ (A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        IsUniformlyEllipticMatrixField lam₁ A (ball 0 R₂) →
        HasHolderMatrixBound α 1 A (ball 0 R₂) → IsWeakDivFormSolutionOn A v (ball 0 R₂) →
        IntegrableOn (fun w ↦ (v w - v 0) ^ 2) (ball 0 R₂) volume →
        let S : ℝ := Real.sqrt
          (∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₂, (v w - v 0) ^ 2)
        (∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ v w‖ ^ 2 ≤ C_sch ^ 2 * S ^ 2) ∧
        (∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₂,
          ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₂,
            ‖∇ v y₁ - ∇ v y₂‖ ≤ C_sch * S * ‖y₁ - y₂‖ ^ α) := by
  obtain ⟨C_cac, hC_cac_pos, hC_cac⟩ :=
    exists_setIntegral_ball_norm_gradient_sq_le_divergence (ι := Fin (n + 1))
  let R_mid : ℝ := (R₁ + R₂) / 2; let R_th : ℝ := (R₁ - r₂) / 2
  have hR₁_mid : R₁ < R_mid := by dsimp only [R_mid]; linarith only [hR₁₂]
  have hRmid_2 : R_mid < R₂ := by dsimp only [R_mid]; linarith only [hR₁₂]
  have hRth_pos : 0 < R_th := by dsimp only [R_th]; linarith only [hr₂R₁]
  let αNN : ℝ≥0 := ⟨α, hα0.le⟩; let KaNN : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) ^ 2 * 1
  obtain ⟨C_sc, hC_sc_nn, hC_sc⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) (α := αNN) (NNReal.coe_pos.mp hα0) (NNReal.coe_lt_one.mp hα1)
      (lam := lam₁) (Lam := lam₁⁻¹) (M := (KaNN : ℝ) * R_th ^ (αNN : ℝ))
  let C₁ : ℝ := Real.sqrt (2 * ((2 * lam₁⁻¹ / lam₁) ^ 2 + 1)) * (C_cac / (R_mid - R₁))
  let C₂ : ℝ := C_sc * R_th ^ (-(((n : ℝ) + 1) / 2 + α)) * C₁
  let C_sch : ℝ := max 1 (max C₁ C₂)
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hC_cac_pos.le (sub_pos.mpr hR₁_mid).le)
  refine ⟨C_sch, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun A v hA_ell hA_hol hsol hv_int ↦ ?_⟩
  intro S; have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  let v₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦ v w - v 0
  have hv₀_sol : IsWeakDivFormSolutionOn A v₀ (ball 0 R₂) := by
    simpa [v₀, sub_eq_add_neg] using hsol.add_const (-v 0)
  have hgv₀ : ∇ v₀ = ∇ v := by
    funext x; refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_gradient_left, inner_gradient_left, fderiv_sub_const (v 0)]
  let B_mid : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R_mid, isOpen_ball⟩
  obtain ⟨u_mid, hu_val, hu_grad, -, hu_w1p0⟩ :=
    exists_w1p_of_isWeakDivFormSolutionOn (B := B_mid) hv₀_sol hA_ell hA_hol.continuousOn_entry
      (isCompact_closedBall 0 R_mid) ball_subset_closedBall (closedBall_subset_ball hRmid_2)
  have hA_meas : AEStronglyMeasurable A (volume.restrict B_mid) :=
    ContinuousOn.aestronglyMeasurable (β := Fin (n + 1) → Fin (n + 1) → ℝ)
      ((continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        hA_hol.continuousOn_entry i j).mono (ball_subset_ball hRmid_2.le))
      B_mid.isOpen.measurableSet
  have hcacc := hC_cac (mu := volume) (Omega := B_mid) (a := A) (lam := lam₁) (Lam := lam₁⁻¹)
    (F := 0) (u := u_mid) (x₀ := 0) (r := R₁) (R := R_mid)
    (hA_ell.uniformlyEllipticOn.mono_set (ball_subset_ball hRmid_2.le)) hA_meas
    MemLp.zero (fun w ↦ by simpa using hu_w1p0 w) hR₁_mid subset_rfl
  have hgrad_R1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ v x‖ ^ 2 ≤
      C₁ ^ 2 * S ^ 2 := by
    have hlhs : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖W1p.gradient u_mid x‖ ^ 2 =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ v x‖ ^ 2 :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hR₁_mid.le)
        (hu_grad.mono fun x hx ↦ by dsimp only; rw [hx, hgv₀]))
    have hmono_v : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mid,
        W1p.value u_mid x ^ 2 ≤ S ^ 2 := by
      have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mid, W1p.value u_mid x ^ 2 =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mid, (v x - v 0) ^ 2 :=
        integral_congr_ae (hu_val.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [heq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set hv_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ball_subset_ball hRmid_2.le).eventuallySubset
    rw [hlhs, show 2 * ((2 * lam₁⁻¹ / lam₁) ^ 2 + 1) * (C_cac / (R_mid - R₁)) ^ 2 = C₁ ^ 2 by
      dsimp only [C₁]; rw [mul_pow, Real.sq_sqrt (by positivity)]] at hcacc
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero,
      add_zero] at hcacc
    exact hcacc.trans (mul_le_mul_of_nonneg_left hmono_v (sq_nonneg C₁))
  let B_R1 : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R₁, isOpen_ball⟩
  obtain ⟨u1, -, hu1_grad, hu1_test, -⟩ :=
    exists_w1p_of_isWeakDivFormSolutionOn (B := B_R1) hsol hA_ell hA_hol.continuousOn_entry
      (isCompact_closedBall 0 R₁) ball_subset_closedBall (closedBall_subset_ball hR₁₂)
  have hthick_sub : thickening R_th (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₂) ⊆
      (B_R1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx; change x ∈ ball 0 R₁; rw [mem_ball]
    dsimp only [R_th] at hxy; linarith only [dist_triangle x y 0, hxy, mem_closedBall.mp hy, hr₂R₁]
  have hsch := hC_sc (Omega := B_R1) (u := u1) (a := A) (G := 0) (Ka := KaNN) (KG := 0)
    (S := closedBall 0 r₂) (R := R_th)
    (hA_ell.uniformlyEllipticOn.mono_set (closedBall_subset_ball (hr₂R₁.trans hR₁₂)))
    ((hA_hol.holderOnWith_matrixBilinearForm (α := αNN) (M := 1)).mono
      (hthick_sub.trans (ball_subset_ball hR₁₂.le)))
    (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) le_rfl
    (fun φ ↦ by simpa using hu1_test φ) hRth_pos hthick_sub
  have hgrad_norm : ‖W1p.gradient u1‖ ≤ C₁ * S := by
    have hsq : ‖W1p.gradient u1‖ ^ 2 ≤ (C₁ * S) ^ 2 := by
      have heq : ∫ x in B_R1, ‖W1p.gradient u1 x‖ ^ 2 =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ v x‖ ^ 2 :=
        integral_congr_ae (hu1_grad.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, heq, mul_pow]; exact hgrad_R1
    nlinarith only [hsq, norm_nonneg (W1p.gradient u1), mul_nonneg hC₁_nn hS_nn]
  have hgv_cont : ContinuousOn (∇ v) (ball 0 R₂) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hpr_eq : EqOn (TauCeti.MeasureTheory.preciseRepresentative volume
      (W1p.gradient u1 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
      (∇ v) (ball 0 R₁) := by
    have : IsFiniteMeasure (volume.restrict (B_R1 : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.gradient u1)).integrable one_le_two))
      hu1_grad (hgv_cont.mono (ball_subset_ball hR₁₂.le))
  refine ⟨hgrad_R1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC₁_nn ((le_max_left _ _).trans (le_max_right _ _)) 2) (sq_nonneg S)),
    fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hdist := holderOnWith_iff_dist_le.mp hsch y₁ hy₁ y₂ hy₂
  rw [hpr_eq (closedBall_subset_ball hr₂R₁ hy₁), hpr_eq (closedBall_subset_ball hr₂R₁ hy₂),
    dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hC_sc_nn (by positivity))] at hdist
  have hconst_le : C_sc * ((0 : ℝ≥0) +
      R_th ^ (-(((n : ℝ) + 1) / 2 + αNN)) * ‖W1p.gradient u1‖) ≤ C_sch * S := by
    have h1 : C_sc * ((0 : ℝ≥0) + R_th ^ (-(((n : ℝ) + 1) / 2 + αNN)) * ‖W1p.gradient u1‖) ≤
        C₂ * S := by
      dsimp only [C₂, αNN]; rw [NNReal.coe_zero, zero_add]
      calc C_sc * (R_th ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u1‖)
          ≤ C_sc * (R_th ^ (-(((n : ℝ) + 1) / 2 + α)) * (C₁ * S)) := by gcongr
        _ = C_sc * R_th ^ (-(((n : ℝ) + 1) / 2 + α)) * C₁ * S := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hS_nn)
  exact hdist.trans (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (norm_nonneg _) α))

private lemma exists_frozen_w1p_harmonic {n : ℕ} {lam₁ α R₁ R₂ ε : ℝ}
    (hα0 : 0 < α) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hε0 : 0 ≤ ε)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_ell : IsUniformlyEllipticMatrixField lam₁ A (ball 0 R₂))
    (hA_hol : HasHolderMatrixBound α ε A (ball 0 R₂))
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 R₁) (u1 : W1p volume B 2)
    (hu1_test : ∀ φ : TestFunction B ℝ ⊤,
      energyFormH1 A 0 0 u1 (W1p.ofTestFunctionₗ volume B 2 φ) = 0) :
    ∃ w : W1p volume B 2, ‖W1p.value (u1 - w)‖ ≤ 2 * R₁ * ‖W1p.gradient (u1 - w)‖ ∧
      (∀ ψ : W1p0 volume B 2, energyFormH1 (fun _ ↦ A 0) 0 0 w (ψ : W1p volume B 2) = 0) ∧
      lam₁ * ‖W1p.gradient (u1 - w)‖ ≤
        R₁ ^ α * (((n + 1 : ℕ) : ℝ) ^ 2 * ε * ‖W1p.gradient u1‖) := by
  let αNN : ℝ≥0 := ⟨α, hα0.le⟩; let εNN : ℝ≥0 := ⟨ε, hε0⟩
  let KaNN : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) ^ 2 * εNN
  obtain ⟨w, huw_mem, hw_eq, hw_est⟩ :=
    (hA_ell.uniformlyEllipticOn).exists_sub_mem_w1p0Submodule_mul_norm_gradient_sub_le
      (Omega := B) (B := B) (G := 0) (x₀ := 0) (r := R₁) (α := αNN) (Ka := KaNN) (KG := 0)
      (mem_ball_self (hR₁.trans hR₁₂)) (NNReal.coe_pos.mp hα0)
      ((hA_hol.holderOnWith_matrixBilinearForm (α := αNN) (M := εNN)).mono
        (ball_subset_ball hR₁₂.le))
      (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) le_rfl hB.le (u := u1) (f := 0)
      (fun φ ↦ by
        rw [hu1_test φ]
        simp only [Pi.zero_apply, inner_zero_left, zero_mul, integral_zero, add_zero])
      MemLp.zero
  rw [W1p.restrictL_self] at huw_mem hw_est
  have hKa_coe : (KaNN : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 2 * ε := by
    dsimp only [KaNN, εNN]; push_cast; rfl
  exact ⟨w, W1p.norm_value_le_mul_norm_gradient_of_subset_ball (c := 0) (R := R₁) hB.le huw_mem,
    hw_eq, hw_est.trans_eq (by
      simp only [NNReal.coe_zero, zero_mul, add_zero, MemLp.toLp_zero, norm_zero, mul_zero,
        hKa_coe]; rfl)⟩

private lemma exists_frozen_harmonic {n : ℕ}
    {lam₁ α R₁ R₂ ε S C_sch : ℝ} (hlam : 0 < lam₁) (hα0 : 0 < α)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hε0 : 0 ≤ ε) (_ : ε ≤ 1) (hS : 0 ≤ S) (hC_sch : 0 < C_sch)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hA0 : A 0 = 1) (hA_ell : IsUniformlyEllipticMatrixField lam₁ A (ball 0 R₂))
    (hA_hol : HasHolderMatrixBound α ε A (ball 0 R₂))
    (hsol : IsWeakDivFormSolutionOn A v (ball 0 R₂))
    (hH1_v : ∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ v w‖ ^ 2 ≤
      C_sch ^ 2 * S ^ 2) :
    let C_grad : ℝ := lam₁⁻¹ * R₁ ^ α * ((n + 1 : ℕ) : ℝ) ^ 2 * C_sch
    let VR1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁)
    ∃ h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      HarmonicOnNhd h₀ (ball 0 R₁) ∧ IntegrableOn (∇ h₀) (ball 0 R₁) volume ∧
      IntegrableOn (fun x ↦ (v x - h₀ x) ^ 2) (ball 0 R₁) volume ∧
      IntegrableOn (fun x ↦ ‖∇ v x - ∇ h₀ x‖ ^ 2) (ball 0 R₁) volume ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, (v x - h₀ x) ^ 2 ≤
        (2 * R₁ * C_grad * ε * S) ^ 2) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ v x - ∇ h₀ x‖ ^ 2 ≤
        (C_grad * ε * S) ^ 2) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ h₀ x‖ ≤
        Real.sqrt VR1 * (C_sch + C_grad) * S) := by
  intro C_grad VR1
  let BR1 : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R₁, isOpen_ball⟩
  obtain ⟨u1, hu1_val, hu1_grad, hu1_test, -⟩ :=
    exists_w1p_of_isWeakDivFormSolutionOn (B := BR1) hsol hA_ell hA_hol.continuousOn_entry
      (isCompact_closedBall 0 R₁) ball_subset_closedBall (closedBall_subset_ball hR₁₂)
  obtain ⟨w, hpoinc, hw_eq, hest⟩ :=
    exists_frozen_w1p_harmonic hα0 hR₁ hR₁₂ hε0 hA_ell hA_hol rfl u1 hu1_test
  rw [hA0] at hw_eq
  obtain ⟨h₀, hh₀_harm, hw_val, hw_grad⟩ := exists_harmonic_of_energyFormH1_eq_zero rfl w hw_eq
  have hu1_norm : ‖W1p.gradient u1‖ ≤ C_sch * S := by
    have hsq : ‖W1p.gradient u1‖ ^ 2 ≤ (C_sch * S) ^ 2 := by
      have heq : ∫ x in BR1, ‖W1p.gradient u1 x‖ ^ 2 =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ v x‖ ^ 2 :=
        integral_congr_ae (hu1_grad.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, heq, mul_pow]; exact hH1_v
    nlinarith only [hsq, norm_nonneg (W1p.gradient u1), mul_nonneg hC_sch.le hS]
  have hgrad_diff_norm : ‖W1p.gradient (u1 - w)‖ ≤ C_grad * ε * S := by
    have h1 := hest.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu1_norm (by positivity)) (by positivity))
    exact ((le_div_iff₀' hlam).mpr h1).trans_eq (by dsimp only [C_grad, div_eq_mul_inv]; ring)
  have hval_diff_norm : ‖W1p.value (u1 - w)‖ ≤ 2 * R₁ * C_grad * ε * S :=
    hpoinc.trans ((mul_le_mul_of_nonneg_left hgrad_diff_norm (by positivity)).trans_eq (by ring))
  have hsub_grad_ae : W1p.gradient (u1 - w) =ᵐ[volume.restrict (ball 0 R₁)]
      fun x ↦ ∇ v x - ∇ h₀ x := by
    filter_upwards [W1p.gradient_sub_ae u1 w, hu1_grad, hw_grad] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hsub_val_ae : W1p.value (u1 - w) =ᵐ[volume.restrict (ball 0 R₁)] fun x ↦ v x - h₀ x := by
    filter_upwards [W1p.value_sub_ae u1 w, hu1_val, hw_val] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have : IsFiniteMeasure (volume.restrict (BR1 : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgh₀_int : IntegrableOn (∇ h₀) (ball 0 R₁) volume :=
    ((Lp.memLp (W1p.gradient w)).integrable one_le_two).congr hw_grad
  refine ⟨h₀, hh₀_harm, hgh₀_int,
    ((Lp.memLp (W1p.value (u1 - w))).ae_eq hsub_val_ae).integrable_sq,
    ((Lp.memLp (W1p.gradient (u1 - w))).ae_eq hsub_grad_ae).norm.integrable_sq, ?_, ?_, ?_⟩
  · have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, (v x - h₀ x) ^ 2 =
        ∫ x in BR1, W1p.value (u1 - w) x ^ 2 :=
      (integral_congr_ae (hsub_val_ae.mono fun x hx ↦ by rw [hx])).symm
    rw [heq, W1p.integral_value_sq_eq_norm_value_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hval_diff_norm 2
  · have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁,
        ‖∇ v x - ∇ h₀ x‖ ^ 2 = ∫ x in BR1, ‖W1p.gradient (u1 - w) x‖ ^ 2 :=
      (integral_congr_ae (hsub_grad_ae.mono fun x hx ↦ by rw [hx])).symm
    rw [heq, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hgrad_diff_norm 2
  · have hnorm_w : ‖W1p.gradient w‖ ≤ (C_sch + C_grad) * S := by
      rw [show W1p.gradient w = W1p.gradient u1 - W1p.gradient (u1 - w) by
        rw [map_sub, sub_sub_cancel]]
      calc ‖W1p.gradient u1 - W1p.gradient (u1 - w)‖
          ≤ ‖W1p.gradient u1‖ + ‖W1p.gradient (u1 - w)‖ := norm_sub_le _ _
        _ ≤ C_sch * S + C_grad * ε * S := add_le_add hu1_norm hgrad_diff_norm
        _ ≤ C_sch * S + C_grad * 1 * S := by gcongr
        _ = (C_sch + C_grad) * S := by ring
    have heq_w : ∫ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁, ‖∇ h₀ z‖ ^ 2 =
        ‖W1p.gradient w‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact (integral_congr_ae (hw_grad.mono fun z hz ↦ by rw [hz])).symm
    have hcs := setIntegral_norm_le_sqrt_mul_sqrt measure_ball_lt_top.ne
      hgh₀_int.norm ((Lp.memLp (W1p.gradient w)).ae_eq hw_grad).norm.integrable_sq
    rw [heq_w, Real.sqrt_sq (norm_nonneg _)] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_left hnorm_w (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- **Upgraded frozen-coefficient harmonic approximation at general radii**:
for $d \ge 2$, $\lambda_1 \in (0, 1]$, $\alpha \in (0, 1)$, and radii $0 < r_0 < r_1 < R_1 < R_2$,
produces a harmonic approximation $h$ on $B_{R_1}(0)$ with $h(0) = v(0)$,
$C^1(\overline{B_{r_1}})$ gradient error $O(\varepsilon^{2\alpha/(d+2\alpha)} S)$, and strictly
improved $L^\infty(\overline{B_{r_0}})$ error
$O(\varepsilon^{(2 + d \cdot 2\alpha/(d+2\alpha))/(d+2)} S)$. -/
theorem exists_upgraded_harmonic_approx (hd : 2 ≤ d)
    {lam₁ α r₀ r₁ R₁ R₂ : ℝ} (hlam : 0 < lam₁) (_ : lam₁ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁R₁ : r₁ < R₁) (hR₁₂ : R₁ < R₂) :
    let p₁ : ℝ := 2 * α / ((d : ℝ) + 2 * α)
    let q : ℝ := (2 + (d : ℝ) * p₁) / ((d : ℝ) + 2)
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
        ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (v : EuclideanSpace ℝ (Fin d) → ℝ),
          A 0 = 1 → IsUniformlyEllipticMatrixField lam₁ A (ball 0 R₂) →
          HasHolderMatrixBound α ε A (ball 0 R₂) → IsWeakDivFormSolutionOn A v (ball 0 R₂) →
          IntegrableOn (fun w ↦ (v w - v 0) ^ 2) (ball 0 R₂) volume →
          let S : ℝ := Real.sqrt
            (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) R₂, (v w - v 0) ^ 2)
          ∃ h : EuclideanSpace ℝ (Fin d) → ℝ,
            HarmonicOnNhd h (ball 0 R₁) ∧ h 0 = v 0 ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀, |v y - h y| ≤ C_up * ε ^ q * S) ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁,
              ‖∇ v y - ∇ h y‖ ≤ C_up * ε ^ p₁ * S) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  intro p₁ q
  let r₂ : ℝ := (r₁ + R₁) / 2; let δ₁ : ℝ := r₂ - r₁; let δ₀ : ℝ := r₁ - r₀
  have hr₁_pos : 0 < r₁ := hr₀.trans hr₀₁
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith only [hr₁_pos, hr₁R₁]
  have hr₂R₁ : r₂ < R₁ := by dsimp only [r₂]; linarith only [hr₁R₁]
  have hR₁_pos : 0 < R₁ := hr₁_pos.trans hr₁R₁
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁, r₂]; linarith only [hr₁R₁]
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith only [hr₀₁]
  obtain ⟨C_sch, hC_sch_pos, hsch⟩ :=
    exists_h1_and_holder_grad_bound (n := n) hlam hα0 hα1 hr₂_pos hr₂R₁ hR₁₂
  obtain ⟨C_h2, hC_h2⟩ := exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
    (E := EuclideanSpace ℝ (Fin (n + 1))) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (μ := volume) 0 (r := r₂) (R := R₁) hr₂R₁
  let vol1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  let VR1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁)
  let C_grad : ℝ := lam₁⁻¹ * R₁ ^ α * ((n + 1 : ℕ) : ℝ) ^ 2 * C_sch
  let C_hgrad : ℝ := (C_h2 : ℝ) * Real.sqrt VR1 * (C_sch + C_grad)
  let C_g : ℝ := (C_sch + C_hgrad * δ₁ ^ (1 - α)) * δ₁ ^ α +
    (Real.sqrt (vol1 * δ₁ ^ (n + 1)))⁻¹ * C_grad
  let C_v0 : ℝ := C_g * δ₀ + (Real.sqrt (vol1 * δ₀ ^ (n + 1)))⁻¹ * (2 * R₁ * C_grad)
  let C_up : ℝ := max 1 (max C_g (2 * C_v0))
  have hC_grad_nn : 0 ≤ C_grad := by positivity
  have hC_hgrad_nn : 0 ≤ C_hgrad := by positivity
  have hC_g_nn : 0 ≤ C_g := by positivity
  refine ⟨C_up, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {ε} hε0 hε1 A v hA0 hA_ell hA_hol hsol hv_int ↦ ?_⟩
  intro S; have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨hH1_v, hHol_v⟩ := hsch A v hA_ell (hA_hol.mono_const hε1) hsol hv_int
  obtain ⟨h₀, hh₀_harm, hgh₀_int, hint_vdiff, hint_gdiff, hval_diff_l2, hgrad_diff_l2,
    hgh₀_l1⟩ := exists_frozen_harmonic hlam hα0 hR₁_pos hR₁₂ hε0 hε1 hS_nn
      hC_sch_pos hA0 hA_ell hA_hol hsol hH1_v
  have hh₀_grad_harm : HarmonicOnNhd (∇ h₀) (ball 0 R₁) :=
    InnerProductSpace.HarmonicOnNhd.gradient hh₀_harm
  have hgh₀_bd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₂,
      ‖fderiv ℝ (∇ h₀) x‖ ≤ C_hgrad * S := fun x hx ↦
    (hC_h2 hh₀_grad_harm hgh₀_int x hx).2.trans ((mul_le_mul_of_nonneg_left hgh₀_l1
      C_h2.coe_nonneg).trans_eq (by dsimp only [C_hgrad, C_grad, VR1]; ring))
  have hgv_cont : ContinuousOn (∇ v) (ball 0 R₂) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hgv_h0_linf : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₁,
      ‖∇ v y - ∇ h₀ y‖ ≤ C_g * ε ^ p₁ * S := fun y hy ↦ by
    have hby2 : ball y δ₁ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₂ := fun z hz ↦ by
      rw [mem_closedBall]; dsimp only [δ₁] at hz
      linarith only [dist_triangle z y 0, mem_ball.mp hz, mem_closedBall.mp hy]
    have hbyR1 : ball y δ₁ ⊆ ball 0 R₁ := hby2.trans (closedBall_subset_ball hr₂R₁)
    have hhol (z) (hz : z ∈ ball y δ₁) :
        ‖(∇ v y - ∇ h₀ y) - (∇ v z - ∇ h₀ z)‖ ≤
          ((C_sch + C_hgrad * δ₁ ^ (1 - α)) * S) * ε ^ (0 : ℝ) * ‖y - z‖ ^ α := by
      rw [Real.rpow_zero, mul_one]
      have h1 := hHol_v y (hby2 (mem_ball_self hδ₁)) z (hby2 hz)
      change ‖∇ v y - ∇ v z‖ ≤ C_sch * S * ‖y - z‖ ^ α at h1
      have h2_lip := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hh₀_grad_harm w (hbyR1 hw)).1.differentiableAt (by norm_num))
        (fun w hw ↦ hgh₀_bd w (hby2 hw)) (convex_ball y δ₁) hz (mem_ball_self hδ₁)
      have hyz_rpow : ‖y - z‖ ≤ δ₁ ^ (1 - α) * ‖y - z‖ ^ α := by
        rcases (norm_nonneg (y - z)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
        · have hyz_le : ‖y - z‖ ≤ δ₁ := by
            rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hz).le
          have hdiv := Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hδ₁)
            ((div_le_one hδ₁).mpr hyz_le) hα1.le
          rw [Real.rpow_one, Real.div_rpow hpos.le hδ₁.le, div_le_iff₀ hδ₁] at hdiv
          exact hdiv.trans_eq (by rw [Real.rpow_sub hδ₁, Real.rpow_one]; ring)
      have h2 := h2_lip.trans (mul_le_mul_of_nonneg_left hyz_rpow (mul_nonneg hC_hgrad_nn hS_nn))
      rw [show (∇ v y - ∇ h₀ y) - (∇ v z - ∇ h₀ z) = (∇ v y - ∇ v z) - (∇ h₀ y - ∇ h₀ z) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hl2_y : ∫ z in ball y δ₁, ‖∇ v z - ∇ h₀ z‖ ^ 2 ≤ ((C_grad * S) * ε) ^ 2 :=
      (setIntegral_mono_set hint_gdiff (ae_of_all _ fun _ ↦ sq_nonneg _)
        hbyR1.eventuallySubset).trans (hgrad_diff_l2.trans_eq (by dsimp only [C_grad]; ring))
    have hstep := norm_le_of_holder_and_l2_pow hδ₁ hα0 (by positivity) (by positivity)
      hε0 hε1 le_rfl zero_lt_one ((hgv_cont.mono (hbyR1.trans (ball_subset_ball hR₁₂.le))).sub
        (hh₀_grad_harm.continuousOn.mono hbyR1)) hhol hl2_y
    rw [mul_zero, add_zero] at hstep
    exact hstep.trans_eq (by dsimp only [C_g, vol1, p₁]; ring_nf)
  have hp₁_nn : 0 ≤ p₁ := by dsimp only [p₁]; positivity
  have hp₁_lt1 : p₁ < 1 := by
    dsimp only [p₁]; rw [div_lt_one (by positivity)]
    linarith only [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
  have hv_h0_linf : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀,
      |v y - h₀ y| ≤ C_v0 * ε ^ q * S := fun y hy ↦ by
    have hby1 : ball y δ₀ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r₁ := fun z hz ↦ by
      rw [mem_closedBall]; dsimp only [δ₀] at hz
      linarith only [dist_triangle z y 0, mem_ball.mp hz, mem_closedBall.mp hy]
    have hbyR1 : ball y δ₀ ⊆ ball 0 R₁ := hby1.trans (closedBall_subset_ball hr₁R₁)
    have hhol (z) (hz : z ∈ ball y δ₀) :
        ‖(v y - h₀ y) - (v z - h₀ z)‖ ≤ (C_g * S) * ε ^ p₁ * ‖y - z‖ ^ (1 : ℝ) := by
      have hdv (t) (ht : t ∈ ball y δ₀) : DifferentiableAt ℝ v t :=
        ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.contDiffAt
          (isOpen_ball.mem_nhds (ball_subset_ball hR₁₂.le (hbyR1 ht)))).differentiableAt
          one_ne_zero
      have hdh (t) (ht : t ∈ ball y δ₀) : DifferentiableAt ℝ h₀ t :=
        (hh₀_harm t (hbyR1 ht)).1.differentiableAt (by norm_num)
      have hfd (t) (ht : t ∈ ball y δ₀) :
          ‖fderiv ℝ (fun s ↦ v s - h₀ s) t‖ ≤ C_g * ε ^ p₁ * S := by
        rw [← norm_gradient_eq_norm_fderiv, show (fun s ↦ v s - h₀ s) = v - h₀ from rfl,
          TauCeti.gradient_sub (hdv t ht) (hdh t ht)]
        exact hgv_h0_linf t (hby1 ht)
      rw [Real.rpow_one]
      exact (Convex.norm_image_sub_le_of_norm_fderiv_le (fun t ht ↦ (hdv t ht).sub (hdh t ht)) hfd
        (convex_ball y δ₀) hz (mem_ball_self hδ₀)).trans_eq (by ring)
    have hl2_y : ∫ z in ball y δ₀, ‖v z - h₀ z‖ ^ 2 ≤ ((2 * R₁ * C_grad * S) * ε) ^ 2 := by
      have heq : ∫ z in ball y δ₀, ‖v z - h₀ z‖ ^ 2 = ∫ z in ball y δ₀, (v z - h₀ z) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
      rw [heq]
      exact (setIntegral_mono_set hint_vdiff (ae_of_all _ fun _ ↦ sq_nonneg _)
        hbyR1.eventuallySubset).trans (hval_diff_l2.trans_eq (by dsimp only [C_grad]; ring))
    have hstep := norm_le_of_holder_and_l2_pow hδ₀ zero_lt_one (by positivity) (by positivity)
      hε0 hε1 hp₁_nn hp₁_lt1 (((isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn.mono
        (hbyR1.trans (ball_subset_ball hR₁₂.le))).sub (hh₀_harm.continuousOn.mono hbyR1))
      hhol hl2_y
    rw [Real.norm_eq_abs, Real.rpow_one] at hstep
    exact hstep.trans_eq (by dsimp only [C_v0, vol1, q]; ring_nf)
  let h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ h₀ x + (v 0 - h₀ 0)
  have hgh_eq : ∇ h = ∇ h₀ := by
    funext x; refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_gradient_left, inner_gradient_left,
      show fderiv ℝ h x = fderiv ℝ h₀ x by dsimp only [h]; simp]
  refine ⟨h, hh₀_harm.add (harmonicOnNhd_const _), by dsimp only [h]; ring, fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · rw [show v y - h y = (v y - h₀ y) - (v 0 - h₀ 0) by dsimp only [h]; ring]
    exact ((abs_sub _ _).trans ((add_le_add (hv_h0_linf y hy)
      (hv_h0_linf 0 (mem_closedBall_self hr₀.le))).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hε0 q)) hS_nn)
  · rw [hgh_eq]
    exact (hgv_h0_linf y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hε0 p₁)) hS_nn)

end DoublingAndUpgradedApprox

section MonotoneAdaptedFrequency

variable {d : ℕ}

/-- **Dyadically monotone modified adapted frequency**: for $d \ge 2$, $\lambda \in (0, 1]$,
$\alpha \in (0, 1)$, $M \ge 0$, and $N_0 \ge 0$, there exist $C_{\mathrm{mod}} > 0$,
$\Theta_{\max} \ge 1$, and $r_{\mathrm{freq}} \in (0, 1]$ such that every non-constant weak
solution $u$ of $\mathrm{div}(A \nabla u) = 0$ on $B_4(0)$ with normalized $L^2$ doubling satisfies
strict positivity of `adaptedOsc`, uniform two-sided bounds $1/2 \le \Theta(x, r) \le
\Theta_{\max}$, and dyadic monotonicity $\Theta(x, r) \le \Theta(x, 2r)$ for all
$x \in B_{3/2}(0)$ and $0 < r \le r_{\mathrm{freq}}$. -/
theorem exists_monotone_adapted_freq {d : ℕ} (hd : 2 ≤ d)
    {lam α M N₀ : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C_mod Θ_max r_freq : ℝ, 0 < C_mod ∧ 1 ≤ Θ_max ∧ 0 < r_freq ∧ r_freq ≤ 1 ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) → IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 2), ∀ r : ℝ, 0 < r → r ≤ r_freq →
          0 < adaptedOsc A u x r ∧ 1 / 2 ≤ adaptedFreq A u x r ∧
          1 / 2 ≤ modFreq C_mod (freqErrExp d α) A u x r ∧
          modFreq C_mod (freqErrExp d α) A u x r ≤ Θ_max ∧
          modFreq C_mod (freqErrExp d α) A u x r ≤
            modFreq C_mod (freqErrExp d α) A u x (2 * r) := by
  have _ := hN₀
  obtain ⟨C_ap, hC_ap_pos, hap⟩ := exists_harmonic_approx_unit (d := d) hd
    (sq_pos_of_pos hlam) (by nlinarith only [hlam, hlam1] : lam ^ 2 ≤ 1) hα0 hα1
  set kL := Internal.ellipticDyadicShift lam; set β₀ := freqErrExp d α
  have hβ₀_pos : 0 < β₀ := freqErrExp_pos d hα0
  let K_hol : ℝ := (d : ℝ) * lam⁻¹ * (Real.sqrt lam)⁻¹ ^ α * M
  let vol10 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 10)
  let D_10 : ℝ := (10 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (4 + 2 * kL)
  let C_rel : ℝ := Real.sqrt (vol10 * D_10 * (4 : ℝ) ^ d)
  let C_err : ℝ := C_ap * K_hol ^ (2 / ((d : ℝ) + 2)) * C_rel
  have hK_hol_nn : 0 ≤ K_hol := by positivity
  have hC_err_nn : 0 ≤ C_err := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2β_gt1 : 1 < (2 : ℝ) ^ β₀ := Real.one_lt_rpow one_lt_two hβ₀_pos
  let C_mod : ℝ := (16 * C_err) / (Real.log 2 * ((2 : ℝ) ^ β₀ - 1)) + 1
  have hC_mod_pos : 0 < C_mod := by
    linarith only [show 0 ≤ (16 * C_err) / (Real.log 2 * ((2 : ℝ) ^ β₀ - 1)) from
      div_nonneg (by positivity) (mul_pos hlog2_pos (by linarith only [h2β_gt1])).le]
  let Θ_raw : ℝ := N₀ + (kL : ℝ) * ((d : ℝ) + 2 * N₀)
  let Θ_max : ℝ := max 1 (Θ_raw + C_mod)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_pos_rpow_lt hK_hol_nn hα0 zero_lt_one
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_pos_rpow_lt hC_err_nn hβ₀_pos (by norm_num : (0 : ℝ) < 1 / 6)
  let r_freq : ℝ := min ((2 : ℝ)⁻¹ ^ (4 + 2 * kL)) (min r₁ r₂)
  have hr_freq_le1 : r_freq ≤ 1 := (min_le_left _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨C_mod, Θ_max, r_freq, hC_mod_pos, le_max_left _ _,
    lt_min (by positivity) (lt_min hr₁_pos hr₂_pos), hr_freq_le1, ?_⟩
  intro A u hA hM_hol hsol hdoub hnc x hx r hr hrf
  have hu_cont : ContinuousOn u (ball 0 4) := (isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn
  have hx2 : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 2 := ball_subset_ball (by norm_num) hx
  have hx4 : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4 := ball_subset_ball (by norm_num) hx
  have hpow4_le1 : (2 : ℝ) ^ (4 + 2 * kL) * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hrf.trans (min_le_left _ _)) (by positivity)).trans_eq
      (by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow])
  have hε_le1 : K_hol * r ^ α ≤ 1 :=
    (hr₁ r hr (hrf.trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hη_le : C_err * r ^ β₀ ≤ 1 / 6 :=
    (hr₂ r hr (hrf.trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  obtain ⟨hosc_pos, hdb10⟩ := adaptedOsc_pos_and_doubling hA hu_cont hdoub hnc hx2 hr
    (by norm_num : (1 : ℝ) ≤ 10) 4 (by norm_num) hpow4_le1
  have hraw_le : adaptedFreq A u x r ≤ Θ_raw := adaptedFreq_le_raw_bound hA hu_cont hdoub hnc hx2 hr
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hr.le).trans hpow4_le1)
  have hk_ge : (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ kL := Internal.inv_sqrt_le_two_pow_ellipticDyadicShift
  have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ kL := Internal.one_le_two_pow_ellipticDyadicShift lam
  have hmaps10 :
      MapsTo (fun y ↦ x + r • ellipticSqrtCLM (A x) y) (closedBall 0 10) (ball 0 4) := by
    obtain ⟨hsymm, hlow, hupp⟩ := elliptic_quad_at hA hx4
    intro y hy; rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hx2
    have h2k : (2 : ℝ) ^ kL * 16 ≤ (2 : ℝ) ^ (4 + 2 * kL) := by
      rw [pow_add, mul_comm 2 kL, pow_mul]; nlinarith only [hk1, pow_pos (zero_lt_two (α := ℝ)) kL]
    have hstep : ‖r • ellipticSqrtCLM (A x) y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc r * ‖ellipticSqrtCLM (A x) y‖
          ≤ r * ((Real.sqrt lam)⁻¹ * 10) := mul_le_mul_of_nonneg_left
            ((norm_ellipticSqrtCLM_le_inv_sqrt_mul hsymm hlam hlow hupp y).trans
              (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by positivity))) hr.le
        _ ≤ r * ((2 : ℝ) ^ kL * 16) := by gcongr; norm_num
        _ ≤ r * (2 : ℝ) ^ (4 + 2 * kL) := mul_le_mul_of_nonneg_left h2k hr.le
        _ ≤ 1 := by linarith only [hpow4_le1]
    exact (norm_add_le x _).trans_lt (by linarith only [hx2, hstep])
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u (x + r • ellipticSqrtCLM (A x) y)
  have hv_int : IntegrableOn (fun w ↦ (v w - v 0) ^ 2) (ball 0 10) volume :=
    ((((hu_cont.comp (continuousOn_const.add
      ((ellipticSqrtCLM (A x)).continuous.continuousOn.const_smul r)) hmaps10).sub
      continuousOn_const).pow 2).integrableOn_compact (isCompact_closedBall 0 10)).mono_set
        ball_subset_closedBall
  have hmaps10' := hmaps10.mono_left ball_subset_closedBall
  obtain ⟨h, hh_harm, hh0, -, -, hlinf8, -⟩ :=
    hap (by positivity) hε_le1 (adaptedMatrix A x r) v (adaptedMatrix_zero r hA hx4)
      (isUniformlyEllipticMatrixField_adaptedMatrix hA hx4 hmaps10')
      (hasHolderMatrixBound_adaptedMatrix hA hx4 hM_hol hr hmaps10')
      (isWeakDivFormSolutionOn_adapted hsol hA hx4 hr isOpen_ball hmaps10') hv_int
  let S : ℝ := Real.sqrt (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 10, (v w - v 0) ^ 2)
  have hv_osc : ∀ R : ℝ, 0 < R → harmonicSolidOsc v R = adaptedOsc A u x (R * r) := fun R hR ↦ by
    rw [show v = fun y ↦ u (x + ellipticSqrtCLM (A x) (r • y)) by ext y; simp [v, map_smul]]
    dsimp only [adaptedOsc]
    rw [harmonicSolidOsc_comp_smul (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) hr hR, mul_comm]
  have hS_sq : S ^ 2 = vol10 * adaptedOsc A u x (10 * r) := by
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← hv_osc 10 (by norm_num),
      harmonicSolidOsc_eq]
    exact (mul_inv_cancel_left₀ (volume_real_ball_pos 0 (by norm_num)).ne' _).symm
  have hε_rpow :
      (K_hol * r ^ α) ^ (2 / ((d : ℝ) + 2)) = K_hol ^ (2 / ((d : ℝ) + 2)) * r ^ β₀ := by
    rw [Real.mul_rpow hK_hol_nn (Real.rpow_nonneg hr.le α), ← Real.rpow_mul hr.le]
    dsimp only [β₀, freqErrExp]; congr 2; ring
  have hcmp_R : ∀ R : ℝ, 1 ≤ R → R ≤ 4 → 0 < adaptedOsc A u x (R * r) ∧
      (1 - C_err * r ^ β₀) ^ 2 * adaptedOsc A u x (R * r) ≤ harmonicSolidOsc h R ∧
      harmonicSolidOsc h R ≤ (1 + C_err * r ^ β₀) ^ 2 * adaptedOsc A u x (R * r) := by
    intro R hR1 hR4; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have h2k : (2 : ℝ) ^ kL * 4 ≤ (2 : ℝ) ^ (4 + 2 * kL) := by
      rw [pow_add, mul_comm 2 kL, pow_mul]; nlinarith only [hk1, pow_pos (zero_lt_two (α := ℝ)) kL]
    have hinv_Rr : (Real.sqrt lam)⁻¹ * (R * r) ≤ 1 :=
      (mul_le_mul hk_ge (mul_le_mul_of_nonneg_right hR4 hr.le) (by positivity)
        (by positivity)).trans (by nlinarith only [h2k, hr, hpow4_le1])
    have hosc_Rr_nn : 0 ≤ adaptedOsc A u x (R * r) := by
      dsimp only [adaptedOsc]; rw [harmonicSolidOsc_eq]
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hmono_R : adaptedOsc A u x r ≤ (4 : ℝ) ^ d * adaptedOsc A u x (R * r) := by
      have h1 := adaptedOsc_mono_le hA hu_cont hx2 hr (by nlinarith only [hR1, hr]) hinv_Rr
      rw [mul_div_cancel_right₀ R hr.ne'] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR_pos.le hR4 d) hosc_Rr_nn)
    have hosc_Rr_pos : 0 < adaptedOsc A u x (R * r) := by
      rcases hosc_Rr_nn.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero] at hmono_R; linarith only [hosc_pos, hmono_R]
      · exact hpos
    have hS_le : S ≤ C_rel * Real.sqrt (adaptedOsc A u x (R * r)) := by
      have hsq : S ^ 2 ≤ (C_rel * Real.sqrt (adaptedOsc A u x (R * r))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ vol10 * D_10 * (4 : ℝ) ^ d),
          Real.sq_sqrt hosc_Rr_pos.le, hS_sq]
        calc vol10 * adaptedOsc A u x (10 * r)
            ≤ vol10 * (D_10 * adaptedOsc A u x r) := mul_le_mul_of_nonneg_left hdb10 (by positivity)
          _ ≤ vol10 * (D_10 * ((4 : ℝ) ^ d * adaptedOsc A u x (R * r))) := by gcongr
          _ = vol10 * D_10 * (4 : ℝ) ^ d * adaptedOsc A u x (R * r) := by ring
      nlinarith only [hsq, Real.sqrt_nonneg (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 10,
        (v w - v 0) ^ 2), mul_nonneg (Real.sqrt_nonneg (vol10 * D_10 * (4 : ℝ) ^ d))
        (Real.sqrt_nonneg (adaptedOsc A u x (R * r)))]
    have hsqrt_diff := sqrt_harmonicSolidOsc_sub_le_of_linf hR_pos (by positivity) hh0.symm
      (hu_cont.comp (continuousOn_const.add
        ((ellipticSqrtCLM (A x)).continuous.continuousOn.const_smul r))
        (hmaps10.mono_left (closedBall_subset_closedBall (by linarith only [hR4]))))
      ((hh_harm.mono (closedBall_subset_ball (by linarith only [hR4]))).continuousOn)
      fun w hw ↦ hlinf8 w (closedBall_subset_closedBall (by linarith only [hR4])
        (ball_subset_closedBall hw))
    rw [hv_osc R hR_pos] at hsqrt_diff
    have hbd := abs_le.mp (hsqrt_diff.trans (show C_ap * (K_hol * r ^ α) ^ (2 / ((d : ℝ) + 2)) *
        S ≤ C_err * r ^ β₀ * Real.sqrt (adaptedOsc A u x (R * r)) by
      rw [hε_rpow]
      exact (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq
        (by dsimp only [C_err]; ring)))
    have hHh_nn : 0 ≤ harmonicSolidOsc h R := by
      rw [harmonicSolidOsc_eq]
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
    refine ⟨hosc_Rr_pos, ?_, ?_⟩
    · have hp := pow_le_pow_left₀ (mul_nonneg (by linarith only [hη_le]) (Real.sqrt_nonneg _))
        (show (1 - C_err * r ^ β₀) * Real.sqrt (adaptedOsc A u x (R * r)) ≤
          Real.sqrt (harmonicSolidOsc h R) by linarith only [hbd.2]) 2
      rwa [mul_pow, Real.sq_sqrt hosc_Rr_pos.le, Real.sq_sqrt hHh_nn] at hp
    · have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (show Real.sqrt (harmonicSolidOsc h R) ≤
          (1 + C_err * r ^ β₀) * Real.sqrt (adaptedOsc A u x (R * r)) by linarith only [hbd.1]) 2
      rwa [mul_pow, Real.sq_sqrt hosc_Rr_pos.le, Real.sq_sqrt hHh_nn] at hp
  obtain ⟨hpos1, hlo1, hhi1⟩ := hcmp_R 1 le_rfl (by norm_num)
  obtain ⟨hpos2, hlo2, hhi2⟩ := hcmp_R 2 (by norm_num) (by norm_num)
  obtain ⟨hpos4, hlo4, hhi4⟩ := hcmp_R 4 (by norm_num) le_rfl
  rw [one_mul] at hpos1 hlo1 hhi1
  have hη0 : 0 ≤ C_err * r ^ β₀ := by positivity
  have hη4 : C_err * r ^ β₀ ≤ 1 / 4 := by linarith only [hη_le]
  obtain ⟨hHh1_pos, hlog1⟩ := abs_log_div_le_of_sq_bounds hpos1 hη0 hη4 hlo1 hhi1
  obtain ⟨hHh2_pos, hlog2⟩ := abs_log_div_le_of_sq_bounds hpos2 hη0 hη4 hlo2 hhi2
  obtain ⟨hHh4_pos, hlog4⟩ := abs_log_div_le_of_sq_bounds hpos4 hη0 hη4 hlo4 hhi4
  have hh_cb8 : HarmonicOnNhd h (closedBall 0 8) :=
    hh_harm.mono (closedBall_subset_ball (by norm_num))
  have hfreq_ge_half : 1 / 2 ≤ adaptedFreq A u x r := by
    have h4 := four_mul_harmonicSolidOsc_le hd zero_lt_one (by norm_num : (2 : ℝ) * 1 < 8) hh_cb8
    rw [mul_one] at h4
    have hrat_ge2 : 2 ≤ adaptedOsc A u x (2 * r) / adaptedOsc A u x r := by
      rw [le_div_iff₀ hpos1]
      nlinarith only [h4, hlo1, hhi2, show (25 / 36 : ℝ) ≤ (1 - C_err * r ^ β₀) ^ 2 by
        nlinarith only [hη_le], show (1 + C_err * r ^ β₀) ^ 2 ≤ 49 / 36 by
        nlinarith only [hη_le, hη0], hpos1, hpos2]
    dsimp only [adaptedFreq]; rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)]
    linarith only [Real.log_le_log zero_lt_two hrat_ge2]
  have hmod_ge_half : 1 / 2 ≤ modFreq C_mod β₀ A u x r := by
    dsimp only [modFreq]
    linarith only [hfreq_ge_half, mul_nonneg hC_mod_pos.le (Real.rpow_nonneg hr.le β₀)]
  have hmod_le_max : modFreq C_mod β₀ A u x r ≤ Θ_max := by
    dsimp only [modFreq]
    exact (add_le_add hraw_le (mul_le_mul_of_nonneg_left (Real.rpow_le_one hr.le
      (hrf.trans hr_freq_le1) hβ₀_pos.le) hC_mod_pos.le)).trans
      (by simpa only [mul_one] using le_max_right (1 : ℝ) (Θ_raw + C_mod))
  have hmono_mod : modFreq C_mod β₀ A u x r ≤ modFreq C_mod β₀ A u x (2 * r) := by
    have hdbl :=
      harmonic_solidBall_doubling_mono hd zero_lt_one (by norm_num : (4 : ℝ) * 1 < 8) hh_cb8
    rw [mul_one, mul_one] at hdbl
    have hlog_h : Real.log (harmonicSolidOsc h 2 / harmonicSolidOsc h 1) ≤
        Real.log (harmonicSolidOsc h 4 / harmonicSolidOsc h 2) := by
      refine Real.log_le_log (div_pos hHh2_pos hHh1_pos) ?_
      rw [div_le_div_iff₀ hHh1_pos hHh2_pos]; nlinarith only [hdbl]
    have hdiff_id : Real.log (adaptedOsc A u x (2 * r) / adaptedOsc A u x r) -
        Real.log (adaptedOsc A u x (4 * r) / adaptedOsc A u x (2 * r)) =
        (Real.log (harmonicSolidOsc h 2 / harmonicSolidOsc h 1) -
          Real.log (harmonicSolidOsc h 4 / harmonicSolidOsc h 2)) -
        2 * Real.log (harmonicSolidOsc h 2 / adaptedOsc A u x (2 * r)) +
        Real.log (harmonicSolidOsc h 1 / adaptedOsc A u x r) +
        Real.log (harmonicSolidOsc h 4 / adaptedOsc A u x (4 * r)) := by
      rw [Real.log_div hpos2.ne' hpos1.ne', Real.log_div hpos4.ne' hpos2.ne',
        Real.log_div hHh2_pos.ne' hHh1_pos.ne', Real.log_div hHh4_pos.ne' hHh2_pos.ne',
        Real.log_div hHh2_pos.ne' hpos2.ne', Real.log_div hHh1_pos.ne' hpos1.ne',
        Real.log_div hHh4_pos.ne' hpos4.ne']; ring
    have hfreq_drop : adaptedFreq A u x r - adaptedFreq A u x (2 * r) ≤
        (16 * C_err / Real.log 2) * r ^ β₀ := by
      dsimp only [adaptedFreq]
      rw [show 2 * (2 * r) = 4 * r by ring, ← sub_div,
        div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)]
      linarith only [hdiff_id, hlog_h, (abs_le.mp hlog1).2, (abs_le.mp hlog2).1,
        (abs_le.mp hlog4).2, show (16 * C_err / Real.log 2) * r ^ β₀ * (2 * Real.log 2) =
        32 * (C_err * r ^ β₀) by field_simp [hlog2_pos.ne']; ring]
    have hC_ge : 16 * C_err / Real.log 2 ≤ C_mod * ((2 : ℝ) ^ β₀ - 1) := by
      have hden : 0 < (2 : ℝ) ^ β₀ - 1 := by linarith only [h2β_gt1]
      dsimp only [C_mod]
      linarith only [show (16 * C_err) / (Real.log 2 * ((2 : ℝ) ^ β₀ - 1)) * ((2 : ℝ) ^ β₀ - 1) =
        16 * C_err / Real.log 2 by field_simp [hlog2_pos.ne', hden.ne'], hden]
    change adaptedFreq A u x r + C_mod * r ^ β₀ ≤
      adaptedFreq A u x (2 * r) + C_mod * (2 * r) ^ β₀
    linarith only [hfreq_drop, mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hr.le β₀),
      show C_mod * ((2 * r) ^ β₀ - r ^ β₀) = C_mod * ((2 : ℝ) ^ β₀ - 1) * r ^ β₀ by
        rw [Real.mul_rpow zero_le_two hr.le]; ring]
  exact ⟨hosc_pos, hfreq_ge_half, hmod_ge_half, hmod_le_max, hmono_mod⟩

end MonotoneAdaptedFrequency

end PaperLib.Analysis.EllipticCriticalSet

end
end
