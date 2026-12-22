module

public import PaperLib.Analysis.Asymptotics.MorseRemainder1D
public import PaperLib.Analysis.Asymptotics.StationaryPhase1D
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quantitative One-Dimensional Morse Stationary Phase Theorem

This module establishes the quantitative one-dimensional Morse stationary phase theorem on an
arbitrary closed interval $[u_-, u_+]$ containing a nondegenerate critical point $0$
($u_- < 0 < u_+$) with strictly positive curvature $\psi'' \ge \kappa_0 > 0$, building on the
Morse coordinate (`Asymptotics.morseCoord`), finite-interval Fresnel estimate
(`Asymptotics.norm_integral_cexp_quad_sub_le_of_one_le`), and integration-by-parts identity
(`Asymptotics.oscillatory_integral_deriv_phase_mul_ibp`) from
`PaperLib.Analysis.Asymptotics.StationaryPhase1D` together with the higher-order Morse scaling
derivatives, smooth $C^2$ remainder quotient (`Asymptotics.morseRemainder_bounds_and_derivs`), and
within-interval $C^1$-amplitude Van der Corput estimate
(`Asymptotics.norm_integral_mul_exp_I_le_of_deriv2_ge_c1_within`) from
`PaperLib.Analysis.Asymptotics.MorseRemainder1D`.

Retaining the exact $O(\Lambda^{-1})$ boundary integration-by-parts contributions
$\pm g(u_\pm) e^{i \Lambda \psi(u_\pm)} / (i \Lambda \psi'(u_\pm))$ enables seamless gluing of
stationary and non-stationary intervals with exact $O(\Lambda^{-1})$ endpoint cancellation.

All results hold under standard Lean axioms.

## Main declarations

* `Asymptotics.morseStationaryPhaseConst`, `Asymptotics.morseStationaryPhaseConst_def`,
  `Asymptotics.morseStationaryPhaseConst_pos`: explicit closed-form stationary-phase remainder
  constant and its strict positivity.
* `Asymptotics.norm_integral_cexp_phase_sub_stationary_le`: quantitative 1D Morse stationary
  phase theorem on $[u_-, u_+]$ with explicit $O(\Lambda^{-3/2})$ error bound.
* `Asymptotics.exists_const_stationaryPhase_Icc`: existential stationary-phase corollary on
  $[u_-, u_+]$.
* `Asymptotics.norm_integral_cexp_quad_stationary_witness`: concrete quadratic-phase stationary
  witness for $\psi(u) = u^2 / 2$ and $g(u) = 1$ on $[-1, 1]$.
* `Asymptotics.norm_integral_cexp_nonstationary_linear_witness`: concrete non-stationary linear
  phase witness for $\psi(u) = u$ and $g(u) = 1$ on $[0, 1]$, illustrating exact $O(\Lambda^{-1})$
  endpoint evaluation when $\psi' \neq 0$.

## References

* Fedor Kuyanov, Alexey Slizkov, *Feynman checkers: number-theoretic properties*,
  arXiv:2210.07306 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### Explicit Stationary-Phase Remainder Constant -/

/-- Explicit closed-form constant for the $O(\Lambda^{-3/2})$ remainder in the quantitative
one-dimensional Morse stationary phase theorem on $[u_-, u_+]$ ($u_- < 0 < u_+$) in terms of the
curvature at the critical point `κ = ψ'' 0`, the uniform lower curvature bound `κ₀`, the phase
derivative bounds `M₂, M₃, M₄, M₅`, the amplitude derivative bounds `B₀, B₁, B₂, B₃`, and the
endpoints `u_m, u_p`. -/
noncomputable def morseStationaryPhaseConst
    (κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p : ℝ) : ℝ :=
  let R : ℝ := max (-u_m) u_p
  let sMin : ℝ := Real.sqrt (κ₀ / κ)
  let w₁Min : ℝ := κ₀ / Real.sqrt (κ * M₂)
  let s₁Max : ℝ := M₃ / (6 * κ * sMin)
  let s₂Max : ℝ := M₄ / (12 * κ * sMin) + M₃ ^ 2 / (36 * κ ^ 2 * sMin ^ 3)
  let s₃Max : ℝ := M₅ / (20 * κ * sMin) + M₃ * M₄ / (24 * κ ^ 2 * sMin ^ 3) +
    M₃ ^ 3 / (72 * κ ^ 3 * sMin ^ 5)
  let w₂Max : ℝ := 2 * s₁Max + R * s₂Max
  let w₃Max : ℝ := 3 * s₂Max + R * s₃Max
  let M_H1 : ℝ := B₁ / w₁Min + B₀ * w₂Max / w₁Min ^ 2
  let M_H2 : ℝ := B₂ / w₁Min + 2 * B₁ * w₂Max / w₁Min ^ 2 + B₀ * w₃Max / w₁Min ^ 2 +
    2 * B₀ * w₂Max ^ 2 / w₁Min ^ 3
  let M_J0 : ℝ := B₃ / w₁Min + 3 * B₂ * w₂Max / w₁Min ^ 2 +
    2 * B₁ * w₃Max / w₁Min ^ 2 + 6 * B₁ * w₂Max ^ 2 / w₁Min ^ 3 +
    B₀ * s₃Max / w₁Min ^ 2 + 4 * B₀ * w₂Max * w₃Max / w₁Min ^ 3 +
    6 * B₀ * w₂Max ^ 3 / w₁Min ^ 4
  let M_F : ℝ := B₀ / w₁Min ^ 2
  let M_F1 : ℝ := B₁ / w₁Min ^ 2 + 2 * B₀ * w₂Max / w₁Min ^ 3
  let M_F2 : ℝ := B₂ / w₁Min ^ 2 + 4 * B₁ * w₂Max / w₁Min ^ 3 +
    2 * B₀ * w₃Max / w₁Min ^ 3 + 6 * B₀ * w₂Max ^ 2 / w₁Min ^ 4
  let M_I2 : ℝ := M_J0 / 3 + M_F * s₃Max + s₂Max * M_F1 +
    R * (s₃Max * M_F1 + s₂Max * M_F2) / 4
  let M_Q' : ℝ := M_H2 / (2 * sMin) + M_H1 * s₁Max / sMin ^ 2
  let M_Q'' : ℝ := M_I2 / sMin + M_H2 * s₁Max / sMin ^ 2 +
    M_H1 * (s₂Max / sMin ^ 2 + 2 * s₁Max ^ 2 / sMin ^ 3)
  let fresnelTerm : ℝ :=
    B₀ * (Real.sqrt 2 / κ ^ (3 / 2 : ℝ)) *
      (1 / ((-u_m) * sMin) ^ 3 + 1 / (u_p * sMin) ^ 3)
  let vdcTerm : ℝ :=
    (4 * Real.sqrt 2 / (κ * Real.sqrt κ₀)) *
      (M_Q' + (u_p - u_m) * M_Q'')
  fresnelTerm + vdcTerm

/-- Defining formula for `Asymptotics.morseStationaryPhaseConst`. -/
theorem morseStationaryPhaseConst_def
    (κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p : ℝ) :
    morseStationaryPhaseConst κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p =
      let R : ℝ := max (-u_m) u_p
      let sMin : ℝ := Real.sqrt (κ₀ / κ)
      let w₁Min : ℝ := κ₀ / Real.sqrt (κ * M₂)
      let s₁Max : ℝ := M₃ / (6 * κ * sMin)
      let s₂Max : ℝ := M₄ / (12 * κ * sMin) + M₃ ^ 2 / (36 * κ ^ 2 * sMin ^ 3)
      let s₃Max : ℝ := M₅ / (20 * κ * sMin) + M₃ * M₄ / (24 * κ ^ 2 * sMin ^ 3) +
        M₃ ^ 3 / (72 * κ ^ 3 * sMin ^ 5)
      let w₂Max : ℝ := 2 * s₁Max + R * s₂Max
      let w₃Max : ℝ := 3 * s₂Max + R * s₃Max
      let M_H1 : ℝ := B₁ / w₁Min + B₀ * w₂Max / w₁Min ^ 2
      let M_H2 : ℝ := B₂ / w₁Min + 2 * B₁ * w₂Max / w₁Min ^ 2 + B₀ * w₃Max / w₁Min ^ 2 +
        2 * B₀ * w₂Max ^ 2 / w₁Min ^ 3
      let M_J0 : ℝ := B₃ / w₁Min + 3 * B₂ * w₂Max / w₁Min ^ 2 +
        2 * B₁ * w₃Max / w₁Min ^ 2 + 6 * B₁ * w₂Max ^ 2 / w₁Min ^ 3 +
        B₀ * s₃Max / w₁Min ^ 2 + 4 * B₀ * w₂Max * w₃Max / w₁Min ^ 3 +
        6 * B₀ * w₂Max ^ 3 / w₁Min ^ 4
      let M_F : ℝ := B₀ / w₁Min ^ 2
      let M_F1 : ℝ := B₁ / w₁Min ^ 2 + 2 * B₀ * w₂Max / w₁Min ^ 3
      let M_F2 : ℝ := B₂ / w₁Min ^ 2 + 4 * B₁ * w₂Max / w₁Min ^ 3 +
        2 * B₀ * w₃Max / w₁Min ^ 3 + 6 * B₀ * w₂Max ^ 2 / w₁Min ^ 4
      let M_I2 : ℝ := M_J0 / 3 + M_F * s₃Max + s₂Max * M_F1 +
        R * (s₃Max * M_F1 + s₂Max * M_F2) / 4
      let M_Q' : ℝ := M_H2 / (2 * sMin) + M_H1 * s₁Max / sMin ^ 2
      let M_Q'' : ℝ := M_I2 / sMin + M_H2 * s₁Max / sMin ^ 2 +
        M_H1 * (s₂Max / sMin ^ 2 + 2 * s₁Max ^ 2 / sMin ^ 3)
      let fresnelTerm : ℝ :=
        B₀ * (Real.sqrt 2 / κ ^ (3 / 2 : ℝ)) *
          (1 / ((-u_m) * sMin) ^ 3 + 1 / (u_p * sMin) ^ 3)
      let vdcTerm : ℝ :=
        (4 * Real.sqrt 2 / (κ * Real.sqrt κ₀)) *
          (M_Q' + (u_p - u_m) * M_Q'')
      fresnelTerm + vdcTerm := by rfl

/-- Strict positivity of `Asymptotics.morseStationaryPhaseConst` when `0 < κ`, `0 < κ₀`,
`0 < M₂`, `0 < B₀`, `u_m < 0 < u_p`, and the higher-derivative bounds `M₃, M₄, M₅, B₁, B₂, B₃`
are nonnegative. -/
theorem morseStationaryPhaseConst_pos
    {κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p : ℝ}
    (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hM₂ : 0 < M₂)
    (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hM₅ : 0 ≤ M₅)
    (hB₀ : 0 < B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hum : u_m < 0) (hup : 0 < u_p) :
    0 < morseStationaryPhaseConst κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p := by
  rw [morseStationaryPhaseConst_def]
  set R : ℝ := max (-u_m) u_p
  set sMin : ℝ := Real.sqrt (κ₀ / κ)
  set w₁Min : ℝ := κ₀ / Real.sqrt (κ * M₂)
  set s₁Max : ℝ := M₃ / (6 * κ * sMin)
  set s₂Max : ℝ := M₄ / (12 * κ * sMin) + M₃ ^ 2 / (36 * κ ^ 2 * sMin ^ 3)
  set s₃Max : ℝ := M₅ / (20 * κ * sMin) + M₃ * M₄ / (24 * κ ^ 2 * sMin ^ 3) +
    M₃ ^ 3 / (72 * κ ^ 3 * sMin ^ 5)
  set w₂Max : ℝ := 2 * s₁Max + R * s₂Max
  set w₃Max : ℝ := 3 * s₂Max + R * s₃Max
  set M_H1 : ℝ := B₁ / w₁Min + B₀ * w₂Max / w₁Min ^ 2
  set M_H2 : ℝ := B₂ / w₁Min + 2 * B₁ * w₂Max / w₁Min ^ 2 + B₀ * w₃Max / w₁Min ^ 2 +
    2 * B₀ * w₂Max ^ 2 / w₁Min ^ 3
  set M_J0 : ℝ := B₃ / w₁Min + 3 * B₂ * w₂Max / w₁Min ^ 2 +
    2 * B₁ * w₃Max / w₁Min ^ 2 + 6 * B₁ * w₂Max ^ 2 / w₁Min ^ 3 +
    B₀ * s₃Max / w₁Min ^ 2 + 4 * B₀ * w₂Max * w₃Max / w₁Min ^ 3 +
    6 * B₀ * w₂Max ^ 3 / w₁Min ^ 4
  set M_F : ℝ := B₀ / w₁Min ^ 2
  set M_F1 : ℝ := B₁ / w₁Min ^ 2 + 2 * B₀ * w₂Max / w₁Min ^ 3
  set M_F2 : ℝ := B₂ / w₁Min ^ 2 + 4 * B₁ * w₂Max / w₁Min ^ 3 +
    2 * B₀ * w₃Max / w₁Min ^ 3 + 6 * B₀ * w₂Max ^ 2 / w₁Min ^ 4
  set M_I2 : ℝ := M_J0 / 3 + M_F * s₃Max + s₂Max * M_F1 +
    R * (s₃Max * M_F1 + s₂Max * M_F2) / 4
  set M_Q' : ℝ := M_H2 / (2 * sMin) + M_H1 * s₁Max / sMin ^ 2
  set M_Q'' : ℝ := M_I2 / sMin + M_H2 * s₁Max / sMin ^ 2 +
    M_H1 * (s₂Max / sMin ^ 2 + 2 * s₁Max ^ 2 / sMin ^ 3)
  have hnum_neg : 0 < -u_m := neg_pos.mpr hum
  have hlen : 0 < u_p - u_m := by linarith
  have hR : 0 < R := lt_max_of_lt_left hnum_neg
  have hsMin : 0 < sMin := Real.sqrt_pos.mpr (div_pos hκ₀ hκ)
  have hw₁Min : 0 < w₁Min := div_pos hκ₀ (Real.sqrt_pos.mpr (mul_pos hκ hM₂))
  have hs₁Max : 0 ≤ s₁Max := by positivity
  have hs₂Max : 0 ≤ s₂Max := by positivity
  have hs₃Max : 0 ≤ s₃Max := by positivity
  have hw₂Max : 0 ≤ w₂Max := by positivity
  have hw₃Max : 0 ≤ w₃Max := by positivity
  have hM_H1 : 0 ≤ M_H1 := by positivity
  have hM_H2 : 0 ≤ M_H2 := by positivity
  have hM_J0 : 0 ≤ M_J0 := by positivity
  have hM_F : 0 ≤ M_F := by positivity
  have hM_F1 : 0 ≤ M_F1 := by positivity
  have hM_F2 : 0 ≤ M_F2 := by positivity
  have hM_I2 : 0 ≤ M_I2 := by positivity
  have hM_Q' : 0 ≤ M_Q' := by positivity
  have hM_Q'' : 0 ≤ M_Q'' := by positivity
  have hfres : 0 < B₀ * (Real.sqrt 2 / κ ^ (3 / 2 : ℝ)) *
      (1 / ((-u_m) * sMin) ^ 3 + 1 / (u_p * sMin) ^ 3) := by positivity
  have hvdc : 0 ≤ (4 * Real.sqrt 2 / (κ * Real.sqrt κ₀)) *
      (M_Q' + (u_p - u_m) * M_Q'') := by positivity
  exact add_pos_of_pos_of_nonneg hfres hvdc

/-! ### Quantitative 1D Morse Stationary Phase Theorem -/

private lemma norm_cexp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma rpow_three_half_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.rpow_one]

/-- **Quantitative 1D Morse stationary phase theorem** on `[u_m, u_p]` (`u_m < 0 < u_p`) with
explicit $O(\Lambda^{-3/2})$ remainder constant `morseStationaryPhaseConst`: for a $C^5$ real
phase `ψ` with `ψ' 0 = 0`, `κ = ψ'' 0`, `0 < κ₀ ≤ ψ'' x ≤ M₂`, and derivative bounds `M₃, M₄, M₅`,
and a $C^3$ complex amplitude `g` with derivative bounds `B₀, B₁, B₂, B₃`, whenever
`2 / κ ≤ Λ`, subtracting the stationary leading term and exact $O(\Lambda^{-1})$ boundary
integration-by-parts terms leaves an error at most `C / Λ ^ (3 / 2)`. -/
theorem norm_integral_cexp_phase_sub_stationary_le
    {ψ ψ' ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ} {g g' g'' g''' : ℝ → ℂ}
    {κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p Λ : ℝ}
    (hum : u_m < 0) (hup : 0 < u_p) (hκ_eq : κ = ψ'' 0) (hκ₀ : 0 < κ₀)
    (h0 : ψ' 0 = 0) (hΛ : 2 / κ ≤ Λ)
    (hψ1 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ (ψ' x) x)
    (hψ2 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ' (ψ'' x) x)
    (hψ3 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ'' (ψ''' x) x)
    (hψ4 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ''' (ψ'''' x) x)
    (hψ5 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ'''' (ψ''''' x) x)
    (hψ5_cont : ContinuousOn ψ''''' (Icc u_m u_p))
    (hcurv_lo : ∀ x ∈ Icc u_m u_p, κ₀ ≤ ψ'' x)
    (hcurv_hi : ∀ x ∈ Icc u_m u_p, ψ'' x ≤ M₂)
    (hbd3 : ∀ x ∈ Icc u_m u_p, |ψ''' x| ≤ M₃)
    (hbd4 : ∀ x ∈ Icc u_m u_p, |ψ'''' x| ≤ M₄)
    (hbd5 : ∀ x ∈ Icc u_m u_p, |ψ''''' x| ≤ M₅)
    (hg1 : ∀ x ∈ Icc u_m u_p, HasDerivAt g (g' x) x)
    (hg2 : ∀ x ∈ Icc u_m u_p, HasDerivAt g' (g'' x) x)
    (hg3 : ∀ x ∈ Icc u_m u_p, HasDerivAt g'' (g''' x) x)
    (hg3_cont : ContinuousOn g''' (Icc u_m u_p))
    (hB₀ : ∀ x ∈ Icc u_m u_p, ‖g x‖ ≤ B₀)
    (hB₁ : ∀ x ∈ Icc u_m u_p, ‖g' x‖ ≤ B₁)
    (hB₂ : ∀ x ∈ Icc u_m u_p, ‖g'' x‖ ≤ B₂)
    (hB₃ : ∀ x ∈ Icc u_m u_p, ‖g''' x‖ ≤ B₃) :
    ‖(∫ u in u_m..u_p, g u * Complex.exp (Complex.I * ((Λ * ψ u : ℝ) : ℂ))) -
        (g 0 * (Real.sqrt (2 * Real.pi / (Λ * κ)) : ℂ) *
            Complex.exp (Complex.I * ((Λ * ψ 0 + Real.pi / 4 : ℝ) : ℂ)) +
          g u_p * Complex.exp (Complex.I * ((Λ * ψ u_p : ℝ) : ℂ)) /
            (Complex.I * (Λ : ℂ) * (ψ' u_p : ℂ)) -
          g u_m * Complex.exp (Complex.I * ((Λ * ψ u_m : ℝ) : ℂ)) /
            (Complex.I * (Λ : ℂ) * (ψ' u_m : ℂ)))‖ ≤
      morseStationaryPhaseConst κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p / Λ ^ (3 / 2 : ℝ) := by
  have hum_le : u_m ≤ 0 := hum.le
  have hup_le : 0 ≤ u_p := hup.le
  have hmp : u_m ≤ u_p := hum_le.trans hup_le
  have h0_mem : (0 : ℝ) ∈ Icc u_m u_p := ⟨hum_le, hup_le⟩
  have hum_mem : u_m ∈ Icc u_m u_p := ⟨le_rfl, hmp⟩
  have hup_mem : u_p ∈ Icc u_m u_p := ⟨hmp, le_rfl⟩
  have hκ : 0 < κ := hκ_eq ▸ lt_of_lt_of_le hκ₀ (hcurv_lo 0 h0_mem)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hκ₀ ((hcurv_lo 0 h0_mem).trans (hcurv_hi 0 h0_mem))
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (div_pos zero_lt_two hκ) hΛ
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg (g 0)).trans (hB₀ 0 h0_mem)
  set α : ℝ := Λ * κ / 2
  have hα_ge : 1 ≤ α := by
    dsimp only [α]; rw [le_div_iff₀ zero_lt_two, one_mul]; exact (div_le_iff₀ hκ).mp hΛ
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge
  set sMin : ℝ := Real.sqrt (κ₀ / κ)
  set w₁Min : ℝ := κ₀ / Real.sqrt (κ * M₂)
  have hsMin_pos : 0 < sMin := Real.sqrt_pos.mpr (div_pos hκ₀ hκ)
  have hw₁Min_pos : 0 < w₁Min := div_pos hκ₀ (Real.sqrt_pos.mpr (mul_pos hκ hM₂))
  have hψ''_cont : ContinuousOn ψ'' (Icc u_m u_p) :=
    fun x hx ↦ (hψ3 x hx).continuousAt.continuousWithinAt
  have hψ'''_cont : ContinuousOn ψ''' (Icc u_m u_p) :=
    fun x hx ↦ (hψ4 x hx).continuousAt.continuousWithinAt
  have hψ''''_cont : ContinuousOn ψ'''' (Icc u_m u_p) :=
    fun x hx ↦ (hψ5 x hx).continuousAt.continuousWithinAt
  obtain ⟨hs_ge, hs_d1, hs_d2, hs_d3, hs3_cont, hw_d2, hw3_cont, hw1_ge, hphase_id⟩ :=
    morseScale_range_and_derivs hum hup hκ hκ₀ hM₂ h0 hψ1 hψ2 hψ3 hψ4 hψ5 hψ5_cont hcurv_lo
      hcurv_hi
  obtain ⟨hs1_bd, hs2_bd, hs3_bd, hw2_bd, hw3_bd⟩ :=
    morseScale_deriv_bounds hum hup hκ hκ₀ hs_ge hbd3 hbd4 hbd5
  have hw_d0 : ∀ x ∈ Icc u_m u_p, HasDerivWithinAt (morseCoord ψ'' κ)
      (morseCoordDeriv1 ψ'' ψ''' κ x) (Icc u_m u_p) x :=
    hasDerivWithinAt_morseCoord_Icc hum_le hup_le hκ hκ₀ hψ3 hψ'''_cont hcurv_lo
  have hw_d1 : ∀ x ∈ Icc u_m u_p, HasDerivWithinAt (morseCoordDeriv1 ψ'' ψ''' κ)
      (morseCoordDeriv2 ψ'' ψ''' ψ'''' κ x) (Icc u_m u_p) x :=
    hasDerivWithinAt_morseCoordDeriv1_Icc hum_le hup_le hκ hκ₀ hψ3 hψ4 hψ''''_cont hcurv_lo
  obtain ⟨Q, Q', Q'', hQ_id, hQ_d1, hQ_d2, hQ''_cont, hQ'_bd, hQ''_bd⟩ :=
    morseRemainder_bounds_and_derivs hum hup hsMin_pos hw₁Min_pos hs_ge hw1_ge hs_d1 hs_d2 hs_d3
      hs3_cont hw_d1 hw_d2 hw3_cont (fun x _ ↦ morseCoordDeriv3_def ψ'' ψ''' ψ'''' ψ''''' κ x)
      hg1 hg2 hg3 hg3_cont hs1_bd hs2_bd hs3_bd hw2_bd hw3_bd hB₀ hB₁ hB₂ hB₃
  set w : ℝ → ℝ := morseCoord ψ'' κ
  set w₁ : ℝ → ℝ := morseCoordDeriv1 ψ'' ψ''' κ
  set s : ℝ → ℝ := morseScale ψ'' κ
  have hw1_0 : w₁ 0 = 1 := morseCoordDeriv1_zero hκ_eq (hκ_eq ▸ hκ)
  have hw_eq_us : ∀ u, w u = u * s u := fun u ↦ by
    dsimp only [w, s]; rw [morseCoord_def, morseScale_def]
  have h_morse_sq : ∀ u ∈ Icc u_m u_p, κ / 2 * (w u) ^ 2 = ψ u - ψ 0 := fun u hu ↦ by
    have huIcc : uIcc 0 u ⊆ Icc u_m u_p := uIcc_subset_Icc h0_mem hu
    have hq := phaseQuadQuotient_ge_of_continuousOn (hψ''_cont.mono huIcc)
      fun x hx ↦ hcurv_lo x (huIcc hx)
    exact half_mul_sq_morseCoord_eq_sub hκ h0 (fun x hx ↦ hψ1 x (huIcc hx))
      (fun x hx ↦ hψ2 x (huIcc hx)) (hψ''_cont.mono huIcc) (by linarith)
  have hα_sq : ∀ u ∈ Icc u_m u_p, α * (w u) ^ 2 = Λ * (ψ u - ψ 0) := fun u hu ↦ by
    have hm := h_morse_sq u hu
    dsimp only [α]; linear_combination Λ * hm
  have hwm_neg : w u_m < 0 := by
    rw [hw_eq_us]; exact mul_neg_of_neg_of_pos hum (lt_of_lt_of_le hsMin_pos (hs_ge u_m hum_mem))
  have hwp_pos : 0 < w u_p := by
    rw [hw_eq_us]; exact mul_pos hup (lt_of_lt_of_le hsMin_pos (hs_ge u_p hup_mem))
  have hwm_ge : (-u_m) * sMin ≤ -w u_m := by
    rw [hw_eq_us, show -(u_m * s u_m) = (-u_m) * s u_m by ring]
    exact mul_le_mul_of_nonneg_left (hs_ge u_m hum_mem) (neg_pos.mpr hum).le
  have hwp_ge : u_p * sMin ≤ w u_p := by
    rw [hw_eq_us]; exact mul_le_mul_of_nonneg_left (hs_ge u_p hup_mem) hup_le
  set ϕ : ℝ → ℝ := fun u ↦ ψ u - ψ 0
  set E₀ : ℂ := Complex.exp (Complex.I * ((Λ * ψ 0 : ℝ) : ℂ))
  have hE₀_norm : ‖E₀‖ = 1 := norm_cexp_I_ofReal (Λ * ψ 0)
  have hexp_split : ∀ u, Complex.exp (Complex.I * ((Λ * ψ u : ℝ) : ℂ)) =
      E₀ * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ)) := fun u ↦ by
    dsimp only [E₀, ϕ]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hamp_decomp : ∀ u ∈ Icc u_m u_p,
      g u = g 0 * (w₁ u : ℂ) + (ψ' u : ℂ) * (Q u / (κ : ℂ)) := fun u hu ↦ by
    have hq := hQ_id u hu
    rw [hw1_0, Complex.ofReal_one, div_one] at hq
    have hw1_pos : 0 < w₁ u := lt_of_lt_of_le hw₁Min_pos (hw1_ge u hu)
    have hw1_ne : (w₁ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw1_pos.ne'
    have hκ_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
    have hid_c : (ψ' u : ℂ) = (κ : ℂ) * ((u : ℂ) * (s u : ℂ)) * (w₁ u : ℂ) := by
      have hid := (hphase_id u hu).symm
      rw [hw_eq_us] at hid
      exact_mod_cast hid
    rw [hid_c]
    have hmul : (u : ℂ) * (s u : ℂ) * Q u * (w₁ u : ℂ) = (g u / (w₁ u : ℂ) - g 0) * (w₁ u : ℂ) :=
      congrArg (· * (w₁ u : ℂ)) hq
    field_simp [hw1_ne, hκ_ne] at hmul ⊢
    linear_combination -hmul
  -- Change of variable for the Fresnel term
  have hfres_chg : ∫ u in u_m..u_p,
      g 0 * (w₁ u : ℂ) * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ)) =
      g 0 * ∫ y in (w u_m)..(w u_p), Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ)) := by
    have hw_cont_uIcc : ContinuousOn w (uIcc u_m u_p) := by
      rw [uIcc_of_le hmp]; exact fun x hx ↦ (hw_d0 x hx).continuousWithinAt
    have hw_deriv_Ioo : ∀ x ∈ Ioo (min u_m u_p) (max u_m u_p),
        HasDerivWithinAt w (w₁ x) (Ioi x) x := by
      rw [min_eq_left hmp, max_eq_right hmp]
      exact fun x hx ↦ ((hw_d0 x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
    have hw1_cont_uIcc : ContinuousOn w₁ (uIcc u_m u_p) := by
      rw [uIcc_of_le hmp]; exact fun x hx ↦ (hw_d1 x hx).continuousWithinAt
    have hcomp := intervalIntegral.integral_deriv_smul_comp'' hw_cont_uIcc hw_deriv_Ioo
      hw1_cont_uIcc (g := fun y : ℝ ↦ Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ)))
      (by fun_prop)
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hmp] at hu
    rw [Function.comp_apply, Complex.real_smul, hα_sq u hu]
    ring
  -- Integration by parts for the remainder term
  let h_ibp : ℝ → ℂ := fun u ↦ Q u / (κ : ℂ)
  let h_ibp' : ℝ → ℂ := fun u ↦ Q' u / (κ : ℂ)
  have hQ_cont : ContinuousOn Q (Icc u_m u_p) := fun u hu ↦ (hQ_d1 u hu).continuousWithinAt
  have hQ'_cont : ContinuousOn Q' (Icc u_m u_p) := fun u hu ↦ (hQ_d2 u hu).continuousWithinAt
  have hh_cont : ContinuousOn h_ibp (Icc u_m u_p) := hQ_cont.div_const _
  have hh'_cont : ContinuousOn h_ibp' (Icc u_m u_p) := hQ'_cont.div_const _
  have hh_deriv : ∀ x ∈ Ioo u_m u_p, HasDerivAt h_ibp (h_ibp' x) x := fun x hx ↦
    ((hQ_d1 x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).div_const (κ : ℂ)
  have hψ_cont : ContinuousOn ψ (Icc u_m u_p) :=
    fun x hx ↦ (hψ1 x hx).continuousAt.continuousWithinAt
  have hϕ_cont : ContinuousOn ϕ (Icc u_m u_p) := hψ_cont.sub continuousOn_const
  have hϕ_deriv : ∀ x ∈ Ioo u_m u_p, HasDerivAt ϕ (ψ' x) x := fun x hx ↦
    (hψ1 x (Ioo_subset_Icc_self hx)).sub_const (ψ 0)
  have hψ'_cont : ContinuousOn ψ' (Icc u_m u_p) :=
    fun x hx ↦ (hψ2 x hx).continuousAt.continuousWithinAt
  have hibp_rem := oscillatory_integral_deriv_phase_mul_ibp hmp hΛ_pos.ne'
    hϕ_cont hϕ_deriv hψ'_cont hh_cont hh_deriv hh'_cont
  -- Split total integral
  have hint_tot : ∫ u in u_m..u_p, g u * Complex.exp (Complex.I * ((Λ * ψ u : ℝ) : ℂ)) =
      E₀ * (g 0 * (∫ y in (w u_m)..(w u_p), Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ))) +
        ∫ u in u_m..u_p, (ψ' u : ℂ) * h_ibp u *
          Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ))) := by
    have h1 : ∫ u in u_m..u_p, g u * Complex.exp (Complex.I * ((Λ * ψ u : ℝ) : ℂ)) =
        E₀ * ∫ u in u_m..u_p, g u * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hexp_split u]; ring
    rw [h1]; congr 1
    have hiA : IntervalIntegrable
        (fun u ↦ g 0 * (w₁ u : ℂ) * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ))) volume u_m u_p :=
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        fun x hx ↦ (hw_d1 x hx).continuousWithinAt)).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hϕ_cont))))
        ).intervalIntegrable_of_Icc hmp
    have hiB : IntervalIntegrable
        (fun u ↦ (ψ' u : ℂ) * h_ibp u * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ)))
        volume u_m u_p :=
      (((Complex.continuous_ofReal.comp_continuousOn hψ'_cont).mul hh_cont).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hϕ_cont))))
        ).intervalIntegrable_of_Icc hmp
    rw [← hfres_chg, ← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hmp] at hu
    have hd := hamp_decomp u hu
    dsimp only [h_ibp]
    linear_combination Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ)) * hd
  -- Endpoint algebraic identities
  have hend_id : ∀ u ∈ Icc u_m u_p, u ≠ 0 →
      E₀ * (g 0 * (Complex.exp (Complex.I * ((α * (w u) ^ 2 : ℝ) : ℂ)) /
            (2 * Complex.I * (α : ℂ) * (w u : ℂ))) +
          h_ibp u * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ)) / (Complex.I * (Λ : ℂ))) =
        g u * Complex.exp (Complex.I * ((Λ * ψ u : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ψ' u : ℂ)) := fun u hu hu0 ↦ by
    have hsu_pos : 0 < s u := lt_of_lt_of_le hsMin_pos (hs_ge u hu)
    have hwu_ne : w u ≠ 0 := by rw [hw_eq_us]; exact mul_ne_zero hu0 hsu_pos.ne'
    have hw1_pos : 0 < w₁ u := lt_of_lt_of_le hw₁Min_pos (hw1_ge u hu)
    have hψ'u_eq : ψ' u = κ * w u * w₁ u := (hphase_id u hu).symm
    have hψ'u_ne : ψ' u ≠ 0 := by
      rw [hψ'u_eq]; exact mul_ne_zero (mul_ne_zero hκ.ne' hwu_ne) hw1_pos.ne'
    have hq := hQ_id u hu
    rw [hw1_0, Complex.ofReal_one, div_one] at hq
    have hwu_c_eq : (u : ℂ) * (s u : ℂ) = (w u : ℂ) := by exact_mod_cast (hw_eq_us u).symm
    rw [hwu_c_eq] at hq
    rw [hα_sq u hu, hexp_split u]
    dsimp only [h_ibp]
    have hα_def : (α : ℂ) = (Λ : ℂ) * (κ : ℂ) / 2 := by dsimp only [α]; push_cast; rfl
    have hψ'u_c : (ψ' u : ℂ) = (κ : ℂ) * (w u : ℂ) * (w₁ u : ℂ) := by exact_mod_cast hψ'u_eq
    have hwu_c : (w u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwu_ne
    have hw1_c : (w₁ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw1_pos.ne'
    have hκ_c : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
    have hΛ_c : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ_pos.ne'
    have hQ_sub : Q u = (g u / (w₁ u : ℂ) - g 0) / (w u : ℂ) :=
      (eq_div_iff hwu_c).mpr (by linear_combination hq)
    rw [hQ_sub, hα_def, hψ'u_c]
    set eϕ := Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ))
    field_simp [hwu_c, hw1_c, hκ_c, hΛ_c, Complex.I_ne_zero]
    ring
  have hlead_id : E₀ * (g 0 * ((Real.sqrt (Real.pi / α) : ℂ) *
      Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) =
      g 0 * (Real.sqrt (2 * Real.pi / (Λ * κ)) : ℂ) *
        Complex.exp (Complex.I * ((Λ * ψ 0 + Real.pi / 4 : ℝ) : ℂ)) := by
    have hsqrt : Real.sqrt (Real.pi / α) = Real.sqrt (2 * Real.pi / (Λ * κ)) := by
      congr 1; dsimp only [α]; field_simp [hΛ_pos.ne', hκ.ne']
    rw [hsqrt]
    dsimp only [E₀]
    have hexp : Complex.exp (Complex.I * ((Λ * ψ 0 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) =
        Complex.exp (Complex.I * ((Λ * ψ 0 + Real.pi / 4 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination g 0 * (Real.sqrt (2 * Real.pi / (Λ * κ)) : ℂ) * hexp
  set fresRem : ℂ := (∫ y in (w u_m)..(w u_p), Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ))) -
    ((Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) +
      Complex.exp (Complex.I * ((α * (w u_p) ^ 2 : ℝ) : ℂ)) /
        (2 * Complex.I * (α : ℂ) * (w u_p : ℂ)) -
      Complex.exp (Complex.I * ((α * (w u_m) ^ 2 : ℝ) : ℂ)) /
        (2 * Complex.I * (α : ℂ) * (w u_m : ℂ)))
  set vdcInt : ℂ := ∫ u in u_m..u_p, Q' u * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ))
  have hvdc_pull : ∫ u in u_m..u_p, h_ibp' u * Complex.exp (Complex.I * ((Λ * ϕ u : ℝ) : ℂ)) =
      (1 / (κ : ℂ)) * vdcInt := by
    dsimp only [h_ibp', vdcInt]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have herr_id : (∫ u in u_m..u_p, g u * Complex.exp (Complex.I * ((Λ * ψ u : ℝ) : ℂ))) -
      (g 0 * (Real.sqrt (2 * Real.pi / (Λ * κ)) : ℂ) *
          Complex.exp (Complex.I * ((Λ * ψ 0 + Real.pi / 4 : ℝ) : ℂ)) +
        g u_p * Complex.exp (Complex.I * ((Λ * ψ u_p : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ψ' u_p : ℂ)) -
        g u_m * Complex.exp (Complex.I * ((Λ * ψ u_m : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ψ' u_m : ℂ))) =
      E₀ * (g 0 * fresRem - (1 / (Complex.I * (Λ : ℂ) * (κ : ℂ))) * vdcInt) := by
    rw [hint_tot, hibp_rem, hvdc_pull, ← hlead_id,
      ← hend_id u_p hup_mem hup.ne', ← hend_id u_m hum_mem hum.ne]
    dsimp only [fresRem]
    have hκ_c : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
    have hΛ_c : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ_pos.ne'
    field_simp [hκ_c, hΛ_c, Complex.I_ne_zero]
    ring
  rw [herr_id, norm_mul, hE₀_norm, one_mul]
  -- Bound Fresnel remainder
  have hfres_bd : ‖g 0 * fresRem‖ ≤
      (B₀ * (Real.sqrt 2 / κ ^ (3 / 2 : ℝ)) *
        (1 / ((-u_m) * sMin) ^ 3 + 1 / (u_p * sMin) ^ 3)) / Λ ^ (3 / 2 : ℝ) := by
    have h1 := norm_integral_cexp_quad_sub_le_of_one_le hα_ge hwm_neg hwp_pos
    change ‖fresRem‖ ≤ 1 / (2 * α ^ (3 / 2 : ℝ)) * (1 / (-w u_m) ^ 3 + 1 / (w u_p) ^ 3) at h1
    have hnum_pos : 0 < (-u_m) * sMin := mul_pos (neg_pos.mpr hum) hsMin_pos
    have h_inv_m : 1 / (-w u_m) ^ 3 ≤ 1 / ((-u_m) * sMin) ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hnum_pos 3) (pow_le_pow_left₀ hnum_pos.le hwm_ge 3)
    have h_inv_p : 1 / (w u_p) ^ 3 ≤ 1 / (u_p * sMin) ^ 3 :=
      one_div_le_one_div_of_le (pow_pos (mul_pos hup hsMin_pos) 3)
        (pow_le_pow_left₀ (by positivity) hwp_ge 3)
    have hα_rpow : 2 * α ^ (3 / 2 : ℝ) =
        (κ ^ (3 / 2 : ℝ) / Real.sqrt 2) * Λ ^ (3 / 2 : ℝ) := by
      dsimp only [α]
      rw [rpow_three_half_eq_mul_sqrt hα_pos.le, rpow_three_half_eq_mul_sqrt hκ.le,
        rpow_three_half_eq_mul_sqrt hΛ_pos.le]
      dsimp only [α]
      rw [Real.sqrt_div (mul_pos hΛ_pos hκ).le, Real.sqrt_mul hΛ_pos.le]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [norm_mul]
    calc ‖g 0‖ * ‖fresRem‖
        ≤ B₀ * (1 / (2 * α ^ (3 / 2 : ℝ)) * (1 / ((-u_m) * sMin) ^ 3 + 1 / (u_p * sMin) ^ 3)) := by
          refine mul_le_mul (hB₀ 0 h0_mem) (h1.trans ?_) (norm_nonneg _) hB₀_nn
          exact mul_le_mul_of_nonneg_left (add_le_add h_inv_m h_inv_p) (by positivity)
      _ = (B₀ * (Real.sqrt 2 / κ ^ (3 / 2 : ℝ)) *
            (1 / ((-u_m) * sMin) ^ 3 + 1 / (u_p * sMin) ^ 3)) / Λ ^ (3 / 2 : ℝ) := by
          rw [hα_rpow]
          have hκr : κ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
          have hΛr : Λ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hΛ_pos _).ne'
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          field_simp [hκr, hΛr, hs2]
  -- Bound Van der Corput integral
  set M_Q' := morseStationaryPhaseConst κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p
  have hvdc_raw := norm_integral_mul_exp_I_le_of_deriv2_ge_c1_within hmp
    (mul_pos hΛ_pos hκ₀)
    (F := fun x ↦ Λ * ϕ x) (F' := fun x ↦ Λ * ψ' x) (F'' := fun x ↦ Λ * ψ'' x)
    (fun x hx ↦ ((hψ1 x hx).sub_const (ψ 0)).const_mul Λ)
    (fun x hx ↦ (hψ2 x hx).const_mul Λ)
    (fun x hx ↦ mul_le_mul_of_nonneg_left (hcurv_lo x hx) hΛ_pos.le)
    hQ_d2 hQ''_cont
  have hvdc_int_bd : ∫ x in u_m..u_p, ‖Q'' x‖ ≤
      (u_p - u_m) *
        (let R : ℝ := max (-u_m) u_p
         let s₁Max : ℝ := M₃ / (6 * κ * sMin)
         let s₂Max : ℝ := M₄ / (12 * κ * sMin) + M₃ ^ 2 / (36 * κ ^ 2 * sMin ^ 3)
         let s₃Max : ℝ := M₅ / (20 * κ * sMin) + M₃ * M₄ / (24 * κ ^ 2 * sMin ^ 3) +
           M₃ ^ 3 / (72 * κ ^ 3 * sMin ^ 5)
         let w₂Max : ℝ := 2 * s₁Max + R * s₂Max
         let w₃Max : ℝ := 3 * s₂Max + R * s₃Max
         let M_H1 : ℝ := B₁ / w₁Min + B₀ * w₂Max / w₁Min ^ 2
         let M_H2 : ℝ := B₂ / w₁Min + 2 * B₁ * w₂Max / w₁Min ^ 2 + B₀ * w₃Max / w₁Min ^ 2 +
           2 * B₀ * w₂Max ^ 2 / w₁Min ^ 3
         let M_J0 : ℝ := B₃ / w₁Min + 3 * B₂ * w₂Max / w₁Min ^ 2 +
           2 * B₁ * w₃Max / w₁Min ^ 2 + 6 * B₁ * w₂Max ^ 2 / w₁Min ^ 3 +
           B₀ * s₃Max / w₁Min ^ 2 + 4 * B₀ * w₂Max * w₃Max / w₁Min ^ 3 +
           6 * B₀ * w₂Max ^ 3 / w₁Min ^ 4
         let M_F : ℝ := B₀ / w₁Min ^ 2
         let M_F1 : ℝ := B₁ / w₁Min ^ 2 + 2 * B₀ * w₂Max / w₁Min ^ 3
         let M_F2 : ℝ := B₂ / w₁Min ^ 2 + 4 * B₁ * w₂Max / w₁Min ^ 3 +
           2 * B₀ * w₃Max / w₁Min ^ 3 + 6 * B₀ * w₂Max ^ 2 / w₁Min ^ 4
         let M_I2 : ℝ := M_J0 / 3 + M_F * s₃Max + s₂Max * M_F1 +
           R * (s₃Max * M_F1 + s₂Max * M_F2) / 4
         M_I2 / sMin + M_H2 * s₁Max / sMin ^ 2 +
           M_H1 * (s₂Max / sMin ^ 2 + 2 * s₁Max ^ 2 / sMin ^ 3)) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hmp
      (hQ''_cont.norm.intervalIntegrable_of_Icc hmp) intervalIntegrable_const hQ''_bd
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1
  have hvdc_bd : ‖(1 / (Complex.I * (Λ : ℂ) * (κ : ℂ))) * vdcInt‖ ≤
      ((morseStationaryPhaseConst κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p -
        B₀ * (Real.sqrt 2 / κ ^ (3 / 2 : ℝ)) *
          (1 / ((-u_m) * sMin) ^ 3 + 1 / (u_p * sMin) ^ 3))) / Λ ^ (3 / 2 : ℝ) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hΛ_pos, abs_of_pos hκ]
    have hvdc' : ‖vdcInt‖ ≤ 4 * Real.sqrt 2 / (Real.sqrt Λ * Real.sqrt κ₀) *
        (‖Q' u_p‖ + ∫ x in u_m..u_p, ‖Q'' x‖) := by
      rw [← Real.sqrt_mul hΛ_pos.le]
      exact hvdc_raw
    have hsum_le := add_le_add (hQ'_bd u_p hup_mem) hvdc_int_bd
    have htot := (mul_le_mul_of_nonneg_left (hvdc'.trans
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))) (by positivity : 0 ≤ 1 / (Λ * κ)))
    refine htot.trans_eq ?_
    rw [morseStationaryPhaseConst_def, rpow_three_half_eq_mul_sqrt hΛ_pos.le]
    dsimp only [sMin, w₁Min]
    have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'
    have hΛs_ne : Real.sqrt Λ ≠ 0 := (Real.sqrt_pos.mpr hΛ_pos).ne'
    have hκ_ne : κ ≠ 0 := hκ.ne'
    have hκ₀s_ne : Real.sqrt κ₀ ≠ 0 := (Real.sqrt_pos.mpr hκ₀).ne'
    field_simp [hΛ_ne, hΛs_ne, hκ_ne, hκ₀s_ne]
    ring
  calc ‖g 0 * fresRem - (1 / (Complex.I * (Λ : ℂ) * (κ : ℂ))) * vdcInt‖
      ≤ ‖g 0 * fresRem‖ + ‖(1 / (Complex.I * (Λ : ℂ) * (κ : ℂ))) * vdcInt‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hfres_bd hvdc_bd
    _ = morseStationaryPhaseConst κ κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p / Λ ^ (3 / 2 : ℝ) := by ring

/-- Existential corollary of `Asymptotics.norm_integral_cexp_phase_sub_stationary_le`: for any $C^5$
phase `ψ` with `ψ' 0 = 0` and `ψ'' > 0` on `[u_m, u_p]` (`u_m < 0 < u_p`) and any $C^3$ amplitude
`g` on `[u_m, u_p]`, there exists a positive constant `C > 0` bounding the stationary-phase error
by `C / Λ ^ (3 / 2)` for all `Λ ≥ 2 / ψ'' 0`. -/
theorem exists_const_stationaryPhase_Icc
    {ψ ψ' ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ} {g g' g'' g''' : ℝ → ℂ} {κ₀ u_m u_p : ℝ}
    (hum : u_m < 0) (hup : 0 < u_p) (hκ₀ : 0 < κ₀) (h0 : ψ' 0 = 0)
    (hψ1 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ (ψ' x) x)
    (hψ2 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ' (ψ'' x) x)
    (hψ3 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ'' (ψ''' x) x)
    (hψ4 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ''' (ψ'''' x) x)
    (hψ5 : ∀ x ∈ Icc u_m u_p, HasDerivAt ψ'''' (ψ''''' x) x)
    (hψ5_cont : ContinuousOn ψ''''' (Icc u_m u_p))
    (hcurv_lo : ∀ x ∈ Icc u_m u_p, κ₀ ≤ ψ'' x)
    (hg1 : ∀ x ∈ Icc u_m u_p, HasDerivAt g (g' x) x)
    (hg2 : ∀ x ∈ Icc u_m u_p, HasDerivAt g' (g'' x) x)
    (hg3 : ∀ x ∈ Icc u_m u_p, HasDerivAt g'' (g''' x) x)
    (hg3_cont : ContinuousOn g''' (Icc u_m u_p)) :
    ∃ C > 0, ∀ Λ ≥ 2 / ψ'' 0,
      ‖(∫ u in u_m..u_p, g u * Complex.exp (Complex.I * ((Λ * ψ u : ℝ) : ℂ))) -
          (g 0 * (Real.sqrt (2 * Real.pi / (Λ * ψ'' 0)) : ℂ) *
              Complex.exp (Complex.I * ((Λ * ψ 0 + Real.pi / 4 : ℝ) : ℂ)) +
            g u_p * Complex.exp (Complex.I * ((Λ * ψ u_p : ℝ) : ℂ)) /
              (Complex.I * (Λ : ℂ) * (ψ' u_p : ℂ)) -
            g u_m * Complex.exp (Complex.I * ((Λ * ψ u_m : ℝ) : ℂ)) /
              (Complex.I * (Λ : ℂ) * (ψ' u_m : ℂ)))‖ ≤ C / Λ ^ (3 / 2 : ℝ) := by
  have hc2 : ContinuousOn ψ'' (Icc u_m u_p) := fun x hx ↦ (hψ3 x hx).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn ψ''' (Icc u_m u_p) :=
    fun x hx ↦ (hψ4 x hx).continuousAt.continuousWithinAt
  have hc4 : ContinuousOn ψ'''' (Icc u_m u_p) :=
    fun x hx ↦ (hψ5 x hx).continuousAt.continuousWithinAt
  have hcg0 : ContinuousOn g (Icc u_m u_p) := fun x hx ↦ (hg1 x hx).continuousAt.continuousWithinAt
  have hcg1 : ContinuousOn g' (Icc u_m u_p) := fun x hx ↦ (hg2 x hx).continuousAt.continuousWithinAt
  have hcg2 : ContinuousOn g'' (Icc u_m u_p) :=
    fun x hx ↦ (hg3 x hx).continuousAt.continuousWithinAt
  obtain ⟨M₂₀, hM₂₀⟩ := isCompact_Icc.bddAbove_image hc2.norm
  obtain ⟨M₃₀, hM₃₀⟩ := isCompact_Icc.bddAbove_image hc3.norm
  obtain ⟨M₄₀, hM₄₀⟩ := isCompact_Icc.bddAbove_image hc4.norm
  obtain ⟨M₅₀, hM₅₀⟩ := isCompact_Icc.bddAbove_image hψ5_cont.norm
  obtain ⟨B₀₀, hB₀₀⟩ := isCompact_Icc.bddAbove_image hcg0.norm
  obtain ⟨B₁₀, hB₁₀⟩ := isCompact_Icc.bddAbove_image hcg1.norm
  obtain ⟨B₂₀, hB₂₀⟩ := isCompact_Icc.bddAbove_image hcg2.norm
  obtain ⟨B₃₀, hB₃₀⟩ := isCompact_Icc.bddAbove_image hg3_cont.norm
  let M₂ := max 1 M₂₀
  let M₃ := max 0 M₃₀
  let M₄ := max 0 M₄₀
  let M₅ := max 0 M₅₀
  let B₀ := max 1 B₀₀
  let B₁ := max 0 B₁₀
  let B₂ := max 0 B₂₀
  let B₃ := max 0 B₃₀
  have hκ : 0 < ψ'' 0 := lt_of_lt_of_le hκ₀ (hcurv_lo 0 ⟨hum.le, hup.le⟩)
  refine ⟨morseStationaryPhaseConst (ψ'' 0) κ₀ M₂ M₃ M₄ M₅ B₀ B₁ B₂ B₃ u_m u_p,
    morseStationaryPhaseConst_pos hκ hκ₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hum hup,
    fun Λ hΛ ↦ norm_integral_cexp_phase_sub_stationary_le hum hup rfl hκ₀ h0 hΛ
      hψ1 hψ2 hψ3 hψ4 hψ5 hψ5_cont hcurv_lo
      (fun x hx ↦ (le_abs_self _).trans ((hM₂₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _)))
      (fun x hx ↦ (hM₃₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _))
      (fun x hx ↦ (hM₄₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _))
      (fun x hx ↦ (hM₅₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _))
      hg1 hg2 hg3 hg3_cont
      (fun x hx ↦ (hB₀₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _))
      (fun x hx ↦ (hB₁₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _))
      (fun x hx ↦ (hB₂₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _))
      (fun x hx ↦ (hB₃₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _))⟩

/-! ### Base-Case Stationary and Non-Stationary Witnesses -/

/-- Concrete quadratic-phase stationary witness instantiating
`Asymptotics.norm_integral_cexp_phase_sub_stationary_le` on `[-1, 1]` for `ψ(u) = u ^ 2 / 2` and
`g(u) = 1`, where `morseStationaryPhaseConst = 2 * √2`. -/
theorem norm_integral_cexp_quad_stationary_witness {Λ : ℝ} (hΛ : 2 ≤ Λ) :
    ‖(∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * ((Λ * (u ^ 2 / 2) : ℝ) : ℂ))) -
        ((Real.sqrt (2 * Real.pi / Λ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) +
          Complex.exp (Complex.I * ((Λ / 2 : ℝ) : ℂ)) / (Complex.I * (Λ : ℂ)) +
          Complex.exp (Complex.I * ((Λ / 2 : ℝ) : ℂ)) / (Complex.I * (Λ : ℂ)))‖ ≤
      2 * Real.sqrt 2 / Λ ^ (3 / 2 : ℝ) := by
  have h := norm_integral_cexp_phase_sub_stationary_le
    (ψ := fun u ↦ u ^ 2 / 2) (ψ' := fun u ↦ u) (ψ'' := fun _ ↦ 1)
    (ψ''' := fun _ ↦ 0) (ψ'''' := fun _ ↦ 0) (ψ''''' := fun _ ↦ 0)
    (g := fun _ ↦ 1) (g' := fun _ ↦ 0) (g'' := fun _ ↦ 0) (g''' := fun _ ↦ 0)
    (κ := 1) (κ₀ := 1) (M₂ := 1) (M₃ := 0) (M₄ := 0) (M₅ := 0)
    (B₀ := 1) (B₁ := 0) (B₂ := 0) (B₃ := 0) (u_m := -1) (u_p := 1) (Λ := Λ)
    (by norm_num) zero_lt_one rfl zero_lt_one rfl (by simpa using hΛ)
    (fun x _ ↦ ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
    (fun x _ ↦ hasDerivAt_id x)
    (fun x _ ↦ hasDerivAt_const x 1)
    (fun x _ ↦ hasDerivAt_const x 0)
    (fun x _ ↦ hasDerivAt_const x 0)
    continuousOn_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun x _ ↦ hasDerivAt_const x 1) (fun x _ ↦ hasDerivAt_const x 0)
    (fun x _ ↦ hasDerivAt_const x 0) continuousOn_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hconst : morseStationaryPhaseConst 1 1 1 0 0 0 1 0 0 0 (-1) 1 = 2 * Real.sqrt 2 := by
    rw [morseStationaryPhaseConst_def]
    simp only [div_self one_ne_zero, Real.sqrt_one, mul_one, zero_div, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, neg_neg, one_pow,
      Real.one_rpow, div_one]
    ring
  rw [hconst] at h
  refine (le_of_eq ?_).trans h
  congr 1
  have hΛ_c : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  simp only [one_mul, mul_one, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, zero_add,
    one_pow, even_two.neg_pow, Complex.ofReal_one, Complex.ofReal_neg]
  have h1 : ((Λ * (1 / 2) : ℝ) : ℂ) = ((Λ / 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi / 4 : ℂ) := by push_cast; rfl
  rw [h1, h2]
  field_simp [hΛ_c, Complex.I_ne_zero]
  ring

/-- Concrete non-stationary linear-phase witness on `[0, 1]` for `ψ(u) = u` (`ψ'(u) = 1 ≠ 0`) and
`g(u) = 1`: when `ψ' ≠ 0`, the oscillatory integral equals its $O(\Lambda^{-1})$ boundary
integration-by-parts difference identically with zero remainder (`≠ √(2π / Λ)`). -/
theorem norm_integral_cexp_nonstationary_linear_witness {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * ((Λ * u : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (Λ : ℂ)) - 1) / (Complex.I * (Λ : ℂ)) := by
  have hibp := oscillatory_nonstationary_ibp2_eq
    (ϕ := fun u ↦ u) (ϕ' := fun _ ↦ 1) (ϕ'' := fun _ ↦ 0) (ϕ''' := fun _ ↦ 0)
    (g := fun _ ↦ 1) (g' := fun _ ↦ 0) (g'' := fun _ ↦ 0)
    (a := 0) (b := 1) (Λ := Λ) zero_le_one hΛ
    (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hasDerivAt_const x 1) (fun x _ ↦ hasDerivAt_const x 0)
    continuousOn_const (fun _ _ ↦ one_ne_zero)
    (fun x _ ↦ hasDerivAt_const x 1) (fun x _ ↦ hasDerivAt_const x 0) continuousOn_const
  simp only [one_mul, mul_one, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
    Complex.ofReal_one, nonstationaryIBP1_zero_deriv, nonstationaryIBP2_zero_deriv,
    zero_div, zero_mul, sub_self, intervalIntegral.integral_zero, add_zero] at hibp
  rw [hibp, sub_div]

end Asymptotics
