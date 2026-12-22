/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
public import TauCeti.Analysis.PDE.Wave.DAlembert.Duhamel
public import TauCeti.Analysis.PDE.Wave.DAlembert.Estimates
public import TauCeti.Analysis.PDE.Wave.DAlembert.HalfWave
public import TauCeti.Analysis.PDE.Wave.DAlembert.Propagator

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The One-Dimensional Retarded Duhamel Wave Operator and Characteristic Regularity

For a real normed (or Banach) space `E` and a spacetime forcing field `F : ℝ → ℝ → E` (taking time
`t` first and space `x` second, matching `TauCeti.PDE.dAlembert`), the **one-dimensional retarded
Duhamel wave operator** is the iterated oriented interval integral over the solid backward
light-cone `Δ(t, x) = {(s, y) | s ∈ uIcc 0 t ∧ y ∈ uIcc (x - (t - s)) (x + (t - s))}`:

`waveDuhamel1D F t x := (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∫ y in (x - (t - s))..(x + (t - s)), F s y`.

This module develops the algebraic, characteristic, and classical regularity theory of
`waveDuhamel1D` and its interaction with `TauCeti.PDE.dAlembert`:
1. Algebraic API (`_def`, initial and zero-forcing `@[simp]` lemmas, negation, scalar
   multiplication, addition, subtraction, spatial reflection symmetry, backward light-cone
   congruence, sharp quadratic norm bound `‖waveDuhamel1D F t x‖ ≤ 2⁻¹ * t ^ 2 * M` attained by
   constant forcing `waveDuhamel1D (fun _ _ ↦ c) t x = (2⁻¹ * t ^ 2) • c`, scalar positivity and
   monotonicity, and finite-speed forward light-cone support propagation).
2. Characteristic null-coordinate identity (`α = s + y`, `β = s - y`): for `0 ≤ t` and jointly
   continuous forcing on `[0, t] × ℝ`, `waveDuhamel1D F t x` equals
   `4⁻¹ • ∫ β in -(t + x)..(t - x), ∫ α in -β..(t + x), F ((α + β) / 2) ((α - β) / 2)`.
3. Sharp `C¹` regularity on half-open slabs `[0, T) × ℝ` (`T > 0`) and globally on `ℝ × ℝ` under
   joint `C⁰` continuity of `F`, exact moving-boundary first-derivative formulas, and an explicit
   sharpness counterexample `F₀ t x = |x - t|` for which `waveDuhamel1D F₀` is `C¹` on `ℝ × ℝ`
   yet fails to be `C²` at `(1, 1)`.
4. Classical `C²` solvability `(∂_t² - ∂_x²)(waveDuhamel1D F) = F` on `[0, T) × ℝ` assuming
   spatial `C¹` regularity of `F` with **zero** temporal differentiability, together with a
   two-stage `C⁰ ⟹ C¹ ⟹ C²` semilinear mild-to-classical bootstrap for
   `u t x = dAlembert f g t x + waveDuhamel1D (fun s y ↦ N y (u s y)) t x`.

The converse Duhamel representation, backward light-cone unique continuation, and 1D exterior/wake
Huygens theory are developed downstream in `PaperLib.Analysis.Wave.LightCone1D`.

## Main declarations

* `PDE.waveDuhamel1D`, `PDE.waveDuhamel1D_def`
* `PDE.waveDuhamel1D_zero_left`, `PDE.waveDuhamel1D_zero_forcing`,
  `PDE.waveDuhamel1D_congr`, `PDE.waveDuhamel1D_neg`,
  `PDE.waveDuhamel1D_smul`, `PDE.waveDuhamel1D_add`,
  `PDE.waveDuhamel1D_sub`, `PDE.waveDuhamel1D_neg_space`,
  `PDE.waveDuhamel1D_const`, `PDE.norm_waveDuhamel1D_le`,
  `PDE.waveDuhamel1D_nonneg`, `PDE.waveDuhamel1D_mono`,
  `PDE.waveDuhamel1D_eq_zero_of_lt_abs`
* `PDE.waveDuhamel1D_eq_nullIntegral`
* `PDE.hasDerivWithinAt_waveDuhamel1D_time`,
  `PDE.derivWithin_waveDuhamel1D_time`, `PDE.derivWithin_waveDuhamel1D_zero`,
  `PDE.hasDerivAt_waveDuhamel1D_space`, `PDE.deriv_waveDuhamel1D_space`,
  `PDE.contDiffOn_one_waveDuhamel1D`, `PDE.hasDerivAt_waveDuhamel1D_time`,
  `PDE.contDiff_one_waveDuhamel1D`,
  `PDE.contDiff_one_waveDuhamel1D_abs_sub`,
  `PDE.not_contDiffAt_two_waveDuhamel1D_abs_sub`
* `PDE.contDiffOn_two_waveDuhamel1D`,
  `PDE.derivWithin_derivWithin_waveDuhamel1D_sub_deriv_deriv`,
  `PDE.contDiffOn_two_of_eq_dAlembert_add_waveDuhamel1D`

## References

* Shunsuke Kitamura, Katsuaki Morisawa, Hiroyuki Takamura, *The lifespan of classical solutions
  of semilinear wave equations with spatial weights and compactly supported data in one space
  dimension*, arXiv:2103.08156 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Function Filter MeasureTheory Metric Set TauCeti.PDE intervalIntegral
open scoped ContDiff Interval Topology

/-! ### Section 1: Retarded 1D Duhamel wave operator and light-cone algebra -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **one-dimensional retarded Duhamel wave operator** associated with a spacetime forcing
`F : ℝ → ℝ → E` (time first, space second), integrating `F` over the backward light-cone from
initial time `0` to `(t, x)`. -/
def waveDuhamel1D (F : ℝ → ℝ → E) (t x : ℝ) : E :=
  (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∫ y in (x - (t - s))..(x + (t - s)), F s y

/-- Explicit integral unfolding of `waveDuhamel1D`. -/
theorem waveDuhamel1D_def (F : ℝ → ℝ → E) (t x : ℝ) :
    waveDuhamel1D F t x =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∫ y in (x - (t - s))..(x + (t - s)), F s y := by
  rfl

/-- At initial time `t = 0`, the retarded Duhamel wave integral vanishes identically. -/
@[simp, grind =]
theorem waveDuhamel1D_zero_left (F : ℝ → ℝ → E) (x : ℝ) :
    waveDuhamel1D F 0 x = 0 := by
  simp [waveDuhamel1D_def]

/-- For zero forcing `F = 0`, the retarded Duhamel wave integral vanishes identically. -/
@[simp, grind =]
theorem waveDuhamel1D_zero_forcing (t x : ℝ) :
    waveDuhamel1D (0 : ℝ → ℝ → E) t x = 0 := by
  simp [waveDuhamel1D_def]

/-- For constant zero forcing `fun _ _ ↦ 0`, the retarded Duhamel wave integral vanishes. -/
@[simp, grind =]
theorem waveDuhamel1D_fun_zero (t x : ℝ) :
    waveDuhamel1D (fun _ _ ↦ (0 : E)) t x = 0 := by
  simp [waveDuhamel1D_def]

/-- **Backward light-cone congruence**: `waveDuhamel1D F t x` depends only on the values of `F` on
the backward light-cone `{(s, y) | s ∈ uIcc 0 t ∧ y ∈ uIcc (x - (t - s)) (x + (t - s))}`. -/
theorem waveDuhamel1D_congr {F₁ F₂ : ℝ → ℝ → E} {t x : ℝ}
    (h : ∀ s ∈ uIcc 0 t, ∀ y ∈ uIcc (x - (t - s)) (x + (t - s)), F₁ s y = F₂ s y) :
    waveDuhamel1D F₁ t x = waveDuhamel1D F₂ t x := by
  rw [waveDuhamel1D_def, waveDuhamel1D_def]
  congr 1
  exact integral_congr fun s hs ↦ integral_congr fun y hy ↦ h s hs y hy

/-- Negating the forcing negates `waveDuhamel1D`. -/
@[simp]
theorem waveDuhamel1D_neg (F : ℝ → ℝ → E) (t x : ℝ) :
    waveDuhamel1D (-F) t x = -waveDuhamel1D F t x := by
  simp [waveDuhamel1D_def]

/-- Real scalar multiplication commutes with `waveDuhamel1D`. -/
theorem waveDuhamel1D_smul (c : ℝ) (F : ℝ → ℝ → E) (t x : ℝ) :
    waveDuhamel1D (c • F) t x = c • waveDuhamel1D F t x := by
  simp [waveDuhamel1D_def, smul_comm (2 : ℝ)⁻¹ c]

/-- Spatial reflection symmetry: reflecting the spatial variable of `F` reflects the evaluation
point of `waveDuhamel1D`. -/
theorem waveDuhamel1D_neg_space (F : ℝ → ℝ → E) (t x : ℝ) :
    waveDuhamel1D (fun s y ↦ F s (-y)) t x = waveDuhamel1D F t (-x) := by
  rw [waveDuhamel1D_def, waveDuhamel1D_def]
  congr 1
  refine integral_congr fun s _ ↦ ?_
  rw [integral_comp_neg]
  have h1 : -(x + (t - s)) = -x - (t - s) := by ring
  have h2 : -(x - (t - s)) = -x + (t - s) := by ring
  rw [h1, h2]

private lemma mem_Icc_sub_abs_add_abs {t x s y : ℝ} (hs : s ∈ uIcc 0 t)
    (hy : y ∈ uIcc (x - (t - s)) (x + (t - s))) :
    y ∈ Icc (x - |t|) (x + |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hs
    have hle : x - (t - s) ≤ x + (t - s) := by linarith [hs.2]
    rw [uIcc_of_le hle] at hy
    rw [abs_of_nonneg ht]
    exact ⟨by linarith [hy.1, hs.1], by linarith [hy.2, hs.1]⟩
  · rw [uIcc_of_ge ht] at hs
    have hge : x + (t - s) ≤ x - (t - s) := by linarith [hs.1]
    rw [uIcc_of_ge hge] at hy
    rw [abs_of_nonpos ht]
    exact ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.2]⟩

private lemma intervalIntegrable_inner_of_continuousOn {F : ℝ → ℝ → E} {t x : ℝ}
    (hF : ContinuousOn (uncurry F) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|))) :
    (∀ s ∈ uIcc 0 t, IntervalIntegrable (F s) volume (x - (t - s)) (x + (t - s))) ∧
      IntervalIntegrable (fun s ↦ ∫ y in (x - (t - s))..(x + (t - s)), F s y) volume 0 t := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · refine (hF.comp (continuous_const.prodMk continuous_id).continuousOn ?_).intervalIntegrable
    intro y hy
    exact ⟨hs, mem_Icc_sub_abs_add_abs hs hy⟩
  · have hswap : ContinuousOn (uncurry fun y s ↦ F s y)
        (Icc (x - |t|) (x + |t|) ×ˢ Icc (min 0 t) (max 0 t)) :=
      hF.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hcont := intervalIntegral.continuousOn_integral_of_continuousOn hswap
      (continuousOn_const.sub (continuousOn_const.sub continuousOn_id))
      (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
      (fun s hs ↦ mem_Icc_sub_abs_add_abs (s := s) hs left_mem_uIcc)
      (fun s hs ↦ mem_Icc_sub_abs_add_abs (s := s) hs right_mem_uIcc)
    exact ContinuousOn.intervalIntegrable (by simpa [uIcc] using hcont)

/-- Linearity of `waveDuhamel1D` under addition of forcings continuous on the compact rectangle
`uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)`. -/
theorem waveDuhamel1D_add {F₁ F₂ : ℝ → ℝ → E} {t x : ℝ}
    (hF₁ : ContinuousOn (uncurry F₁) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)))
    (hF₂ : ContinuousOn (uncurry F₂) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|))) :
    waveDuhamel1D (F₁ + F₂) t x = waveDuhamel1D F₁ t x + waveDuhamel1D F₂ t x := by
  obtain ⟨hin₁, hout₁⟩ := intervalIntegrable_inner_of_continuousOn hF₁
  obtain ⟨hin₂, hout₂⟩ := intervalIntegrable_inner_of_continuousOn hF₂
  rw [waveDuhamel1D_def, waveDuhamel1D_def, waveDuhamel1D_def, ← smul_add]
  congr 1
  have hcongr : ∫ s in (0 : ℝ)..t, (∫ y in (x - (t - s))..(x + (t - s)), F₁ s y + F₂ s y) =
      ∫ s in (0 : ℝ)..t,
        ((∫ y in (x - (t - s))..(x + (t - s)), F₁ s y) +
          ∫ y in (x - (t - s))..(x + (t - s)), F₂ s y) :=
    integral_congr fun s hs ↦ integral_add (hin₁ s hs) (hin₂ s hs)
  exact hcongr.trans (integral_add hout₁ hout₂)

/-- Linearity of `waveDuhamel1D` under subtraction of forcings continuous on the compact rectangle
`uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)`. -/
theorem waveDuhamel1D_sub {F₁ F₂ : ℝ → ℝ → E} {t x : ℝ}
    (hF₁ : ContinuousOn (uncurry F₁) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)))
    (hF₂ : ContinuousOn (uncurry F₂) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|))) :
    waveDuhamel1D (F₁ - F₂) t x = waveDuhamel1D F₁ t x - waveDuhamel1D F₂ t x := by
  have hneg : ContinuousOn (uncurry (-F₂)) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)) := hF₂.neg
  rw [sub_eq_add_neg, waveDuhamel1D_add hF₁ hneg, waveDuhamel1D_neg, ← sub_eq_add_neg]

private lemma integral_two_mul_sub (a b t : ℝ) :
    ∫ s in a..b, 2 * (t - s) = -(t - b) ^ 2 - -(t - a) ^ 2 := by
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun r : ℝ ↦ -(t - r) ^ 2) (2 * (t - s)) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ -(t - r) ^ 2) (-(↑2 * (t - s) ^ (2 - 1) * (0 - 1))) s :=
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).pow 2).neg
    exact h1.congr_deriv (by ring)
  exact integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)

/-- Constant forcing evaluation: in a complete normed space, `waveDuhamel1D (fun _ _ ↦ c) t x`
equals `(2⁻¹ * t ^ 2) • c` for all `t, x : ℝ`. -/
@[simp]
theorem waveDuhamel1D_const [CompleteSpace E] (c : E) (t x : ℝ) :
    waveDuhamel1D (fun _ _ ↦ c) t x = ((2 : ℝ)⁻¹ * t ^ 2) • c := by
  rw [waveDuhamel1D_def]
  have hinner : ∀ s : ℝ, (∫ _ in (x - (t - s))..(x + (t - s)), c) = (2 * (t - s)) • c := by
    intro s
    rw [intervalIntegral.integral_const]
    congr 1
    ring
  simp_rw [hinner, intervalIntegral.integral_smul_const, integral_two_mul_sub, smul_smul]
  congr 1
  ring

/-- **Sharp quadratic growth bound**: if `‖F s y‖ ≤ M` throughout the backward light-cone of
`(t, x)`, then `‖waveDuhamel1D F t x‖ ≤ 2⁻¹ * t ^ 2 * M`. -/
theorem norm_waveDuhamel1D_le {F : ℝ → ℝ → E} {t x M : ℝ}
    (hM : ∀ s ∈ uIcc 0 t, ∀ y ∈ uIcc (x - (t - s)) (x + (t - s)), ‖F s y‖ ≤ M) :
    ‖waveDuhamel1D F t x‖ ≤ (2 : ℝ)⁻¹ * t ^ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg (F t x)).trans (hM t right_mem_uIcc x (by simp))
  rw [waveDuhamel1D_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hinner : ∀ s ∈ Ι 0 t,
      ‖∫ y in (x - (t - s))..(x + (t - s)), F s y‖ ≤ M * (2 * |t - s|) := by
    intro s hs
    have hs' : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
    refine (norm_integral_le_of_norm_le_const fun y hy ↦
      hM s hs' y (uIoc_subset_uIcc hy)).trans ?_
    have hlen : |(x + (t - s)) - (x - (t - s))| = 2 * |t - s| := by
      rw [show (x + (t - s)) - (x - (t - s)) = 2 * (t - s) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
    rw [hlen]
  rcases le_total 0 t with ht | ht
  · have houter : ‖∫ s in (0 : ℝ)..t, ∫ y in (x - (t - s))..(x + (t - s)), F s y‖ ≤
        ∫ s in (0 : ℝ)..t, M * (2 * (t - s)) := by
      refine norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs ↦ ?_)
        ((continuous_const.mul
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      have hs' : s ∈ Ι 0 t := by rwa [uIoc_of_le ht]
      simpa [abs_of_nonneg (sub_nonneg.mpr hs.2)] using hinner s hs'
    rw [intervalIntegral.integral_const_mul, integral_two_mul_sub] at houter
    linarith [mul_le_mul_of_nonneg_left houter (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  · rw [integral_symm, norm_neg]
    have houter : ‖∫ s in t..(0 : ℝ), ∫ y in (x - (t - s))..(x + (t - s)), F s y‖ ≤
        ∫ s in t..(0 : ℝ), (-M) * (2 * (t - s)) := by
      refine norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs ↦ ?_)
        ((continuous_const.mul
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      have hs' : s ∈ Ι 0 t := by rwa [uIoc_of_ge ht]
      have hts : |t - s| = s - t := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
      calc ‖∫ y in (x - (t - s))..(x + (t - s)), F s y‖
          ≤ M * (2 * |t - s|) := hinner s hs'
        _ = (-M) * (2 * (t - s)) := by rw [hts]; ring
    rw [intervalIntegral.integral_const_mul, integral_two_mul_sub] at houter
    linarith [mul_le_mul_of_nonneg_left houter (by positivity : (0 : ℝ) ≤ 2⁻¹)]

/-- Scalar positivity: for `0 ≤ t`, if a real forcing `F` is nonnegative on the backward light-cone
of `(t, x)`, then `0 ≤ waveDuhamel1D F t x`. -/
theorem waveDuhamel1D_nonneg {F : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hF : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc (x - (t - s)) (x + (t - s)), 0 ≤ F s y) :
    0 ≤ waveDuhamel1D F t x := by
  rw [waveDuhamel1D_def]
  refine smul_nonneg (by positivity) (integral_nonneg ht fun s hs ↦ ?_)
  exact integral_nonneg (by linarith [hs.2]) (hF s hs)

/-- Scalar monotonicity: for `0 ≤ t`, pointwise inequality on the backward light-cone of `(t, x)`
for continuous forcings implies `waveDuhamel1D F₁ t x ≤ waveDuhamel1D F₂ t x`. -/
theorem waveDuhamel1D_mono {F₁ F₂ : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hF₁ : ContinuousOn (uncurry F₁) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hF₂ : ContinuousOn (uncurry F₂) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hle : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc (x - (t - s)) (x + (t - s)), F₁ s y ≤ F₂ s y) :
    waveDuhamel1D F₁ t x ≤ waveDuhamel1D F₂ t x := by
  have hF₁' : ContinuousOn (uncurry F₁) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)) := by
    rwa [uIcc_of_le ht, abs_of_nonneg ht]
  have hF₂' : ContinuousOn (uncurry F₂) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)) := by
    rwa [uIcc_of_le ht, abs_of_nonneg ht]
  rw [← sub_nonneg, ← waveDuhamel1D_sub hF₂' hF₁']
  exact waveDuhamel1D_nonneg ht fun s hs y hy ↦ sub_nonneg.mpr (hle s hs y hy)

/-- **Forward light-cone support propagation**: if `0 ≤ t`, `t + R < |x|`, and `F s y = 0` outside
the expanding spatial ball `|y| ≤ s + R` for `s ∈ [0, t]`, then `waveDuhamel1D F t x = 0`. -/
theorem waveDuhamel1D_eq_zero_of_lt_abs {F : ℝ → ℝ → E} {t x R : ℝ} (ht : 0 ≤ t)
    (hx : t + R < |x|) (hsupp : ∀ s ∈ Icc 0 t, ∀ y, s + R < |y| → F s y = 0) :
    waveDuhamel1D F t x = 0 := by
  rw [← waveDuhamel1D_zero_forcing (E := E) t x]
  refine waveDuhamel1D_congr fun s hs y hy ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [uIcc_of_le (by linarith [hs.2])] at hy
  have hxy : |x - y| ≤ t - s := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have htri : |x| ≤ |y| + |x - y| := by
    simpa [sub_add_cancel] using abs_add_le y (x - y)
  exact hsupp s hs y (by linarith)

end Basic

/-! ### Section 2: Characteristic / null coordinate identity -/

section NullCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Characteristic null-coordinate representation of `waveDuhamel1D`**: for `0 ≤ t` and `F`
jointly continuous on `[0, t] × ℝ`, changing variables to `α = s + y` and `β = s - y` gives
`waveDuhamel1D F t x = 4⁻¹ • ∫ β in -(t+x)..(t-x), ∫ α in -β..(t+x), F ((α+β)/2) ((α-β)/2)`. -/
theorem waveDuhamel1D_eq_nullIntegral {F : ℝ → ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) (hF : ContinuousOn (uncurry F) (Icc 0 t ×ˢ univ)) :
    waveDuhamel1D F t x =
      (4 : ℝ)⁻¹ • ∫ β in (-(t + x))..(t - x),
        ∫ α in (-β)..(t + x), F ((α + β) / 2) ((α - β) / 2) := by
  rw [waveDuhamel1D_def]
  have hstep_a : ∀ s : ℝ,
      (∫ y in (x - (t - s))..(x + (t - s)), F s y) =
        ∫ β in (2 * s - t - x)..(t - x), F s (s - β) := by
    intro s
    have hsub : (fun y ↦ F s y) = fun y ↦ (fun β ↦ F s (s - β)) (s - y) := by
      ext y; ring_nf
    rw [hsub, integral_comp_sub_left (fun β ↦ F s (s - β)) s]
    have h1 : s - (x + (t - s)) = 2 * s - t - x := by ring
    have h2 : s - (x - (t - s)) = t - x := by ring
    rw [h1, h2]
  simp_rw [hstep_a]
  let K₁ : Set ℝ := Icc 0 t
  let K₂ : Set ℝ := Icc (-(t + x)) (t - x)
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 2 * q.1 - t - x ≤ q.2}
  let G : ℝ → ℝ → E := fun s β ↦ if 2 * s - t - x ≤ β then F s (s - β) else 0
  have hK₂_le : -(t + x) ≤ t - x := by linarith
  have hT_meas : MeasurableSet T :=
    (isClosed_le (((continuous_const.mul continuous_fst).sub continuous_const).sub continuous_const)
      continuous_snd).measurableSet
  have hbase_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 (q.1 - q.2)) (K₁ ×ˢ K₂) :=
    hF.comp (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).continuousOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hG_eq : uncurry G = T.indicator (fun q ↦ F q.1 (q.1 - q.2)) := by
    ext ⟨s, β⟩; simp [G, T, indicator]
  have hG_int : Integrable (uncurry G) ((volume.restrict K₁).prod (volume.restrict K₂)) := by
    rw [Measure.prod_restrict, hG_eq]
    exact (hbase_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hT_meas
  have hLHS : (∫ s in (0 : ℝ)..t, ∫ β in (2 * s - t - x)..(t - x), F s (s - β)) =
      ∫ s in K₁, ∫ β in K₂, G s β := by
    rw [integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hs_le : 2 * s - t - x ≤ t - x := by linarith [hs.2]
    have hs_ge : -(t + x) ≤ 2 * s - t - x := by linarith [hs.1]
    rw [integral_of_le hs_le, ← integral_Icc_eq_integral_Ioc]
    have hset : Icc (2 * s - t - x) (t - x) = K₂ ∩ Ici (2 * s - t - x) := by
      ext β; simp only [K₂, mem_Icc, mem_inter_iff, mem_Ici]
      exact ⟨fun h ↦ ⟨⟨hs_ge.trans h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
    have hind : ∀ β, G s β = (Ici (2 * s - t - x)).indicator (fun β ↦ F s (s - β)) β := by
      intro β; simp [G, indicator]
    simp_rw [hind]
    rw [setIntegral_indicator measurableSet_Ici, ← hset]
  have hRHS_mid : (∫ β in K₂, ∫ s in K₁, G s β) =
      ∫ β in (-(t + x))..(t - x), ∫ s in (0 : ℝ)..((β + t + x) / 2), F s (s - β) := by
    rw [integral_of_le hK₂_le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun β hβ ↦ ?_
    have hβ0 : 0 ≤ (β + t + x) / 2 := by linarith [hβ.1]
    have hβt : (β + t + x) / 2 ≤ t := by linarith [hβ.2]
    rw [integral_of_le hβ0, ← integral_Icc_eq_integral_Ioc]
    have hset : K₁ ∩ Iic ((β + t + x) / 2) = Icc 0 ((β + t + x) / 2) := by
      ext s; simp only [K₁, mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hβt⟩, h.2⟩⟩
    have hind : ∀ s, G s β = (Iic ((β + t + x) / 2)).indicator (fun s ↦ F s (s - β)) s := by
      intro s
      simp only [G, indicator, mem_Iic]
      split_ifs <;> first | rfl | linarith
    simp_rw [hind]
    rw [setIntegral_indicator measurableSet_Iic, hset]
  rw [hLHS, MeasureTheory.integral_integral_swap hG_int, hRHS_mid]
  have hstep_c : ∀ β : ℝ,
      (∫ s in (0 : ℝ)..((β + t + x) / 2), F s (s - β)) =
        (2 : ℝ)⁻¹ • ∫ α in (-β)..(t + x), F ((α + β) / 2) ((α - β) / 2) := by
    intro β
    have hsub : (fun s ↦ F s (s - β)) =
        fun s ↦ (fun α ↦ F ((α + β) / 2) ((α - β) / 2)) (2 * s - β) := by
      ext s; congr 1 <;> ring
    rw [hsub, integral_comp_mul_sub (fun α ↦ F ((α + β) / 2) ((α - β) / 2)) two_ne_zero β]
    have h1 : 2 * (0 : ℝ) - β = -β := by ring
    have h2 : 2 * ((β + t + x) / 2) - β = t + x := by ring
    rw [h1, h2]
  simp_rw [hstep_c, intervalIntegral.integral_smul, smul_smul]
  norm_num

end NullCoordinates

/-! ### Section 3: `C¹` regularity on `[0, T) × ℝ` and `ℝ × ℝ`, plus non-`C²` kink sharpness -/

section OpenPlanarPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet differentiability of a planar map from two-sided partial derivatives with a continuous
second-variable partial derivative on an open set. -/
private lemma hasFDerivAt_of_partials_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f ft fx : ℝ × ℝ → E}
    (hdt : ∀ p ∈ Ω, HasDerivAt (fun s ↦ f (s, p.2)) (ft p) p.1)
    (hdx : ∀ p ∈ Ω, HasDerivAt (fun y ↦ f (p.1, y)) (fx p) p.2)
    (hfx : ContinuousOn fx Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasFDerivAt f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ft p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fx p)) p := by
  rcases p with ⟨t, x⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ (t, x) hp
  obtain ⟨δ₂, hδ₂, hfx_bd⟩ :=
    Metric.continuousAt_iff.mp (hfx.continuousAt (hΩ.mem_nhds hp)) (c / 2) (half_pos hc)
  obtain ⟨δ₃, hδ₃, hdt_bd⟩ :=
    Metric.mem_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp (hdt (t, x) hp)).bound (half_pos hc))
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  filter_upwards [Metric.ball_mem_nhds (t, x) hδ] with ⟨s, y⟩ hsy
  have hsy_d : dist (s, y) (t, x) < δ := Metric.mem_ball.mp hsy
  have hdist_s : |s - t| < δ := (le_max_left _ _).trans_lt (by rwa [Prod.dist_eq] at hsy_d)
  have hdist_y : |y - x| < δ := (le_max_right _ _).trans_lt (by rwa [Prod.dist_eq] at hsy_d)
  have hterm_t : ‖f (s, x) - f (t, x) - (s - t) • ft (t, x)‖ ≤ (c / 2) * |s - t| := by
    have hs₃ : s ∈ Metric.ball t δ₃ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hdist_s.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa [Real.norm_eq_abs] using hdt_bd hs₃
  have hzx_le : ∀ z ∈ uIcc x y, |z - x| ≤ |y - x| := by
    intro z hz
    rcases le_total x y with hxy | hyx
    · rw [uIcc_of_le hxy] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [hz.2]
    · rw [uIcc_of_ge hyx] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
      linarith [hz.1]
  have hterm_x : ‖f (s, y) - f (s, x) - (y - x) • fx (t, x)‖ ≤ (c / 2) * |y - x| := by
    let g : ℝ → E := fun z ↦ f (s, z) - (z - x) • fx (t, x)
    have hg_deriv : ∀ z ∈ uIcc x y,
        HasDerivWithinAt g (fx (s, z) - fx (t, x)) (uIcc x y) z := by
      intro z hz
      have hsz_Ω : (s, z) ∈ Ω := hball₁ <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hdist_s.trans_le (min_le_left _ _),
          ((hzx_le z hz).trans_lt hdist_y).trans_le (min_le_left _ _)⟩
      have hd2 : HasDerivAt (fun z : ℝ ↦ (z - x) • fx (t, x)) (fx (t, x)) z := by
        simpa using ((hasDerivAt_id z).sub_const x).smul_const (fx (t, x))
      exact ((hdx (s, z) hsz_Ω).sub hd2).hasDerivWithinAt
    have hg_bd : ∀ z ∈ uIcc x y, ‖fx (s, z) - fx (t, x)‖ ≤ c / 2 := by
      intro z hz
      have hsz_δ₂ : dist (s, z) (t, x) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hdist_s.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          ((hzx_le z hz).trans_lt hdist_y).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      exact (dist_eq_norm (fx (s, z)) (fx (t, x)) ▸ (hfx_bd hsz_δ₂).le)
    have hmvt := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bd left_mem_uIcc right_mem_uIcc
    have hgyx : g y - g x = f (s, y) - f (s, x) - (y - x) • fx (t, x) := by
      dsimp only [g]
      rw [sub_self, zero_smul, sub_zero]
      abel
    rwa [hgyx, Real.norm_eq_abs] at hmvt
  have hnorm_s : |s - t| ≤ ‖(s, y) - (t, x)‖ := le_max_left _ _
  have hnorm_y : |y - x| ≤ ‖(s, y) - (t, x)‖ := le_max_right _ _
  have hsplit : f (s, y) - f (t, x) -
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ft (t, x)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fx (t, x))) ((s, y) - (t, x))) =
      (f (s, y) - f (s, x) - (y - x) • fx (t, x)) +
        (f (s, x) - f (t, x) - (s - t) • ft (t, x)) := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      Prod.fst_sub, Prod.snd_sub, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    abel
  rw [hsplit]
  calc ‖(f (s, y) - f (s, x) - (y - x) • fx (t, x)) +
        (f (s, x) - f (t, x) - (s - t) • ft (t, x))‖
      ≤ ‖f (s, y) - f (s, x) - (y - x) • fx (t, x)‖ +
          ‖f (s, x) - f (t, x) - (s - t) • ft (t, x)‖ := norm_add_le _ _
    _ ≤ (c / 2) * |y - x| + (c / 2) * |s - t| := add_le_add hterm_x hterm_t
    _ ≤ (c / 2) * ‖(s, y) - (t, x)‖ + (c / 2) * ‖(s, y) - (t, x)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm_y (half_pos hc).le)
          (mul_le_mul_of_nonneg_left hnorm_s (half_pos hc).le)
    _ = c * ‖(s, y) - (t, x)‖ := by ring

/-- Upgrading `ContDiffOn ℝ n` partial derivatives to `ContDiffOn ℝ (n + 1)` on an open set. -/
private lemma contDiffOn_succ_of_partials_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {n : ℕ}
    {f ft fx : ℝ × ℝ → E}
    (hdt : ∀ p ∈ Ω, HasDerivAt (fun s ↦ f (s, p.2)) (ft p) p.1)
    (hdx : ∀ p ∈ Ω, HasDerivAt (fun y ↦ f (p.1, y)) (fx p) p.2)
    (hft : ContDiffOn ℝ n ft Ω) (hfx : ContDiffOn ℝ n fx Ω) :
    ContDiffOn ℝ (n + 1 : ℕ) f Ω := by
  have hFD : ∀ p ∈ Ω, HasFDerivAt f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ft p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fx p)) p :=
    fun p hp ↦ hasFDerivAt_of_partials_isOpen hΩ hdt hdx hfx.continuousOn hp
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun p hp ↦ (hFD p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hL : ContDiffOn ℝ n
      (fun p ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ft p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fx p)) Ω :=
    (contDiffOn_const.smulRight hft).add (contDiffOn_const.smulRight hfx)
  exact hL.congr fun p hp ↦ (hFD p hp).fderiv

end OpenPlanarPartials

section OpenHalfPlaneDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of `(t, x) ↦ ∫ s in 0..t, H s t x` on `Iio T ×ˢ univ` (`0 < T`). -/
private lemma continuousOn_integral_zero_fst {T : ℝ} (hT : 0 < T) {H : ℝ → ℝ → ℝ → E}
    (hH : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ H q.1 q.2.1 q.2.2) (Iio T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, H s p.1 p.2) (Iio T ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ hp₀
  have ht₀ : t₀ < T := hp₀.1
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := (T - t₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let A := min 0 (t₀ - δ)
  let B := max 0 (t₀ + δ)
  have hB_lt : B < T := max_lt hT (by dsimp [δ]; linarith)
  let P : Set (ℝ × ℝ) := Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc (x₀ - δ) (x₀ + δ)
  have hK_compact : IsCompact (Icc A B ×ˢ P) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hH_K : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ H q.1 q.2.1 q.2.2) (Icc A B ×ˢ P) :=
    hH.mono fun q hq ↦ ⟨hq.1.2.trans_lt hB_lt, mem_univ _⟩
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hH_K
  let M' := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  obtain ⟨η, hη, hH_unif⟩ := (Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hH_K)) (ε / (2 * (|t₀| + 1))) (by positivity)
  let r := min δ (min η (ε / (2 * M')))
  refine ⟨r, lt_min hδ (lt_min hη (by positivity)), ?_⟩
  rintro ⟨t, x⟩ htx
  have hdist_t : |t - t₀| < r := (le_max_left _ _).trans_lt (by rwa [Prod.dist_eq] at htx)
  have hdist_x : |x - x₀| < r := (le_max_right _ _).trans_lt (by rwa [Prod.dist_eq] at htx)
  have hr_δ : r ≤ δ := min_le_left _ _
  have hr_η : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hr_M : r ≤ ε / (2 * M') := (min_le_right _ _).trans (min_le_right _ _)
  have htx_P : (t, x) ∈ P := ⟨⟨by linarith [(abs_lt.mp (hdist_t.trans_le hr_δ)).1],
      by linarith [(abs_lt.mp (hdist_t.trans_le hr_δ)).2]⟩,
    ⟨by linarith [(abs_lt.mp (hdist_x.trans_le hr_δ)).1],
      by linarith [(abs_lt.mp (hdist_x.trans_le hr_δ)).2]⟩⟩
  have ht₀x₀_P : (t₀, x₀) ∈ P := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h0_AB : (0 : ℝ) ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₀_AB : t₀ ∈ Icc A B :=
    ⟨(min_le_right _ _).trans (by linarith), (by linarith : t₀ ≤ t₀ + δ).trans (le_max_right _ _)⟩
  have ht_AB : t ∈ Icc A B :=
    ⟨(min_le_right _ _).trans htx_P.1.1, htx_P.1.2.trans (le_max_right _ _)⟩
  have hint_slice : ∀ p ∈ P, ∀ a ∈ Icc A B, ∀ b ∈ Icc A B,
      IntervalIntegrable (fun s ↦ H s p.1 p.2) volume a b := by
    intro p hp a ha b hb
    refine (hH_K.comp (continuous_id.prodMk continuous_const).continuousOn ?_).intervalIntegrable
    intro s hs
    exact ⟨(convex_Icc A B).ordConnected.uIcc_subset ha hb hs, hp⟩
  have hsplit_int : (∫ s in (0 : ℝ)..t, H s t x) - (∫ s in (0 : ℝ)..t₀, H s t₀ x₀) =
      (∫ s in (0 : ℝ)..t₀, (H s t x - H s t₀ x₀)) + ∫ s in t₀..t, H s t x := by
    have h1 := integral_add_adjacent_intervals (hint_slice (t, x) htx_P 0 h0_AB t₀ ht₀_AB)
      (hint_slice (t, x) htx_P t₀ ht₀_AB t ht_AB)
    have h2 := intervalIntegral.integral_sub (hint_slice (t, x) htx_P 0 h0_AB t₀ ht₀_AB)
      (hint_slice (t₀, x₀) ht₀x₀_P 0 h0_AB t₀ ht₀_AB)
    dsimp only at h1 h2
    rw [← h1, h2]
    abel
  rw [dist_eq_norm, hsplit_int]
  have hb₁ : ‖∫ s in (0 : ℝ)..t₀, (H s t x - H s t₀ x₀)‖ < ε / 2 := by
    have hle := norm_integral_le_of_norm_le_const (C := ε / (2 * (|t₀| + 1))) fun s hs ↦ by
      have hs_AB : s ∈ Icc A B :=
        (convex_Icc A B).ordConnected.uIcc_subset h0_AB ht₀_AB (uIoc_subset_uIcc hs)
      have hd : dist (s, (t, x)) (s, (t₀, x₀)) < η := by
        simpa [Prod.dist_eq] using htx.trans_le hr_η
      exact (dist_eq_norm (H s t x) (H s t₀ x₀) ▸
        (hH_unif (s, (t, x)) ⟨hs_AB, htx_P⟩ (s, (t₀, x₀)) ⟨hs_AB, ht₀x₀_P⟩ hd).le)
    have hstrict : ε / (2 * (|t₀| + 1)) * |t₀ - 0| < ε / 2 := by
      rw [sub_zero, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg t₀]
    exact hle.trans_lt hstrict
  have hb₂ : ‖∫ s in t₀..t, H s t x‖ < ε / 2 := by
    have hle := norm_integral_le_of_norm_le_const (C := M') fun s hs ↦ by
      have hs_AB : s ∈ Icc A B :=
        (convex_Icc A B).ordConnected.uIcc_subset ht₀_AB ht_AB (uIoc_subset_uIcc hs)
      exact (hM (s, (t, x)) ⟨hs_AB, htx_P⟩).trans
        ((le_max_left M 0).trans (by dsimp [M']; linarith))
    have hstrict : M' * |t - t₀| < ε / 2 := by
      calc M' * |t - t₀| < M' * (ε / (2 * M')) :=
            mul_lt_mul_of_pos_left (hdist_t.trans_le hr_M) hM'_pos
        _ = ε / 2 := by field_simp [hM'_pos.ne']
    exact hle.trans_lt hstrict
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Continuity of the spatial primitive `(s, u) ↦ ∫ y in 0..u, G s y` on `Iio T ×ˢ univ`. -/
private lemma continuousOn_spatialPrimitive {T : ℝ} {G : ℝ → ℝ → E}
    (hG : ContinuousOn (uncurry G) (Iio T ×ˢ univ)) :
    ContinuousOn (uncurry fun s u : ℝ ↦ ∫ y in (0 : ℝ)..u, G s y) (Iio T ×ˢ univ) := by
  let P : ℝ → ℝ → E := fun s u ↦ ∫ y in (0 : ℝ)..u, G s y
  have hGs_cont : ∀ s < T, Continuous (G s) := fun s hs ↦
    continuous_iff_continuousAt.mpr fun y ↦
      (hG.continuousAt ((isOpen_Iio.prod isOpen_univ).mem_nhds
        (show (s, y) ∈ Iio T ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ y⟩))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  intro ⟨s₀, u₀⟩ hp₀
  have hs₀ : s₀ < T := hp₀.1
  let δs := (T - s₀) / 2
  have hδs : 0 < δs := by dsimp [δs]; linarith
  let As := min 0 (u₀ - 1)
  let Bs := max 0 (u₀ + 1)
  have hG_swap : ContinuousOn (uncurry fun y s ↦ G s y)
      (Icc As Bs ×ˢ Icc (s₀ - δs) (s₀ + δs)) :=
    hG.comp continuous_swap.continuousOn fun q hq ↦ by
      have hs_ub : q.2 ≤ s₀ + δs := hq.2.2
      have hsum : s₀ + δs < T := by dsimp only [δs]; linarith
      exact ⟨hs_ub.trans_lt hsum, mem_univ _⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hK : IsCompact (Icc As Bs ×ˢ Icc (s₀ - δs) (s₀ + δs)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG_swap
  let M' := max M 0 + 1
  have hM' : 0 < M' := by positivity
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG_swap) (ε / (2 * (|u₀| + 1))) (by positivity)
  let r := min (min δs 1) (min η (ε / (2 * M')))
  refine ⟨r, lt_min (lt_min hδs zero_lt_one) (lt_min hη (by positivity)), ?_⟩
  rintro ⟨s, u⟩ hsu
  have hds : |s - s₀| < r := (le_max_left _ _).trans_lt (by rwa [Prod.dist_eq] at hsu)
  have hdu : |u - u₀| < r := (le_max_right _ _).trans_lt (by rwa [Prod.dist_eq] at hsu)
  have hrs : r ≤ δs := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrη : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hrM : r ≤ ε / (2 * M') := (min_le_right _ _).trans (min_le_right _ _)
  have hs_mem : s ∈ Icc (s₀ - δs) (s₀ + δs) :=
    ⟨by linarith [(abs_lt.mp (hds.trans_le hrs)).1],
      by linarith [(abs_lt.mp (hds.trans_le hrs)).2]⟩
  have hs₀_mem : s₀ ∈ Icc (s₀ - δs) (s₀ + δs) := ⟨by linarith, by linarith⟩
  have hs_lt : s < T := by
    have hs2 := hs_mem.2; dsimp only [δs] at hs2; linarith
  have h0_AB : (0 : ℝ) ∈ Icc As Bs := ⟨min_le_left _ _, le_max_left _ _⟩
  have hu₀_AB : u₀ ∈ Icc As Bs :=
    ⟨(min_le_right _ _).trans (by linarith), (by linarith : u₀ ≤ u₀ + 1).trans (le_max_right _ _)⟩
  have hu_AB : u ∈ Icc As Bs :=
    ⟨(min_le_right _ _).trans (by linarith [(abs_lt.mp (hdu.trans_le hr1)).1]),
      (by linarith [(abs_lt.mp (hdu.trans_le hr1)).2] : u ≤ u₀ + 1).trans (le_max_right _ _)⟩
  have hsplit_P :
      P s u - P s₀ u₀ = (∫ y in (0 : ℝ)..u₀, (G s y - G s₀ y)) + ∫ y in u₀..u, G s y := by
    dsimp only [P]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hGs_cont s hs_lt).intervalIntegrable 0 u₀)
      ((hGs_cont s hs_lt).intervalIntegrable u₀ u)
    have h2 := intervalIntegral.integral_sub (μ := volume)
      ((hGs_cont s hs_lt).intervalIntegrable 0 u₀)
      ((hGs_cont s₀ hs₀).intervalIntegrable 0 u₀)
    rw [← h1, h2]
    abel
  rw [dist_eq_norm, uncurry_apply_pair, uncurry_apply_pair, hsplit_P]
  have hb₁ : ‖∫ y in (0 : ℝ)..u₀, (G s y - G s₀ y)‖ < ε / 2 := by
    have hle := norm_integral_le_of_norm_le_const (C := ε / (2 * (|u₀| + 1))) fun y hy ↦ by
      have hy_AB : y ∈ Icc As Bs :=
        (convex_Icc As Bs).ordConnected.uIcc_subset h0_AB hu₀_AB (uIoc_subset_uIcc hy)
      have hd : dist (y, s) (y, s₀) < η := by
        simpa [Prod.dist_eq, Real.dist_eq] using hds.trans_le hrη
      exact (dist_eq_norm (G s y) (G s₀ y) ▸
        (hunif (y, s) ⟨hy_AB, hs_mem⟩ (y, s₀) ⟨hy_AB, hs₀_mem⟩ hd).le)
    have hstrict : ε / (2 * (|u₀| + 1)) * |u₀ - 0| < ε / 2 := by
      rw [sub_zero, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg u₀]
    exact hle.trans_lt hstrict
  have hb₂ : ‖∫ y in u₀..u, G s y‖ < ε / 2 := by
    have hle := norm_integral_le_of_norm_le_const (C := M') fun y hy ↦ by
      have hy_AB : y ∈ Icc As Bs :=
        (convex_Icc As Bs).ordConnected.uIcc_subset hu₀_AB hu_AB (uIoc_subset_uIcc hy)
      exact (hM (y, s) ⟨hy_AB, hs_mem⟩).trans ((le_max_left M 0).trans (by dsimp [M']; linarith))
    have hstrict : M' * |u - u₀| < ε / 2 := by
      calc M' * |u - u₀| < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left (hdu.trans_le hrM) hM'
        _ = ε / 2 := by field_simp [hM'.ne']
    exact hle.trans_lt hstrict
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Temporal clamping `clampTime F s y := F (max s 0) y` preserving `[0, T) × ℝ` continuity. -/
private def clampTime {α : Type*} (F : ℝ → ℝ → α) (s y : ℝ) : α := F (max s 0) y

private lemma continuousOn_clampTime {α : Type*} [TopologicalSpace α] {T : ℝ} (hT : 0 < T)
    {F : ℝ → ℝ → α} (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (clampTime F)) (Iio T ×ˢ univ) :=
  hF.comp ((continuous_fst.max continuous_const).prodMk continuous_snd).continuousOn
    fun _ hp ↦ ⟨⟨le_max_right _ _, max_lt hp.1 hT⟩, mem_univ _⟩

private lemma waveDuhamel1D_clampTime (F : ℝ → ℝ → E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    waveDuhamel1D (clampTime F) t x = waveDuhamel1D F t x :=
  waveDuhamel1D_congr fun s hs _ _ ↦ by
    rw [uIcc_of_le ht] at hs
    simp [clampTime, max_eq_left hs.1]

/-- Two-sided temporal and spatial derivatives of `waveDuhamel1D G` on the open half-plane
`Iio T ×ˢ univ` (`0 < T`). -/
private lemma hasDerivAt_waveDuhamel1D_of_isOpen [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {G : ℝ → ℝ → E} (hG : ContinuousOn (uncurry G) (Iio T ×ˢ univ)) {t : ℝ} (ht : t < T)
    (x : ℝ) :
    HasDerivAt (fun r ↦ waveDuhamel1D G r x)
        ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (G s (x + t - s) + G s (x - t + s))) t ∧
      HasDerivAt (waveDuhamel1D G t)
        ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (G s (x + t - s) - G s (x - t + s))) x := by
  let P : ℝ → ℝ → E := fun s u ↦ ∫ y in (0 : ℝ)..u, G s y
  have hGs_cont : ∀ s < T, Continuous (G s) := fun s hs ↦
    continuous_iff_continuousAt.mpr fun y ↦
      (hG.continuousAt ((isOpen_Iio.prod isOpen_univ).mem_nhds
        (show (s, y) ∈ Iio T ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ y⟩))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hP_deriv : ∀ s < T, ∀ u : ℝ, HasDerivAt (P s) (G s u) u := fun s hs u ↦
    integral_hasDerivAt_right ((hGs_cont s hs).intervalIntegrable 0 u)
      ((hGs_cont s hs).stronglyMeasurableAtFilter volume (𝓝 u)) (hGs_cont s hs).continuousAt
  have hP_diff : ∀ s < T, ∀ r z : ℝ,
      (∫ y in (z - (r - s))..(z + (r - s)), G s y) = P s (z + r - s) - P s (z - r + s) := by
    intro s hs r z
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hGs_cont s hs).intervalIntegrable (z - (r - s)) 0)
      ((hGs_cont s hs).intervalIntegrable 0 (z + (r - s)))
    have h2 := intervalIntegral.integral_symm (μ := volume) (f := G s) (0 : ℝ) (z - (r - s))
    dsimp only [P]
    rw [← h1, h2]
    have ha : z + (r - s) = z + r - s := by ring
    have hb : z - (r - s) = z - r + s := by ring
    rw [ha, hb]; abel
  have hP_cont : ContinuousOn (uncurry P) (Iio T ×ˢ univ) := continuousOn_spatialPrimitive hG
  let δ := (T - t) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let t₁ := min 0 (t - δ)
  let t₂ := max 0 (t + δ)
  have ht₂_lt : t₂ < T := max_lt hT (by dsimp [δ]; linarith)
  have ht_Ioo : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have h0_Icc : (0 : ℝ) ∈ Icc t₁ t₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_Icc : t ∈ Icc t₁ t₂ :=
    ⟨(min_le_right _ _).trans ht_Ioo.1.le, ht_Ioo.2.le.trans (le_max_right _ _)⟩
  constructor
  · have hcP_r₁ : ContinuousOn (fun q : ℝ × ℝ ↦ P q.1 (x + q.2 - q.1))
        (Icc t₁ t₂ ×ˢ Icc (t - δ) (t + δ)) :=
      hP_cont.comp (continuous_fst.prodMk
        ((continuous_const.add continuous_snd).sub continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hcP_r₂ : ContinuousOn (fun q : ℝ × ℝ ↦ P q.1 (x - q.2 + q.1))
        (Icc t₁ t₂ ×ˢ Icc (t - δ) (t + δ)) :=
      hP_cont.comp (continuous_fst.prodMk
        ((continuous_const.sub continuous_snd).add continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hcG_r₁ : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 (x + q.2 - q.1))
        (Icc t₁ t₂ ×ˢ Icc (t - δ) (t + δ)) :=
      hG.comp (continuous_fst.prodMk
        ((continuous_const.add continuous_snd).sub continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hcG_r₂ : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 (x - q.2 + q.1))
        (Icc t₁ t₂ ×ˢ Icc (t - δ) (t + δ)) :=
      hG.comp (continuous_fst.prodMk
        ((continuous_const.sub continuous_snd).add continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hderiv_inner : ∀ s ∈ Icc t₁ t₂, ∀ r ∈ Icc (t - δ) (t + δ),
        HasDerivAt (fun τ ↦ P s (x + τ - s) - P s (x - τ + s))
          (G s (x + r - s) + G s (x - r + s)) r := by
      intro s hs r _
      have hs_lt : s < T := hs.2.trans_lt ht₂_lt
      have hd1 := (hP_deriv s hs_lt (x + r - s)).scomp r
        (((hasDerivAt_const r x).add (hasDerivAt_id r)).sub (hasDerivAt_const r s))
      have hd2 := (hP_deriv s hs_lt (x - r + s)).scomp r
        (((hasDerivAt_const r x).sub (hasDerivAt_id r)).add (hasDerivAt_const r s))
      exact (hd1.sub hd2).congr_deriv (by simp [sub_eq_add_neg])
    have hleib := intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn
      (F := fun s r ↦ P s (x + r - s) - P s (x - r + s))
      (Ft := fun s r ↦ G s (x + r - s) + G s (x - r + s))
      hδ (hcP_r₁.sub hcP_r₂) (hcG_r₁.add hcG_r₂) hderiv_inner h0_Icc
      (by filter_upwards [Icc_mem_nhds ht_Ioo.1 ht_Ioo.2] with r hr
          exact ⟨(min_le_right _ _).trans hr.1, hr.2.trans (le_max_right _ _)⟩)
      (hasDerivAt_id t)
    have hev : (fun r ↦ waveDuhamel1D G r x) =ᶠ[𝓝 t]
        fun r ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..r, (P s (x + r - s) - P s (x - r + s)) := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with r hr
      rw [waveDuhamel1D_def]
      congr 1
      refine integral_congr fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc t₁ t₂ := (convex_Icc t₁ t₂).ordConnected.uIcc_subset h0_Icc
        ⟨(min_le_right _ _).trans hr.1.le, hr.2.le.trans (le_max_right _ _)⟩ hs
      exact hP_diff s (hs_Icc.2.trans_lt ht₂_lt) r x
    refine ((hleib.const_smul (2 : ℝ)⁻¹).congr_of_eventuallyEq hev).congr_deriv ?_
    have hdiag : P t (x + t - t) - P t (x - t + t) = 0 := by
      have h1 : x + t - t = x := by ring
      have h2 : x - t + t = x := by ring
      rw [h1, h2, sub_self]
    simp only [id_eq]
    rw [hdiag, one_smul, zero_add]
  · have hcP_z₁ : ContinuousOn (fun q : ℝ × ℝ ↦ P q.1 (q.2 + t - q.1))
        (Icc t₁ t₂ ×ˢ Icc (x - 1) (x + 1)) :=
      hP_cont.comp (continuous_fst.prodMk
        ((continuous_snd.add continuous_const).sub continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hcP_z₂ : ContinuousOn (fun q : ℝ × ℝ ↦ P q.1 (q.2 - t + q.1))
        (Icc t₁ t₂ ×ˢ Icc (x - 1) (x + 1)) :=
      hP_cont.comp (continuous_fst.prodMk
        ((continuous_snd.sub continuous_const).add continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hcG_z₁ : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 (q.2 + t - q.1))
        (Icc t₁ t₂ ×ˢ Icc (x - 1) (x + 1)) :=
      hG.comp (continuous_fst.prodMk
        ((continuous_snd.add continuous_const).sub continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hcG_z₂ : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 (q.2 - t + q.1))
        (Icc t₁ t₂ ×ˢ Icc (x - 1) (x + 1)) :=
      hG.comp (continuous_fst.prodMk
        ((continuous_snd.sub continuous_const).add continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩
    have hderiv_inner : ∀ s ∈ Icc t₁ t₂, ∀ z ∈ Icc (x - 1) (x + 1),
        HasDerivAt (fun τ ↦ P s (τ + t - s) - P s (τ - t + s))
          (G s (z + t - s) - G s (z - t + s)) z := by
      intro s hs z _
      have hs_lt : s < T := hs.2.trans_lt ht₂_lt
      have hd1 := (hP_deriv s hs_lt (z + t - s)).scomp z
        (((hasDerivAt_id z).add (hasDerivAt_const z t)).sub (hasDerivAt_const z s))
      have hd2 := (hP_deriv s hs_lt (z - t + s)).scomp z
        (((hasDerivAt_id z).sub (hasDerivAt_const z t)).add (hasDerivAt_const z s))
      exact (hd1.sub hd2).congr_deriv (by simp)
    have hleib := intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn
      (F := fun s z ↦ P s (z + t - s) - P s (z - t + s))
      (Ft := fun s z ↦ G s (z + t - s) - G s (z - t + s))
      zero_lt_one (hcP_z₁.sub hcP_z₂) (hcG_z₁.sub hcG_z₂) hderiv_inner h0_Icc
      (Eventually.of_forall fun _ ↦ ht_Icc) (hasDerivAt_const x t)
    have hfun_eq : waveDuhamel1D G t =
        fun z ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (P s (z + t - s) - P s (z - t + s)) := by
      ext z; rw [waveDuhamel1D_def]; congr 1
      refine integral_congr fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc t₁ t₂ :=
        (convex_Icc t₁ t₂).ordConnected.uIcc_subset h0_Icc ht_Icc hs
      exact hP_diff s (hs_Icc.2.trans_lt ht₂_lt) t z
    rw [hfun_eq]
    exact (hleib.const_smul (2 : ℝ)⁻¹).congr_deriv (by simp)

/-- `ContDiffOn ℝ 1` of `waveDuhamel1D G` on the open half-plane `Iio T ×ˢ univ` (`0 < T`). -/
private lemma contDiffOn_one_waveDuhamel1D_of_isOpen [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {G : ℝ → ℝ → E} (hG : ContinuousOn (uncurry G) (Iio T ×ˢ univ)) :
    ContDiffOn ℝ 1 (uncurry (waveDuhamel1D G)) (Iio T ×ˢ univ) := by
  let Wt : ℝ × ℝ → E := fun p ↦
    (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..p.1, (G s (p.2 + p.1 - s) + G s (p.2 - p.1 + s))
  let Wx : ℝ × ℝ → E := fun p ↦
    (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..p.1, (G s (p.2 + p.1 - s) - G s (p.2 - p.1 + s))
  have hc_plus : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.1 (q.2.2 + q.2.1 - q.1))
      (Iio T ×ˢ univ) :=
    hG.comp (continuous_fst.prodMk
      (((continuous_snd.comp continuous_snd).add (continuous_fst.comp continuous_snd)).sub
        continuous_fst)).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hc_minus : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.1 (q.2.2 - q.2.1 + q.1))
      (Iio T ×ˢ univ) :=
    hG.comp (continuous_fst.prodMk
      (((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)).add
        continuous_fst)).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hWt : ContinuousOn Wt (Iio T ×ˢ univ) :=
    continuousOn_const.smul (continuousOn_integral_zero_fst
      (H := fun s t x ↦ G s (x + t - s) + G s (x - t + s)) hT (hc_plus.add hc_minus))
  have hWx : ContinuousOn Wx (Iio T ×ˢ univ) :=
    continuousOn_const.smul (continuousOn_integral_zero_fst
      (H := fun s t x ↦ G s (x + t - s) - G s (x - t + s)) hT (hc_plus.sub hc_minus))
  simpa using contDiffOn_succ_of_partials_isOpen (isOpen_Iio.prod isOpen_univ) (n := 0)
    (fun p hp ↦ (hasDerivAt_waveDuhamel1D_of_isOpen hT hG hp.1 p.2).1)
    (fun p hp ↦ (hasDerivAt_waveDuhamel1D_of_isOpen hT hG hp.1 p.2).2)
    (contDiffOn_zero.mpr hWt) (contDiffOn_zero.mpr hWx)

variable [CompleteSpace E]

/-- Temporal derivative of `waveDuhamel1D F` within `[0, T)` (`0 < T`) for continuous `F`. -/
theorem hasDerivWithinAt_waveDuhamel1D_time {T : ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ waveDuhamel1D F s x)
      ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (F s (x + t - s) + F s (x - t + s))) (Ico 0 T) t := by
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have hd :=
    (hasDerivAt_waveDuhamel1D_of_isOpen hT (continuousOn_clampTime hT hF) ht.2 x).1.hasDerivWithinAt
      (s := Ico 0 T)
  have hder_eq : ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t,
        (clampTime F s (x + t - s) + clampTime F s (x - t + s))) =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (F s (x + t - s) + F s (x - t + s)) := by
    congr 1; refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [clampTime, max_eq_left hs.1]
  rw [← hder_eq]
  exact hd.congr (fun r hr ↦ (waveDuhamel1D_clampTime F hr.1 x).symm)
    (waveDuhamel1D_clampTime F ht.1 x).symm

/-- Explicit formula for `derivWithin (fun s ↦ waveDuhamel1D F s x) (Ico 0 T) t`. -/
theorem derivWithin_waveDuhamel1D_time {T : ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    derivWithin (fun s ↦ waveDuhamel1D F s x) (Ico 0 T) t =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (F s (x + t - s) + F s (x - t + s)) :=
  (hasDerivWithinAt_waveDuhamel1D_time hF ht x).derivWithin (uniqueDiffOn_Ico 0 T t ht)

/-- At initial time `t = 0`, the temporal derivative of `waveDuhamel1D F` within `[0, T)` (`0 < T`)
vanishes whenever `F` is continuous on `[0, T) × ℝ`. -/
@[simp]
theorem derivWithin_waveDuhamel1D_zero {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) (x : ℝ) :
    derivWithin (fun s ↦ waveDuhamel1D F s x) (Ico 0 T) 0 = 0 := by
  rw [derivWithin_waveDuhamel1D_time hF ⟨le_rfl, hT⟩ x]
  simp

/-- Spatial derivative of `waveDuhamel1D F t` for `t ∈ [0, T)` and continuous `F`. -/
theorem hasDerivAt_waveDuhamel1D_space {T : ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivAt (waveDuhamel1D F t)
      ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (F s (x + t - s) - F s (x - t + s))) x := by
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have hd := (hasDerivAt_waveDuhamel1D_of_isOpen hT (continuousOn_clampTime hT hF) ht.2 x).2
  have hfun : waveDuhamel1D F t = waveDuhamel1D (clampTime F) t := by
    ext z; exact (waveDuhamel1D_clampTime F ht.1 z).symm
  have hder_eq : ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t,
        (clampTime F s (x + t - s) - clampTime F s (x - t + s))) =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (F s (x + t - s) - F s (x - t + s)) := by
    congr 1; refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [clampTime, max_eq_left hs.1]
  rw [hfun]
  exact hd.congr_deriv hder_eq

/-- Explicit formula for `deriv (waveDuhamel1D F t) x` (`t ∈ [0, T)`). -/
theorem deriv_waveDuhamel1D_space {T : ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    deriv (waveDuhamel1D F t) x =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (F s (x + t - s) - F s (x - t + s)) :=
  (hasDerivAt_waveDuhamel1D_space hF ht x).deriv

/-- **Joint `C¹` regularity on `[0, T) × ℝ`**: if `0 < T` and `F` is jointly continuous on
`[0, T) × ℝ`, then `uncurry (waveDuhamel1D F)` is `C¹` on `[0, T) × ℝ`. -/
theorem contDiffOn_one_waveDuhamel1D {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ 1 (uncurry (waveDuhamel1D F)) (Ico 0 T ×ˢ univ) := by
  have hsub : (Ico 0 T ×ˢ (univ : Set ℝ)) ⊆ Iio T ×ˢ univ := fun p hp ↦ ⟨hp.1.2, hp.2⟩
  exact ((contDiffOn_one_waveDuhamel1D_of_isOpen hT (continuousOn_clampTime hT hF)).mono
    hsub).congr fun p hp ↦ (waveDuhamel1D_clampTime F hp.1.1 p.2).symm

/-- Global two-sided temporal derivative of `waveDuhamel1D F` when `F` is jointly continuous on
`ℝ × ℝ`. -/
theorem hasDerivAt_waveDuhamel1D_time {F : ℝ → ℝ → E} (hF : Continuous (uncurry F))
    (t x : ℝ) :
    HasDerivAt (fun s ↦ waveDuhamel1D F s x)
      ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (F s (x + t - s) + F s (x - t + s))) t := by
  have hT : 0 < |t| + 1 := by positivity
  have ht : t < |t| + 1 := (le_abs_self t).trans_lt (lt_add_one _)
  exact (hasDerivAt_waveDuhamel1D_of_isOpen hT hF.continuousOn ht x).1

/-- **Global `C¹` regularity on `ℝ × ℝ`**: if `F` is jointly continuous on `ℝ × ℝ`, then
`uncurry (waveDuhamel1D F)` belongs to `C¹(ℝ × ℝ; E)`. -/
theorem contDiff_one_waveDuhamel1D {F : ℝ → ℝ → E} (hF : Continuous (uncurry F)) :
    ContDiff ℝ 1 (uncurry (waveDuhamel1D F)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, x⟩
  have hT : 0 < |t| + 1 := by positivity
  have ht : (t, x) ∈ Iio (|t| + 1) ×ˢ (univ : Set ℝ) :=
    ⟨(le_abs_self t).trans_lt (lt_add_one _), mem_univ x⟩
  exact (contDiffOn_one_waveDuhamel1D_of_isOpen hT hF.continuousOn).contDiffAt
    ((isOpen_Iio.prod isOpen_univ).mem_nhds ht)

/-- For the continuous characteristic kink forcing `F₀ t x = |x - t|`, `waveDuhamel1D F₀` belongs to
`C¹(ℝ × ℝ; ℝ)`. -/
theorem contDiff_one_waveDuhamel1D_abs_sub :
    ContDiff ℝ 1 (uncurry (waveDuhamel1D fun t x : ℝ ↦ |x - t|)) :=
  contDiff_one_waveDuhamel1D (continuous_snd.sub continuous_fst).abs

/-- **Sharpness of `C¹` regularity for continuous forcing**: for the continuous characteristic kink
`F₀ t x = |x - t|`, `uncurry (waveDuhamel1D F₀)` is **not** `C²` at `(1, 1)`. -/
theorem not_contDiffAt_two_waveDuhamel1D_abs_sub :
    ¬ ContDiffAt ℝ 2 (uncurry (waveDuhamel1D fun t x : ℝ ↦ |x - t|)) (1, 1) := by
  let F₀ : ℝ → ℝ → ℝ := fun t x ↦ |x - t|
  let W : ℝ × ℝ → ℝ := uncurry (waveDuhamel1D F₀)
  have hF₀ : Continuous (uncurry F₀) := (continuous_snd.sub continuous_fst).abs
  have hW_c1 : ContDiff ℝ 1 W := contDiff_one_waveDuhamel1D hF₀
  have hdir : ∀ x : ℝ, fderiv ℝ W (1, x) (1, -1) = |x - 1| := by
    intro x
    have hdiff : DifferentiableAt ℝ W (1, x) := (hW_c1.differentiable one_ne_zero) (1, x)
    have hsplit : ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) := by ext <;> norm_num
    rw [hsplit, map_sub]
    have hdt_eq : fderiv ℝ W (1, x) (1, 0) =
        (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..1, (F₀ s (x + 1 - s) + F₀ s (x - 1 + s)) :=
      (TauCeti.hasDerivAt_slice_left hdiff).unique (hasDerivAt_waveDuhamel1D_time hF₀ 1 x)
    have hdx_eq : fderiv ℝ W (1, x) (0, 1) =
        (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..1, (F₀ s (x + 1 - s) - F₀ s (x - 1 + s)) :=
      (TauCeti.hasDerivAt_slice_right hdiff).unique
        (hasDerivAt_waveDuhamel1D_of_isOpen (T := 2) (by positivity) hF₀.continuousOn
          (by norm_num : (1 : ℝ) < 2) x).2
    rw [hdt_eq, hdx_eq, smul_eq_mul, smul_eq_mul, ← mul_sub]
    have hint₁ : IntervalIntegrable (fun s ↦ F₀ s (x + 1 - s) + F₀ s (x - 1 + s)) volume 0 1 :=
      (by dsimp only [F₀]; fun_prop : Continuous _).intervalIntegrable 0 1
    have hint₂ : IntervalIntegrable (fun s ↦ F₀ s (x + 1 - s) - F₀ s (x - 1 + s)) volume 0 1 :=
      (by dsimp only [F₀]; fun_prop : Continuous _).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint₁ hint₂]
    have hcongr : (∫ s in (0 : ℝ)..1,
        ((F₀ s (x + 1 - s) + F₀ s (x - 1 + s)) - (F₀ s (x + 1 - s) - F₀ s (x - 1 + s)))) =
        ∫ _ in (0 : ℝ)..1, (2 * |x - 1|) := by
      refine integral_congr fun s _ ↦ ?_
      dsimp only [F₀]
      have hxs : x - 1 + s - s = x - 1 := by ring
      rw [hxs]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  intro hW2
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ W) (1, 1) :=
    (hW2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hslice_diff : DifferentiableAt ℝ (fun x : ℝ ↦ fderiv ℝ W (1, x) (1, -1)) 1 :=
    (hfderiv_diff.comp 1 ((differentiableAt_const 1).prodMk differentiableAt_id)).clm_apply
      (differentiableAt_const (1, -1))
  simp_rw [hdir] at hslice_diff
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hslice0 : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1|) ((0 : ℝ) + 1) := by
      simpa using hslice_diff
    have hcomp := hslice0.comp (0 : ℝ) (differentiableAt_id.add_const (1 : ℝ))
    simpa [Function.comp_def] using hcomp
  exact not_differentiableAt_abs_zero habs_diff

end OpenHalfPlaneDuhamel

/-! ### Section 4: `C²` regularity, inhomogeneous wave PDE, and semilinear bootstrap -/

section ClassicalC2AndBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma second_partials_of_isOpen {T : ℝ} (hT : 0 < T) {G : ℝ → ℝ → E}
    (hG : ContinuousOn (uncurry G) (Iio T ×ˢ univ))
    (hGd : ∀ s < T, Differentiable ℝ (G s))
    (hGx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (G p.1) p.2) (Iio T ×ˢ univ))
    {t : ℝ} (ht : t < T) (x : ℝ) :
    let Gx : ℝ → ℝ → E := fun s y ↦ deriv (G s) y
    HasDerivAt (fun r ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..r, (G s (x + r - s) + G s (x - r + s)))
        (G t x + (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (Gx s (x + t - s) - Gx s (x - t + s))) t ∧
      HasDerivAt (fun z ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (G s (z + t - s) + G s (z - t + s)))
        ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (Gx s (x + t - s) + Gx s (x - t + s))) x ∧
      HasDerivAt (fun r ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..r, (G s (x + r - s) - G s (x - r + s)))
        ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (Gx s (x + t - s) + Gx s (x - t + s))) t ∧
      HasDerivAt (fun z ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (G s (z + t - s) - G s (z - t + s)))
        ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (Gx s (x + t - s) - Gx s (x - t + s))) x := by
  intro Gx
  let δ := (T - t) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let t₁ := min 0 (t - δ)
  let t₂ := max 0 (t + δ)
  have ht₂_lt : t₂ < T := max_lt hT (by dsimp [δ]; linarith)
  have ht_Ioo : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have h0_Icc : (0 : ℝ) ∈ Icc t₁ t₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_Icc : t ∈ Icc t₁ t₂ :=
    ⟨(min_le_right _ _).trans ht_Ioo.1.le, ht_Ioo.2.le.trans (le_max_right _ _)⟩
  have hcomp_r : ∀ (H : ℝ → ℝ → E), ContinuousOn (uncurry H) (Iio T ×ˢ univ) →
      ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 (x + q.2 - q.1))
          (Icc t₁ t₂ ×ˢ Icc (t - δ) (t + δ)) ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 (x - q.2 + q.1))
          (Icc t₁ t₂ ×ˢ Icc (t - δ) (t + δ)) := fun H hH ↦
    ⟨hH.comp (continuous_fst.prodMk
        ((continuous_const.add continuous_snd).sub continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩,
      hH.comp (continuous_fst.prodMk
        ((continuous_const.sub continuous_snd).add continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩⟩
  have hcomp_z : ∀ (H : ℝ → ℝ → E), ContinuousOn (uncurry H) (Iio T ×ˢ univ) →
      ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 (q.2 + t - q.1))
          (Icc t₁ t₂ ×ˢ Icc (x - 1) (x + 1)) ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 (q.2 - t + q.1))
          (Icc t₁ t₂ ×ˢ Icc (x - 1) (x + 1)) := fun H hH ↦
    ⟨hH.comp (continuous_fst.prodMk
        ((continuous_snd.add continuous_const).sub continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩,
      hH.comp (continuous_fst.prodMk
        ((continuous_snd.sub continuous_const).add continuous_fst)).continuousOn
        fun q hq ↦ ⟨hq.1.2.trans_lt ht₂_lt, mem_univ _⟩⟩
  obtain ⟨hcG_r₁, hcG_r₂⟩ := hcomp_r G hG
  obtain ⟨hcGx_r₁, hcGx_r₂⟩ := hcomp_r Gx hGx
  obtain ⟨hcG_z₁, hcG_z₂⟩ := hcomp_z G hG
  obtain ⟨hcGx_z₁, hcGx_z₂⟩ := hcomp_z Gx hGx
  have hderiv_r_plus : ∀ s ∈ Icc t₁ t₂, ∀ r ∈ Icc (t - δ) (t + δ),
      HasDerivAt (fun τ ↦ G s (x + τ - s) + G s (x - τ + s))
        (Gx s (x + r - s) - Gx s (x - r + s)) r := fun s hs r _ ↦ by
    have hs_lt := hs.2.trans_lt ht₂_lt
    have hd1 := ((hGd s hs_lt (x + r - s)).hasDerivAt).scomp r
      (((hasDerivAt_const r x).add (hasDerivAt_id r)).sub (hasDerivAt_const r s))
    have hd2 := ((hGd s hs_lt (x - r + s)).hasDerivAt).scomp r
      (((hasDerivAt_const r x).sub (hasDerivAt_id r)).add (hasDerivAt_const r s))
    exact (hd1.add hd2).congr_deriv (by dsimp only [Gx]; simp [sub_eq_add_neg])
  have hderiv_r_minus : ∀ s ∈ Icc t₁ t₂, ∀ r ∈ Icc (t - δ) (t + δ),
      HasDerivAt (fun τ ↦ G s (x + τ - s) - G s (x - τ + s))
        (Gx s (x + r - s) + Gx s (x - r + s)) r := fun s hs r _ ↦ by
    have hs_lt := hs.2.trans_lt ht₂_lt
    have hd1 := ((hGd s hs_lt (x + r - s)).hasDerivAt).scomp r
      (((hasDerivAt_const r x).add (hasDerivAt_id r)).sub (hasDerivAt_const r s))
    have hd2 := ((hGd s hs_lt (x - r + s)).hasDerivAt).scomp r
      (((hasDerivAt_const r x).sub (hasDerivAt_id r)).add (hasDerivAt_const r s))
    exact (hd1.sub hd2).congr_deriv (by dsimp only [Gx]; simp [sub_eq_add_neg])
  have hderiv_z_plus : ∀ s ∈ Icc t₁ t₂, ∀ z ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun τ ↦ G s (τ + t - s) + G s (τ - t + s))
        (Gx s (z + t - s) + Gx s (z - t + s)) z := fun s hs z _ ↦ by
    have hs_lt := hs.2.trans_lt ht₂_lt
    have hd1 := ((hGd s hs_lt (z + t - s)).hasDerivAt).scomp z
      (((hasDerivAt_id z).add (hasDerivAt_const z t)).sub (hasDerivAt_const z s))
    have hd2 := ((hGd s hs_lt (z - t + s)).hasDerivAt).scomp z
      (((hasDerivAt_id z).sub (hasDerivAt_const z t)).add (hasDerivAt_const z s))
    exact (hd1.add hd2).congr_deriv (by dsimp only [Gx]; simp)
  have hderiv_z_minus : ∀ s ∈ Icc t₁ t₂, ∀ z ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun τ ↦ G s (τ + t - s) - G s (τ - t + s))
        (Gx s (z + t - s) - Gx s (z - t + s)) z := fun s hs z _ ↦ by
    have hs_lt := hs.2.trans_lt ht₂_lt
    have hd1 := ((hGd s hs_lt (z + t - s)).hasDerivAt).scomp z
      (((hasDerivAt_id z).add (hasDerivAt_const z t)).sub (hasDerivAt_const z s))
    have hd2 := ((hGd s hs_lt (z - t + s)).hasDerivAt).scomp z
      (((hasDerivAt_id z).sub (hasDerivAt_const z t)).add (hasDerivAt_const z s))
    exact (hd1.sub hd2).congr_deriv (by dsimp only [Gx]; simp)
  have h_ev_t : ∀ᶠ r in 𝓝 t, r ∈ Icc t₁ t₂ := by
    filter_upwards [Icc_mem_nhds ht_Ioo.1 ht_Ioo.2] with r hr
    exact ⟨(min_le_right _ _).trans hr.1, hr.2.trans (le_max_right _ _)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hleib := intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn
      (F := fun s r ↦ G s (x + r - s) + G s (x - r + s))
      (Ft := fun s r ↦ Gx s (x + r - s) - Gx s (x - r + s))
      hδ (hcG_r₁.add hcG_r₂) (hcGx_r₁.sub hcGx_r₂) hderiv_r_plus h0_Icc h_ev_t (hasDerivAt_id t)
    refine (hleib.const_smul (2 : ℝ)⁻¹).congr_deriv ?_
    rw [one_smul, show x + t - t = x by ring, show x - t + t = x by ring, smul_add,
      ← two_smul ℝ (G t x), smul_smul]; norm_num
  · exact ((intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn
      (F := fun s z ↦ G s (z + t - s) + G s (z - t + s))
      (Ft := fun s z ↦ Gx s (z + t - s) + Gx s (z - t + s))
      zero_lt_one (hcG_z₁.add hcG_z₂) (hcGx_z₁.add hcGx_z₂) hderiv_z_plus h0_Icc
      (Eventually.of_forall fun _ ↦ ht_Icc) (hasDerivAt_const x t)).const_smul
      (2 : ℝ)⁻¹).congr_deriv (by simp)
  · have hleib := intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn
      (F := fun s r ↦ G s (x + r - s) - G s (x - r + s))
      (Ft := fun s r ↦ Gx s (x + r - s) + Gx s (x - r + s))
      hδ (hcG_r₁.sub hcG_r₂) (hcGx_r₁.add hcGx_r₂) hderiv_r_minus h0_Icc h_ev_t (hasDerivAt_id t)
    refine (hleib.const_smul (2 : ℝ)⁻¹).congr_deriv ?_
    rw [one_smul, show x + t - t = x by ring, show x - t + t = x by ring, sub_self, zero_add]
  · exact ((intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn
      (F := fun s z ↦ G s (z + t - s) - G s (z - t + s))
      (Ft := fun s z ↦ Gx s (z + t - s) - Gx s (z - t + s))
      zero_lt_one (hcG_z₁.sub hcG_z₂) (hcGx_z₁.sub hcGx_z₂) hderiv_z_minus h0_Icc
      (Eventually.of_forall fun _ ↦ ht_Icc) (hasDerivAt_const x t)).const_smul
      (2 : ℝ)⁻¹).congr_deriv (by simp)

/-- Second partial derivatives and `C²` regularity of `waveDuhamel1D G` on `Iio T ×ˢ univ`. -/
private lemma contDiffOn_two_and_partials_of_isOpen {T : ℝ} (hT : 0 < T) {G : ℝ → ℝ → E}
    (hG : ContinuousOn (uncurry G) (Iio T ×ˢ univ))
    (hGd : ∀ s < T, Differentiable ℝ (G s))
    (hGx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (G p.1) p.2) (Iio T ×ˢ univ)) :
    ContDiffOn ℝ 2 (uncurry (waveDuhamel1D G)) (Iio T ×ˢ univ) ∧
      ∀ t < T, ∀ x : ℝ,
        HasDerivAt (fun r ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..r, (G s (x + r - s) + G s (x - r + s)))
            (G t x + (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t,
              (deriv (G s) (x + t - s) - deriv (G s) (x - t + s))) t ∧
          HasDerivAt (fun z ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (G s (z + t - s) - G s (z - t + s)))
            ((2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t,
              (deriv (G s) (x + t - s) - deriv (G s) (x - t + s))) x := by
  let Gx : ℝ → ℝ → E := fun s y ↦ deriv (G s) y
  let Wt : ℝ × ℝ → E := fun p ↦
    (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..p.1, (G s (p.2 + p.1 - s) + G s (p.2 - p.1 + s))
  let Wx : ℝ × ℝ → E := fun p ↦
    (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..p.1, (G s (p.2 + p.1 - s) - G s (p.2 - p.1 + s))
  let Wtt : ℝ × ℝ → E := fun p ↦
    G p.1 p.2 + (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..p.1, (Gx s (p.2 + p.1 - s) - Gx s (p.2 - p.1 + s))
  let Wtx : ℝ × ℝ → E := fun p ↦
    (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..p.1, (Gx s (p.2 + p.1 - s) + Gx s (p.2 - p.1 + s))
  let Wxx : ℝ × ℝ → E := fun p ↦
    (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..p.1, (Gx s (p.2 + p.1 - s) - Gx s (p.2 - p.1 + s))
  have hpartials := fun t (ht : t < T) x ↦ second_partials_of_isOpen hT hG hGd hGx ht x
  have hcGx_plus : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Gx q.1 (q.2.2 + q.2.1 - q.1))
      (Iio T ×ˢ univ) :=
    hGx.comp (continuous_fst.prodMk
      (((continuous_snd.comp continuous_snd).add (continuous_fst.comp continuous_snd)).sub
        continuous_fst)).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hcGx_minus : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Gx q.1 (q.2.2 - q.2.1 + q.1))
      (Iio T ×ˢ univ) :=
    hGx.comp (continuous_fst.prodMk
      (((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)).add
        continuous_fst)).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hWxx_cont : ContinuousOn Wxx (Iio T ×ˢ univ) :=
    continuousOn_const.smul (continuousOn_integral_zero_fst
      (H := fun s t x ↦ Gx s (x + t - s) - Gx s (x - t + s)) hT (hcGx_plus.sub hcGx_minus))
  have hWtx_cont : ContinuousOn Wtx (Iio T ×ˢ univ) :=
    continuousOn_const.smul (continuousOn_integral_zero_fst
      (H := fun s t x ↦ Gx s (x + t - s) + Gx s (x - t + s)) hT (hcGx_plus.add hcGx_minus))
  have hWtt_cont : ContinuousOn Wtt (Iio T ×ˢ univ) := hG.add hWxx_cont
  have hΩ_open : IsOpen (Iio T ×ˢ (univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
  have hWt_c1 : ContDiffOn ℝ 1 Wt (Iio T ×ˢ univ) := by
    simpa using contDiffOn_succ_of_partials_isOpen hΩ_open (n := 0)
      (fun p hp ↦ (hpartials p.1 hp.1 p.2).1)
      (fun p hp ↦ (hpartials p.1 hp.1 p.2).2.1)
      (contDiffOn_zero.mpr hWtt_cont) (contDiffOn_zero.mpr hWtx_cont)
  have hWx_c1 : ContDiffOn ℝ 1 Wx (Iio T ×ˢ univ) := by
    simpa using contDiffOn_succ_of_partials_isOpen hΩ_open (n := 0)
      (fun p hp ↦ (hpartials p.1 hp.1 p.2).2.2.1)
      (fun p hp ↦ (hpartials p.1 hp.1 p.2).2.2.2)
      (contDiffOn_zero.mpr hWtx_cont) (contDiffOn_zero.mpr hWxx_cont)
  have hW_c2 : ContDiffOn ℝ 2 (uncurry (waveDuhamel1D G)) (Iio T ×ˢ univ) := by
    simpa using contDiffOn_succ_of_partials_isOpen hΩ_open (n := 1)
      (fun p hp ↦ (hasDerivAt_waveDuhamel1D_of_isOpen hT hG hp.1 p.2).1)
      (fun p hp ↦ (hasDerivAt_waveDuhamel1D_of_isOpen hT hG hp.1 p.2).2)
      hWt_c1 hWx_c1
  exact ⟨hW_c2, fun t ht x ↦ ⟨(hpartials t ht x).1, (hpartials t ht x).2.2.2⟩⟩

/-- **Joint `C²` regularity of `waveDuhamel1D F` on `[0, T) × ℝ` under spatial `C¹` regularity**:
if `0 < T`, `F` is jointly continuous on `[0, T) × ℝ`, each spatial slice `F t` (`t ∈ [0, T)`) is
differentiable on `ℝ`, and `(t, y) ↦ deriv (F t) y` is jointly continuous on `[0, T) × ℝ` (with
no temporal differentiability assumed on `F`), then `uncurry (waveDuhamel1D F)` is `C²` on
`[0, T) × ℝ`. -/
theorem contDiffOn_two_waveDuhamel1D {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ))
    (hFd : ∀ t ∈ Ico 0 T, Differentiable ℝ (F t))
    (hFx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ 2 (uncurry (waveDuhamel1D F)) (Ico 0 T ×ˢ univ) := by
  have hcl_d : ∀ s < T, Differentiable ℝ (clampTime F s) := fun s hs ↦
    hFd (max s 0) ⟨le_max_right _ _, max_lt hs hT⟩
  have hcl_x : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (clampTime F p.1) p.2) (Iio T ×ˢ univ) :=
    hFx.comp ((continuous_fst.max continuous_const).prodMk continuous_snd).continuousOn
      fun _ hp ↦ ⟨⟨le_max_right _ _, max_lt hp.1 hT⟩, mem_univ _⟩
  have hsub : (Ico 0 T ×ˢ (univ : Set ℝ)) ⊆ Iio T ×ˢ univ := fun p hp ↦ ⟨hp.1.2, hp.2⟩
  exact ((contDiffOn_two_and_partials_of_isOpen hT
      (continuousOn_clampTime hT hF) hcl_d hcl_x).1.mono hsub).congr
    fun p hp ↦ (waveDuhamel1D_clampTime F hp.1.1 p.2).symm

/-- **Classical inhomogeneous 1D wave PDE**: under the hypotheses of
`contDiffOn_two_waveDuhamel1D`, `waveDuhamel1D F` satisfies `(∂_t² - ∂_x²)(waveDuhamel1D F) = F`
everywhere on `[0, T) × ℝ`. -/
theorem derivWithin_derivWithin_waveDuhamel1D_sub_deriv_deriv {T : ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ))
    (hFd : ∀ t ∈ Ico 0 T, Differentiable ℝ (F t))
    (hFx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    derivWithin (fun s ↦ derivWithin (fun r ↦ waveDuhamel1D F r x) (Ico 0 T) s) (Ico 0 T) t -
        deriv (deriv (waveDuhamel1D F t)) x =
      F t x := by
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have hcl_d : ∀ s < T, Differentiable ℝ (clampTime F s) := fun s hs ↦
    hFd (max s 0) ⟨le_max_right _ _, max_lt hs hT⟩
  have hcl_x : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (clampTime F p.1) p.2) (Iio T ×ˢ univ) :=
    hFx.comp ((continuous_fst.max continuous_const).prodMk continuous_snd).continuousOn
      fun _ hp ↦ ⟨⟨le_max_right _ _, max_lt hp.1 hT⟩, mem_univ _⟩
  obtain ⟨hd_tt, hd_xx⟩ :=
    (contDiffOn_two_and_partials_of_isOpen hT (continuousOn_clampTime hT hF) hcl_d hcl_x).2
      t ht.2 x
  have hdt_congr : ∀ s ∈ Ico 0 T,
      derivWithin (fun r ↦ waveDuhamel1D F r x) (Ico 0 T) s =
        (2 : ℝ)⁻¹ • ∫ τ in (0 : ℝ)..s,
          (clampTime F τ (x + s - τ) + clampTime F τ (x - s + τ)) := by
    intro s hs
    rw [derivWithin_waveDuhamel1D_time hF hs x]
    congr 1; refine integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.1] at hτ
    simp [clampTime, max_eq_left hτ.1]
  have hd_tt_within : HasDerivWithinAt
      (fun s ↦ derivWithin (fun r ↦ waveDuhamel1D F r x) (Ico 0 T) s)
      (clampTime F t x + (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t,
        (deriv (clampTime F s) (x + t - s) - deriv (clampTime F s) (x - t + s))) (Ico 0 T) t :=
    hd_tt.hasDerivWithinAt.congr (fun s hs ↦ hdt_congr s hs) (hdt_congr t ht)
  have hdx_congr : deriv (waveDuhamel1D F t) =
      fun z ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t,
        (clampTime F s (z + t - s) - clampTime F s (z - t + s)) := by
    ext z
    rw [deriv_waveDuhamel1D_space hF ht z]
    congr 1; refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [clampTime, max_eq_left hs.1]
  rw [hd_tt_within.derivWithin (uniqueDiffOn_Ico 0 T t ht), hdx_congr, hd_xx.deriv,
    add_sub_cancel_right]
  simp [clampTime, max_eq_left ht.1]

/-- **Semilinear mild-to-classical bootstrap**: if `0 < T`, `f ∈ C²`, `g ∈ C¹`, `N` is jointly `C¹`
on `ℝ × E`, and `u` is a jointly continuous mild solution of
`u t x = dAlembert f g t x + waveDuhamel1D (fun s y ↦ N y (u s y)) t x` on `[0, T) × ℝ`, then `u`
is `C²` on `[0, T) × ℝ` and solves `(∂_t² - ∂_x²) u = N(·, u)` with initial data `(f, g)`. -/
theorem contDiffOn_two_of_eq_dAlembert_add_waveDuhamel1D {T : ℝ} (hT : 0 < T)
    {f g : ℝ → E} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {N : ℝ → E → E} (hN : ContDiff ℝ 1 (uncurry N))
    {u : ℝ → ℝ → E} (hu₀ : ContinuousOn (uncurry u) (Ico 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      u t x = dAlembert f g t x + waveDuhamel1D (fun s y ↦ N y (u s y)) t x) :
    ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ) ∧
      u 0 = f ∧
      (∀ x : ℝ, derivWithin (fun s ↦ u s x) (Ico 0 T) 0 = g x) ∧
      ∀ t ∈ Ico 0 T, ∀ x : ℝ,
        derivWithin (fun s ↦ derivWithin (fun r ↦ u r x) (Ico 0 T) s) (Ico 0 T) t -
            deriv (deriv (u t)) x =
          N x (u t x) := by
  let S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  let Fu : ℝ → ℝ → E := fun s y ↦ N y (u s y)
  have hFu_cont : ContinuousOn (uncurry Fu) S :=
    hN.continuous.comp_continuousOn (continuousOn_snd.prodMk hu₀)
  have hdA_c2 : ContDiff ℝ 2 (uncurry (dAlembert f g)) := contDiff_dAlembert hf hg
  have hu_c1 : ContDiffOn ℝ 1 (uncurry u) S :=
    ((hdA_c2.contDiffOn.of_le one_le_two).add
      (contDiffOn_one_waveDuhamel1D hT hFu_cont)).congr fun p hp ↦ heq p.1 hp.1 p.2
  have hu_dx_has : ∀ t ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivAt (u t) (fderivWithin ℝ (uncurry u) S (t, y) (0, 1)) y := by
    intro t ht y
    have hfd := (hu_c1.differentiableOn one_ne_zero (t, y) ⟨ht, mem_univ y⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun z : ℝ ↦ (t, z)) ((0 : ℝ), (1 : ℝ)) univ y :=
      (TauCeti.hasDerivAt_prodMk_right t y).hasDerivWithinAt
    exact hasDerivWithinAt_univ.mp
      (hfd.comp_hasDerivWithinAt y hline fun z _ ↦ ⟨ht, mem_univ z⟩)
  have hu_d : ∀ t ∈ Ico 0 T, Differentiable ℝ (u t) :=
    fun t ht y ↦ (hu_dx_has t ht y).differentiableAt
  have hu_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) S :=
    ((hu_c1.continuousOn_fderivWithin hS_uniq le_rfl).clm_apply continuousOn_const).congr
      fun p hp ↦ (hu_dx_has p.1 hp.1 p.2).deriv
  have hFu_dx_has : ∀ t ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivAt (Fu t) (fderiv ℝ (uncurry N) (y, u t y) (1, deriv (u t) y)) y := by
    intro t ht y
    have hNd := ((hN.differentiable one_ne_zero) (y, u t y)).hasFDerivAt
    have hpair : HasDerivAt (fun z : ℝ ↦ (z, u t z)) (1, deriv (u t) y) y :=
      (hasDerivAt_id y).prodMk (hu_d t ht y).hasDerivAt
    exact hNd.comp_hasDerivAt y hpair
  have hFu_d : ∀ t ∈ Ico 0 T, Differentiable ℝ (Fu t) :=
    fun t ht y ↦ (hFu_dx_has t ht y).differentiableAt
  have hFu_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (Fu p.1) p.2) S :=
    (((hN.continuous_fderiv one_ne_zero).comp_continuousOn
      (continuousOn_snd.prodMk hu₀)).clm_apply
      (continuousOn_const.prodMk hu_dx_cont)).congr fun p hp ↦ (hFu_dx_has p.1 hp.1 p.2).deriv
  have hW_c2 : ContDiffOn ℝ 2 (uncurry (waveDuhamel1D Fu)) S :=
    contDiffOn_two_waveDuhamel1D hT hFu_cont hFu_d hFu_dx_cont
  have hu_c2 : ContDiffOn ℝ 2 (uncurry u) S :=
    (hdA_c2.contDiffOn.add hW_c2).congr fun p hp ↦ heq p.1 hp.1 p.2
  have hu0 : u 0 = f := by
    ext x
    rw [heq 0 ⟨le_rfl, hT⟩ x, dAlembert_time_zero, waveDuhamel1D_zero_left, add_zero]
  have hdt0 : ∀ x : ℝ, derivWithin (fun s ↦ u s x) (Ico 0 T) 0 = g x := by
    intro x
    have hd₁ : HasDerivWithinAt (fun s ↦ dAlembert f g s x) (g x) (Ico 0 T) 0 := by
      have hf1 : Differentiable ℝ f := (hf.of_le one_le_two).differentiable one_ne_zero
      have hd := (hasDerivAt_dAlembert_time hf1 hg.continuous 0 x).hasDerivWithinAt
        (s := Ico 0 T)
      refine hd.congr_deriv ?_
      rw [add_zero, sub_zero, smul_add, smul_sub]
      module
    have hd₂ : HasDerivWithinAt (fun s ↦ waveDuhamel1D Fu s x) 0 (Ico 0 T) 0 := by
      simpa using hasDerivWithinAt_waveDuhamel1D_time hFu_cont ⟨le_rfl, hT⟩ x
    have hd_sum : HasDerivWithinAt (fun s ↦ u s x) (g x + 0) (Ico 0 T) 0 :=
      (hd₁.add hd₂).congr (fun s hs ↦ heq s hs x) (heq 0 ⟨le_rfl, hT⟩ x)
    simpa using hd_sum.derivWithin (uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩)
  have hpde : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      derivWithin (fun s ↦ derivWithin (fun r ↦ u r x) (Ico 0 T) s) (Ico 0 T) t -
          deriv (deriv (u t)) x =
        N x (u t x) := by
    intro t ht x
    have hdA_curv : ContDiff ℝ 2 (fun r ↦ dAlembert f g r x) :=
      hdA_c2.comp (contDiff_id.prodMk contDiff_const)
    have hdA_t1 : ∀ s, DifferentiableAt ℝ (fun r ↦ dAlembert f g r x) s :=
      fun s ↦ (hdA_curv.differentiable (by norm_num)) s
    have hdA_t2 : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ dAlembert f g r x) s) t :=
      (((contDiff_succ_iff_deriv.mp hdA_curv).2.2).differentiable one_ne_zero) t
    have hdt1_split : ∀ s ∈ Ico 0 T,
        derivWithin (fun r ↦ u r x) (Ico 0 T) s =
          deriv (fun r ↦ dAlembert f g r x) s +
            derivWithin (fun r ↦ waveDuhamel1D Fu r x) (Ico 0 T) s := by
      intro s hs
      have hd₁ := (hdA_t1 s).hasDerivAt.hasDerivWithinAt (s := Ico 0 T)
      have hd₂ := hasDerivWithinAt_waveDuhamel1D_time hFu_cont hs x
      have hd_u := (hd₁.add hd₂).congr (fun r hr ↦ heq r hr x) (heq s hs x)
      rw [hd_u.derivWithin (uniqueDiffOn_Ico 0 T s hs),
        hd₂.derivWithin (uniqueDiffOn_Ico 0 T s hs)]
    have hW_t2_diff : DifferentiableWithinAt ℝ
        (fun s ↦ derivWithin (fun r ↦ waveDuhamel1D Fu r x) (Ico 0 T) s) (Ico 0 T) t := by
      have hcl_d : ∀ s < T, Differentiable ℝ (clampTime Fu s) := fun s hs ↦
        hFu_d (max s 0) ⟨le_max_right _ _, max_lt hs hT⟩
      have hcl_x : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (clampTime Fu p.1) p.2) (Iio T ×ˢ univ) :=
        hFu_dx_cont.comp ((continuous_fst.max continuous_const).prodMk continuous_snd).continuousOn
          fun _ hp ↦ ⟨⟨le_max_right _ _, max_lt hp.1 hT⟩, mem_univ _⟩
      obtain ⟨hd_tt, _⟩ := (contDiffOn_two_and_partials_of_isOpen hT
        (continuousOn_clampTime hT hFu_cont) hcl_d hcl_x).2 t ht.2 x
      have hcongr : ∀ s ∈ Ico 0 T,
          derivWithin (fun r ↦ waveDuhamel1D Fu r x) (Ico 0 T) s =
            (2 : ℝ)⁻¹ • ∫ τ in (0 : ℝ)..s,
              (clampTime Fu τ (x + s - τ) + clampTime Fu τ (x - s + τ)) := by
        intro s hs
        rw [derivWithin_waveDuhamel1D_time hFu_cont hs x]
        congr 1; refine integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hs.1] at hτ
        simp [clampTime, max_eq_left hτ.1]
      exact (hd_tt.hasDerivWithinAt.congr hcongr (hcongr t ht)).differentiableWithinAt
    have hdt2_split :
        derivWithin (fun s ↦ derivWithin (fun r ↦ u r x) (Ico 0 T) s) (Ico 0 T) t =
          deriv (fun s ↦ deriv (fun r ↦ dAlembert f g r x) s) t +
            derivWithin (fun s ↦ derivWithin (fun r ↦ waveDuhamel1D Fu r x) (Ico 0 T) s)
              (Ico 0 T) t :=
      (((hdA_t2.hasDerivAt.hasDerivWithinAt (s := Ico 0 T)).add
        hW_t2_diff.hasDerivWithinAt).congr hdt1_split (hdt1_split t ht)).derivWithin
        (uniqueDiffOn_Ico 0 T t ht)
    have hu_t_eq : u t = dAlembert f g t + waveDuhamel1D Fu t := by ext z; exact heq t ht z
    have hdA_s_c2 : ContDiff ℝ 2 (dAlembert f g t) :=
      hdA_c2.comp (contDiff_const.prodMk contDiff_id)
    have hW_s_c2 : ContDiff ℝ 2 (waveDuhamel1D Fu t) :=
      hW_c2.comp_contDiff (contDiff_const.prodMk contDiff_id) fun z ↦ ⟨ht, mem_univ z⟩
    have hdx1_eq : deriv (u t) = deriv (dAlembert f g t) + deriv (waveDuhamel1D Fu t) := by
      ext z; rw [hu_t_eq]
      exact deriv_add ((hdA_s_c2.differentiable (by norm_num)) z)
        ((hW_s_c2.differentiable (by norm_num)) z)
    have hdx2_split : deriv (deriv (u t)) x =
        deriv (deriv (dAlembert f g t)) x + deriv (deriv (waveDuhamel1D Fu t)) x := by
      rw [hdx1_eq]
      exact deriv_add
        ((((contDiff_succ_iff_deriv.mp hdA_s_c2).2.2).differentiable one_ne_zero) x)
        ((((contDiff_succ_iff_deriv.mp hW_s_c2).2.2).differentiable one_ne_zero) x)
    rw [hdt2_split, hdx2_split]
    have hrearr :
        (deriv (fun s ↦ deriv (fun r ↦ dAlembert f g r x) s) t +
          derivWithin (fun s ↦ derivWithin (fun r ↦ waveDuhamel1D Fu r x) (Ico 0 T) s)
            (Ico 0 T) t) -
          (deriv (deriv (dAlembert f g t)) x + deriv (deriv (waveDuhamel1D Fu t)) x) =
        (deriv (fun s ↦ deriv (fun r ↦ dAlembert f g r x) s) t -
          deriv (deriv (dAlembert f g t)) x) +
        (derivWithin (fun s ↦ derivWithin (fun r ↦ waveDuhamel1D Fu r x) (Ico 0 T) s)
            (Ico 0 T) t -
          deriv (deriv (waveDuhamel1D Fu t)) x) := by abel
    rw [hrearr, sub_eq_zero.mpr (deriv_deriv_dAlembert hf hg t x),
      derivWithin_derivWithin_waveDuhamel1D_sub_deriv_deriv hFu_cont hFu_d hFu_dx_cont ht x,
      zero_add]
  exact ⟨hu_c2, hu0, hdt0, hpde⟩

end ClassicalC2AndBootstrap

end PDE
