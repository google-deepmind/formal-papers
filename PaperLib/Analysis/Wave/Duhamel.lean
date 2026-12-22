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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Duhamel's Formula for the One-Dimensional Inhomogeneous Wave Equation

This module defines the Duhamel operator `TauCeti.PDE.waveDuhamel` for the one-dimensional
inhomogeneous wave equation

`∂ₜ²u = ∂ₓ²u + w`, `u(0, x) = f(x)`, `∂ₜu(0, x) = g(x)`,

for functions `u w : ℝ → ℝ → F` taking values in a real normed (or Banach) space `F`, using the
same time-first convention as `TauCeti.PDE.dAlembert`:

`waveDuhamel w t x = (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∫ y in x - t + s..x + t - s, w s y`.

We establish:
1. **Basic algebraic, domain-of-dependence, linearity, and monotonicity properties** (`_def`,
   time-zero and zero-source simplification, time-reversal symmetry `waveDuhamel_neg_time`,
   light-cone congruence `waveDuhamel_congr` and `waveDuhamel_congr_cone`, constant forcing
   `waveDuhamel_const`, positivity `waveDuhamel_nonneg`, monotonicity `waveDuhamel_mono`,
   additivity `waveDuhamel_add`, and scalar homogeneity `waveDuhamel_smul`).
2. **Duhamel representation theorems** (`eq_dAlembert_add_waveDuhamel_of_Ico`,
   `eq_dAlembert_add_waveDuhamel_of_Ico_deriv`, and `eq_dAlembert_add_waveDuhamel`): every `C²`
   solution `u` on `[0, T) × ℝ` (or globally on `ℝ × ℝ`) of `∂ₜ²u = ∂ₓ²u + w` with continuous source
   `w` equals `dAlembert (u 0) (∂ₜu(0, ·)) + waveDuhamel w` everywhere on the domain.
3. **Explicit polynomial witness** (`waveDuhamel_poly_witness`): applying
   `eq_dAlembert_add_waveDuhamel` to `u(t, x) = (1 / 2) * t ^ 2` with unit forcing `w = 1` recovers
   `(1 / 2) * t ^ 2 = 0 + waveDuhamel (fun _ _ ↦ 1) t x` for both positive and negative times `t`.

## Main declarations

* `TauCeti.PDE.waveDuhamel`, `TauCeti.PDE.waveDuhamel_def`,
  `TauCeti.PDE.waveDuhamel_zero_time`, `TauCeti.PDE.waveDuhamel_zero`,
  `TauCeti.PDE.waveDuhamel_neg_time`, `TauCeti.PDE.waveDuhamel_congr`,
  `TauCeti.PDE.waveDuhamel_congr_cone`, `TauCeti.PDE.waveDuhamel_const`,
  `TauCeti.PDE.waveDuhamel_nonneg`, `TauCeti.PDE.waveDuhamel_mono`,
  `TauCeti.PDE.waveDuhamel_add`, `TauCeti.PDE.waveDuhamel_smul`
* `TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico`,
  `TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico_deriv`,
  `TauCeti.PDE.eq_dAlembert_add_waveDuhamel`
* `TauCeti.PDE.waveDuhamel_poly_witness`

## References

* Yuki Haruyama, Hiroyuki Takamura, *Blow-up of classical solutions of quasilinear wave
  equations in one space dimension*, arXiv:2404.06274 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Set Function MeasureTheory intervalIntegral
open scoped ContDiff Topology

/-! ### Definition and basic properties of the Duhamel operator -/

section Basic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Duhamel's operator** for the one-dimensional inhomogeneous wave equation `∂ₜ²u = ∂ₓ²u + w`
with zero Cauchy data at time `0`:
`waveDuhamel w t x = (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∫ y in x - t + s..x + t - s, w s y`. -/
def waveDuhamel (w : ℝ → ℝ → F) (t x : ℝ) : F :=
  (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∫ y in x - t + s..x + t - s, w s y

/-- Unfolds `waveDuhamel w t x` to the iterated space-time cone integral. -/
theorem waveDuhamel_def (w : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamel w t x =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∫ y in x - t + s..x + t - s, w s y := by
  rfl

/-- At time zero, the Duhamel integral vanishes. -/
@[simp, grind =]
theorem waveDuhamel_zero_time (w : ℝ → ℝ → F) (x : ℝ) : waveDuhamel w 0 x = 0 := by
  simp [waveDuhamel_def]

/-- The Duhamel integral of the zero source vanishes identically. -/
@[simp, grind =]
theorem waveDuhamel_zero (t x : ℝ) : waveDuhamel (0 : ℝ → ℝ → F) t x = 0 := by
  simp [waveDuhamel_def]

/-- Time-reversal identity for `waveDuhamel`: negating the evaluation time reverses the time
argument of the source `w` unconditionally for all `t x : ℝ`. -/
theorem waveDuhamel_neg_time (w : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamel w (-t) x = waveDuhamel (fun s y ↦ w (-s) y) t x := by
  rw [waveDuhamel_def, waveDuhamel_def]
  have h1 : (∫ s in (0 : ℝ)..(-t), ∫ y in x - (-t) + s..x + (-t) - s, w s y) =
      -∫ s in (-t)..0, ∫ y in x + t + s..x - t - s, w s y := by
    rw [integral_symm]
    simp_rw [sub_neg_eq_add, ← sub_eq_add_neg]
  have h2 : (∫ s in (-t)..0, ∫ y in x + t + s..x - t - s, w s y) =
      ∫ s in (0 : ℝ)..t, ∫ y in x + t - s..x - t + s, w (-s) y := by
    have hcomp := integral_comp_neg (a := 0) (b := t)
      (fun s ↦ ∫ y in x + t + s..x - t - s, w s y)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine integral_congr fun s _ ↦ ?_
    rw [← sub_eq_add_neg, sub_neg_eq_add]
  have h3 : (∫ s in (0 : ℝ)..t, ∫ y in x + t - s..x - t + s, w (-s) y) =
      -∫ s in (0 : ℝ)..t, ∫ y in x - t + s..x + t - s, w (-s) y := by
    rw [← intervalIntegral.integral_neg]
    exact integral_congr fun s _ ↦ integral_symm (x - t + s) (x + t - s)
  rw [h1, h2, h3, neg_neg]

/-- **Domain of dependence.** If two sources agree on the light-cone triangle between `x - t + s`
and `x + t - s` for all `s` between `0` and `t`, then their Duhamel integrals at `(t, x)` agree. -/
theorem waveDuhamel_congr {w w' : ℝ → ℝ → F} {t x : ℝ}
    (hw : ∀ s ∈ uIcc 0 t, ∀ y ∈ uIcc (x - t + s) (x + t - s), w s y = w' s y) :
    waveDuhamel w t x = waveDuhamel w' t x := by
  rw [waveDuhamel_def, waveDuhamel_def]
  congr 1
  exact integral_congr fun s hs ↦ integral_congr fun y hy ↦ hw s hs y hy

/-- **Symmetric cone congruence.** If two sources agree on the backward/forward symmetric cone
`[x - |t - s|, x + |t - s|]` for all `s` between `0` and `t`, then their Duhamel integrals at
`(t, x)` agree. -/
theorem waveDuhamel_congr_cone {w w' : ℝ → ℝ → F} {t x : ℝ}
    (hw : ∀ s ∈ uIcc 0 t, ∀ y ∈ Icc (x - |t - s|) (x + |t - s|), w s y = w' s y) :
    waveDuhamel w t x = waveDuhamel w' t x := by
  refine waveDuhamel_congr fun s hs y hy ↦ hw s hs y ?_
  have hsub : uIcc (x - t + s) (x + t - s) ⊆ Icc (x - |t - s|) (x + |t - s|) := by
    refine uIcc_subset_Icc ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · linarith [neg_le_abs (t - s), le_abs_self (t - s)]
    · linarith [neg_le_abs (t - s), le_abs_self (t - s)]
    · linarith [neg_le_abs (t - s), le_abs_self (t - s)]
    · linarith [neg_le_abs (t - s), le_abs_self (t - s)]
  exact hsub hy

/-- **Constant source.** For a Banach-valued constant source `c`, `waveDuhamel (fun _ _ ↦ c) t x`
equals `(t ^ 2 / 2) • c` for every `t x : ℝ` (including negative `t`). -/
theorem waveDuhamel_const [CompleteSpace F] (c : F) (t x : ℝ) :
    waveDuhamel (fun _ _ ↦ c) t x = (t ^ 2 / 2) • c := by
  rw [waveDuhamel_def]
  have hinner (s : ℝ) : ∫ _ in x - t + s..x + t - s, c = (2 * (t - s)) • c := by
    rw [intervalIntegral.integral_const]
    congr 1
    ring
  simp_rw [hinner, intervalIntegral.integral_smul_const]
  have houter : ∫ s in (0 : ℝ)..t, 2 * (t - s) = t ^ 2 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ -(t - r) ^ 2) (2 * (t - s)) s := by
      intro s _
      have hd := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).pow 2
      exact hd.neg.congr_deriv (by dsimp; ring)
    have hint : IntervalIntegrable (fun s ↦ 2 * (t - s)) volume 0 t :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 t
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  rw [houter, smul_smul]
  congr 1
  ring

end Basic

section BasicHelpers

private lemma mapsTo_char_cone_uIcc (t x : ℝ) :
    MapsTo (fun s ↦ x - t + s) (uIcc 0 t) (uIcc (x - t) (x + t)) ∧
      MapsTo (fun s ↦ x + t - s) (uIcc 0 t) (uIcc (x - t) (x + t)) := by
  constructor <;> intro s hs <;> rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hs
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [uIcc_of_ge ht] at hs
    rw [uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [uIcc_of_le ht] at hs
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [uIcc_of_ge ht] at hs
    rw [uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma intervalIntegrable_waveDuhamel_inner {F : Type*} [NormedAddCommGroup F]
    {w : ℝ → ℝ → F} {t x s : ℝ}
    (hw : ContinuousOn (uncurry w) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) (hs : s ∈ uIcc 0 t) :
    IntervalIntegrable (w s) volume (x - t + s) (x + t - s) := by
  have hmaps := mapsTo_char_cone_uIcc t x
  have hcont : ContinuousOn (w s) (uIcc (x - t) (x + t)) :=
    hw.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hs, hy⟩
  exact (hcont.mono (uIcc_subset_uIcc (hmaps.1 hs) (hmaps.2 hs))).intervalIntegrable

end BasicHelpers

section BasicLinearity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma intervalIntegrable_waveDuhamel_outer {w : ℝ → ℝ → F} {t x : ℝ}
    (hw : ContinuousOn (uncurry w) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    IntervalIntegrable (fun s ↦ ∫ y in x - t + s..x + t - s, w s y) volume 0 t := by
  set A := min (x - t) (x + t)
  set B := max (x - t) (x + t)
  set t₁ := min 0 t
  set t₂ := max 0 t
  have hswap : ContinuousOn (uncurry (fun y s ↦ w s y)) (Icc A B ×ˢ Icc t₁ t₂) :=
    hw.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦ ⟨hp.2, hp.1⟩
  have hmaps := mapsTo_char_cone_uIcc t x
  have hcont : ContinuousOn (fun s ↦ ∫ y in x - t + s..x + t - s, w s y) (uIcc 0 t) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hswap
      (continuousOn_const.add continuousOn_id) (continuousOn_const.sub continuousOn_id)
      hmaps.1 hmaps.2
  exact hcont.intervalIntegrable

/-- **Additivity.** If `w₁` and `w₂` are jointly continuous on the space-time rectangle
`uIcc 0 t ×ˢ uIcc (x - t) (x + t)`, then `waveDuhamel (w₁ + w₂) t x = waveDuhamel w₁ t x +
waveDuhamel w₂ t x`. -/
theorem waveDuhamel_add {w₁ w₂ : ℝ → ℝ → F} {t x : ℝ}
    (hw₁ : ContinuousOn (uncurry w₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)))
    (hw₂ : ContinuousOn (uncurry w₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    waveDuhamel (w₁ + w₂) t x = waveDuhamel w₁ t x + waveDuhamel w₂ t x := by
  rw [waveDuhamel_def, waveDuhamel_def, waveDuhamel_def, ← smul_add]
  congr 1
  have hinner : ∀ s ∈ uIcc 0 t,
      ∫ y in x - t + s..x + t - s, (w₁ + w₂) s y =
        (∫ y in x - t + s..x + t - s, w₁ s y) + ∫ y in x - t + s..x + t - s, w₂ s y :=
    fun s hs ↦ integral_add (intervalIntegrable_waveDuhamel_inner hw₁ hs)
      (intervalIntegrable_waveDuhamel_inner hw₂ hs)
  rw [integral_congr hinner]
  exact integral_add (intervalIntegrable_waveDuhamel_outer hw₁)
    (intervalIntegrable_waveDuhamel_outer hw₂)

/-- **Scalar homogeneity.** If `w` is jointly continuous on `uIcc 0 t ×ˢ uIcc (x - t) (x + t)`,
then `waveDuhamel (c • w) t x = c • waveDuhamel w t x`. -/
theorem waveDuhamel_smul (c : ℝ) {w : ℝ → ℝ → F} {t x : ℝ}
    (hw : ContinuousOn (uncurry w) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    waveDuhamel (c • w) t x = c • waveDuhamel w t x := by
  rw [waveDuhamel_def, waveDuhamel_def]
  have hinner : ∀ s ∈ uIcc 0 t,
      ∫ y in x - t + s..x + t - s, (c • w) s y = c • ∫ y in x - t + s..x + t - s, w s y :=
    fun s hs ↦ (intervalIntegrable_waveDuhamel_inner hw hs).integral_smul c
  rw [integral_congr hinner, (intervalIntegrable_waveDuhamel_outer hw).integral_smul c, smul_comm]

/-- **Nonnegativity.** For a real-valued source `w` and `0 ≤ t`, if `w ≥ 0` on the forward/backward
cone `{(s, y) | 0 ≤ s ≤ t, x - t + s ≤ y ≤ x + t - s}`, then `0 ≤ waveDuhamel w t x`. -/
theorem waveDuhamel_nonneg {w : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hw : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc (x - t + s) (x + t - s), 0 ≤ w s y) :
    0 ≤ waveDuhamel w t x := by
  rw [waveDuhamel_def, smul_eq_mul]
  refine mul_nonneg (by norm_num) (integral_nonneg ht fun s hs ↦ ?_)
  exact integral_nonneg (by linarith [hs.2]) fun y hy ↦ hw s hs y hy

/-- **Monotonicity.** For real-valued sources `w₁, w₂` jointly continuous on
`Icc 0 t ×ˢ Icc (x - t) (x + t)` with `0 ≤ t`, if `w₁ ≤ w₂` pointwise on the cone
`{(s, y) | 0 ≤ s ≤ t, x - t + s ≤ y ≤ x + t - s}`, then
`waveDuhamel w₁ t x ≤ waveDuhamel w₂ t x`. -/
theorem waveDuhamel_mono {w₁ w₂ : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hw₁ : ContinuousOn (uncurry w₁) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hw₂ : ContinuousOn (uncurry w₂) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hle : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc (x - t + s) (x + t - s), w₁ s y ≤ w₂ s y) :
    waveDuhamel w₁ t x ≤ waveDuhamel w₂ t x := by
  have hw₁' : ContinuousOn (uncurry w₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) := by
    rwa [uIcc_of_le ht, uIcc_of_le (by linarith)]
  have hw₂' : ContinuousOn (uncurry w₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) := by
    rwa [uIcc_of_le ht, uIcc_of_le (by linarith)]
  rw [waveDuhamel_def, waveDuhamel_def, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_on ht
    (intervalIntegrable_waveDuhamel_outer hw₁') (intervalIntegrable_waveDuhamel_outer hw₂')
    fun s hs ↦ ?_) (by norm_num)
  have hs_u : s ∈ uIcc 0 t := uIcc_of_le ht ▸ hs
  exact integral_mono_on (by linarith [hs.2])
    (intervalIntegrable_waveDuhamel_inner hw₁' hs_u)
    (intervalIntegrable_waveDuhamel_inner hw₂' hs_u) (hle s hs)

end BasicLinearity

/-! ### Duhamel representation theorem for the 1D inhomogeneous wave equation -/

section Representation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma fderivWithin_Ico_eq_fderiv {T : ℝ} {u : ℝ → ℝ → F} {p : ℝ × ℝ}
    (hp : p ∈ Ioo 0 T ×ˢ (univ : Set ℝ)) :
    fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) p = fderiv ℝ (uncurry u) p :=
  fderivWithin_of_mem_nhds <| mem_nhds_iff.mpr
    ⟨Ioo 0 T ×ˢ univ, prod_mono Ioo_subset_Ico_self Subset.rfl, isOpen_Ioo.prod isOpen_univ, hp⟩

private lemma contDiffAt_of_mem_Ioo_prod_univ {T : ℝ} {u : ℝ → ℝ → F}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ)) {p : ℝ × ℝ}
    (hp : p ∈ Ioo 0 T ×ˢ (univ : Set ℝ)) :
    ContDiffAt ℝ 2 (uncurry u) p :=
  hu.contDiffAt <| mem_nhds_iff.mpr
    ⟨Ioo 0 T ×ˢ univ, prod_mono Ioo_subset_Ico_self Subset.rfl, isOpen_Ioo.prod isOpen_univ, hp⟩

private lemma dAlembert_neg_time (f g : ℝ → F) (t x : ℝ) :
    dAlembert f (-g) (-t) x = dAlembert f g t x := by
  rw [dAlembert_def, dAlembert_def, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (f (x - t))]
  congr 1
  simp only [Pi.neg_apply, intervalIntegral.integral_neg]
  rw [integral_symm (x - t) (x + t), neg_neg]

private lemma integral_triangular_duhamel_eq {w : ℝ → ℝ → F} {t x : ℝ}
    (ht : 0 ≤ t) (hw : ContinuousOn (uncurry w) (Icc 0 t ×ˢ Icc (x - t) (x + t))) :
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, w r (x - t + 2 * s - r)) = waveDuhamel w t x := by
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let fG : ℝ × ℝ → F := fun p ↦ w p.2 (x - t + 2 * max p.1 p.2 - p.2)
  let G : ℝ → ℝ → F := fun s r ↦ K.indicator fG (s, r)
  have hK_meas : MeasurableSet K := measurableSet_le measurable_snd measurable_fst
  have hcont_G : ContinuousOn fG (Icc 0 t ×ˢ Icc 0 t) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.2, x - t + 2 * max p.1 p.2 - p.2)) :=
      continuous_snd.prodMk
        ((continuous_const.add (continuous_const.mul (continuous_fst.max continuous_snd))).sub
          continuous_snd)
    refine hw.comp hmap.continuousOn fun p hp ↦ ?_
    refine ⟨hp.2, ⟨?_, ?_⟩⟩
    · have hle : p.2 ≤ max p.1 p.2 := le_max_right _ _
      linarith [hp.2.1]
    · have hle : max p.1 p.2 ≤ t := max_le hp.1.2 hp.2.2
      linarith [hp.2.1]
  have hint_G : IntegrableOn (uncurry G) (uIoc 0 t ×ˢ uIoc 0 t) := by
    have hint_Icc : IntegrableOn fG (Icc 0 t ×ˢ Icc 0 t) :=
      hcont_G.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_Ioc : IntegrableOn fG (uIoc 0 t ×ˢ uIoc 0 t) := by
      rw [uIoc_of_le ht]
      exact hint_Icc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine (hint_Ioc.indicator hK_meas).congr_fun (fun p _ ↦ rfl)
      (measurableSet_uIoc.prod measurableSet_uIoc)
  have hlhs : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, w r (x - t + 2 * s - r)) =
      ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, G s r := by
    rw [integral_of_le ht, integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [integral_of_le hs.1.le, integral_of_le ht]
    have hind : (fun r ↦ G s r) = (Iic s).indicator (fun r ↦ w r (x - t + 2 * s - r)) := by
      ext r
      by_cases hr : r ≤ s
      · simp [G, K, fG, hr]
      · simp [G, K, hr]
    have hset : Ioc 0 t ∩ Iic s = Ioc 0 s := by
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iic, hset]
  have hrhs : (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, G s r) = waveDuhamel w t x := by
    rw [waveDuhamel_def, integral_of_le ht, integral_of_le ht]
    have hsm : (2 : ℝ)⁻¹ • ∫ r in Ioc 0 t, ∫ y in x - t + r..x + t - r, w r y =
        ∫ r in Ioc 0 t, (2 : ℝ)⁻¹ • ∫ y in x - t + r..x + t - r, w r y := by
      rw [← MeasureTheory.integral_smul]
    rw [hsm]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hind : (fun s ↦ G s r) = (Ici r).indicator (fun s ↦ w r (x - t + 2 * s - r)) := by
      ext s
      by_cases hs : r ≤ s
      · simp [G, K, fG, hs]
      · simp [G, K, hs]
    have hset : Ioc 0 t ∩ Ici r = Icc r t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hr.1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [integral_of_le ht, hind, setIntegral_indicator measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, ← integral_of_le hr.2]
    have hcomp := integral_comp_mul_add (w r) two_ne_zero (x - t - r) (a := r) (b := t)
    have hsub : (fun s ↦ w r (x - t + 2 * s - r)) = fun s ↦ w r (2 * s + (x - t - r)) := by
      ext s; ring_nf
    rw [hsub, hcomp]
    congr 2 <;> ring
  rw [hlhs, intervalIntegral_intervalIntegral_swap hint_G, hrhs]

variable [CompleteSpace F]

private lemma fderivWithin_apply_one_one_sub_eq {T : ℝ} {u w : ℝ → ℝ → F}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ))
    (hw : ContinuousOn (uncurry w) (Ico 0 T ×ˢ univ))
    (hwave : ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + w t x)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (z : ℝ) :
    fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, z) (1, 1) -
        fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (0, z + s) (1, 1) =
      ∫ r in (0 : ℝ)..s, w r (z + s - r) := by
  set S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  set U := uncurry u
  set D1 := fderivWithin ℝ U S
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hD1_cont : ContinuousOn D1 S := hu.continuousOn_fderivWithin hS (by norm_num)
  let φ : ℝ → F := fun r ↦ D1 (r, z + s - r) (1, 1)
  have hφ_cont : ContinuousOn φ (Icc 0 s) := by
    have hmap : ContinuousOn (fun r : ℝ ↦ D1 (r, z + s - r)) (Icc 0 s) :=
      hD1_cont.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
        fun r hr ↦ ⟨⟨hr.1, hr.2.trans_lt hs.2⟩, mem_univ _⟩
    exact hmap.clm_apply continuousOn_const
  have hφ_deriv : ∀ r ∈ Ioo 0 s, HasDerivAt φ (w r (z + s - r)) r := by
    intro r hr
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hs.2⟩
    set y : ℝ := z + s - r
    set p : ℝ × ℝ := (r, y)
    have hp : p ∈ Ioo 0 T ×ˢ (univ : Set ℝ) := ⟨hrT, mem_univ _⟩
    have hu_at : ContDiffAt ℝ 2 U p := contDiffAt_of_mem_Ioo_prod_univ hu hp
    have hD_at : DifferentiableAt ℝ (fderiv ℝ U) p :=
      (hu_at.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
    have hpure : fderiv ℝ (fderiv ℝ U) p (1, 0) (1, 0) =
        fderiv ℝ (fderiv ℝ U) p (0, 1) (0, 1) + w r y := by
      have ht_eq : (fun a ↦ deriv (fun b ↦ u b y) a) =ᶠ[𝓝 r]
          fun a ↦ fderiv ℝ U (a, y) (1, 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds hrT] with a ha
        have ha_at : DifferentiableAt ℝ U (a, y) :=
          (contDiffAt_of_mem_Ioo_prod_univ hu ⟨ha, mem_univ _⟩).differentiableAt (by norm_num)
        exact (TauCeti.hasDerivAt_slice_left ha_at).deriv
      have hx_eq : deriv (u r) = fun y' ↦ fderiv ℝ U (r, y') (0, 1) := by
        ext y'
        have hy'_at : DifferentiableAt ℝ U (r, y') :=
          (contDiffAt_of_mem_Ioo_prod_univ hu ⟨hrT, mem_univ _⟩).differentiableAt (by norm_num)
        exact (TauCeti.hasDerivAt_slice_right hy'_at).deriv
      have hw_r := hwave r hrT y
      rw [ht_eq.deriv_eq, hx_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hD_at (1, 0)).deriv,
        (TauCeti.hasDerivAt_fderiv_apply_snd hD_at (0, 1)).deriv] at hw_r
      exact hw_r
    have hsymm : IsSymmSndFDerivAt ℝ U p := hu_at.isSymmSndFDerivAt (by simp)
    have hsecond : fderiv ℝ (fderiv ℝ U) p (1, -1) (1, 1) = w r y := by
      have e1 : ((1, -1) : ℝ × ℝ) = (1, 0) - (0, 1) := by simp
      have e2 : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by simp
      rw [e1, e2, map_sub, map_add]
      simp only [sub_apply]
      rw [hpure, hsymm (1, 0) (0, 1)]
      abel
    have hline : HasDerivAt (fun q ↦ fderiv ℝ U ((0, z + s) + q • (1, -1)) (1, 1))
        (w r y) r := by
      have hp_eq : (0, z + s) + r • ((1, -1) : ℝ × ℝ) = p := by
        ext <;> simp [p, y, ← sub_eq_add_neg]
      rw [← hsecond, ← hp_eq]
      exact TauCeti.hasDerivAt_fderiv_apply_line (hp_eq.symm ▸ hD_at) (1, 1)
    have hev : φ =ᶠ[𝓝 r] fun q ↦ fderiv ℝ U ((0, z + s) + q • (1, -1)) (1, 1) := by
      have hopen : IsOpen ((fun q : ℝ ↦ (q, z + s - q)) ⁻¹' (Ioo 0 T ×ˢ (univ : Set ℝ))) :=
        (isOpen_Ioo.prod isOpen_univ).preimage
          (continuous_id.prodMk (continuous_const.sub continuous_id))
      filter_upwards [hopen.mem_nhds hp] with q hq
      have hq_eq : (0, z + s) + q • ((1, -1) : ℝ × ℝ) = (q, z + s - q) := by
        ext <;> simp [← sub_eq_add_neg]
      simp only [φ, hq_eq, D1, S, U]
      rw [fderivWithin_Ico_eq_fderiv hq]
    exact hline.congr_of_eventuallyEq hev
  have hint : IntervalIntegrable (fun r ↦ w r (z + s - r)) volume 0 s := by
    have hcont : ContinuousOn (fun r ↦ w r (z + s - r)) (Icc 0 s) :=
      hw.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
        fun r hr ↦ ⟨⟨hr.1, hr.2.trans_lt hs.2⟩, mem_univ _⟩
    exact hcont.intervalIntegrable_of_Icc hs.1.le
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs.1.le hφ_cont hφ_deriv hint
  simpa [φ, D1, S, U] using hFTC.symm

/-- **Duhamel representation on `[0, T) × ℝ`.** Every `C²` solution `u` on `[0, T) × ℝ` of the
inhomogeneous one-dimensional wave equation `∂ₜ²u = ∂ₓ²u + w` with continuous source `w` equals
the sum of d'Alembert's formula for its initial data `(u 0, derivWithin (fun s ↦ u s ·) (Ici 0) 0)`
and the Duhamel integral `waveDuhamel w` on `[0, T) × ℝ`. -/
theorem eq_dAlembert_add_waveDuhamel_of_Ico {T : ℝ} {u w : ℝ → ℝ → F}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ))
    (hw : ContinuousOn (uncurry w) (Ico 0 T ×ˢ univ))
    (hwave : ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + w t x)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    u t x =
      dAlembert (u 0) (fun y ↦ derivWithin (fun s ↦ u s y) (Ici 0) 0) t x +
        waveDuhamel w t x := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [dAlembert_time_zero, waveDuhamel_zero_time]
  have hT : 0 < T := ht0.trans ht.2
  set S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  set U := uncurry u
  set D1 := fderivWithin ℝ U S
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hU_diff : DifferentiableOn ℝ U S := hu.differentiableOn (by norm_num)
  have hD1_cont : ContinuousOn D1 S := hu.continuousOn_fderivWithin hS (by norm_num)
  set g : ℝ → F := fun y ↦ derivWithin (fun s ↦ u s y) (Ici 0) 0
  set h : ℝ → F := fun z ↦ D1 (0, z) (1, 1)
  have hcont (v : ℝ × ℝ) : Continuous fun z ↦ D1 (0, z) v := by
    have h0 : ContinuousOn (fun z ↦ D1 (0, z)) univ :=
      hD1_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun z _ ↦ ⟨⟨le_rfl, hT⟩, mem_univ z⟩
    rw [← continuousOn_univ]
    exact h0.clm_apply continuousOn_const
  have hg (z : ℝ) : g z = D1 (0, z) (1, 0) := by
    have h0z : (0, z) ∈ S := ⟨⟨le_rfl, hT⟩, mem_univ z⟩
    have hcomp := (hU_diff (0, z) h0z).hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ)
      ((TauCeti.hasDerivAt_prodMk_left (0 : ℝ) z).hasDerivWithinAt (s := Ico 0 T))
      (fun s hs ↦ show (s, z) ∈ S from ⟨hs, mem_univ z⟩)
    have hmem : Ico 0 T ∈ 𝓝[Ici 0] (0 : ℝ) := by
      rw [← Ici_inter_Iio]
      exact inter_mem_nhdsWithin (Ici 0) (isOpen_Iio.mem_nhds hT)
    exact (hcomp.mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hf' (z : ℝ) : HasDerivAt (u 0) (D1 (0, z) (0, 1)) z := by
    have h0z : (0, z) ∈ S := ⟨⟨le_rfl, hT⟩, mem_univ z⟩
    have hcomp := (hU_diff (0, z) h0z).hasFDerivWithinAt.comp_hasDerivWithinAt z
      ((TauCeti.hasDerivAt_prodMk_right (0 : ℝ) z).hasDerivWithinAt (s := univ))
      (fun y _ ↦ show ((0 : ℝ), y) ∈ S from ⟨⟨le_rfl, hT⟩, mem_univ y⟩)
    change HasDerivWithinAt (u 0) (D1 (0, z) (0, 1)) univ z at hcomp
    exact hasDerivWithinAt_univ.mp hcomp
  have hh : h = fun z ↦ g z + D1 (0, z) (0, 1) := by
    ext z
    rw [hg z, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hψ_cont : ContinuousOn (fun s ↦ u s (x - t + s)) (Icc 0 t) :=
    hu.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id))
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, mem_univ _⟩
  have hψ_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ u r (x - t + r))
        (h (2 * s + (x - t)) + ∫ r in (0 : ℝ)..s, w r (x - t + 2 * s - r)) s := by
    intro s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hp_at : DifferentiableAt ℝ U (s, x - t + s) :=
      (contDiffAt_of_mem_Ioo_prod_univ hu ⟨hsT, mem_univ _⟩).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun r : ℝ ↦ (r, x - t + r)) ((1, 1) : ℝ × ℝ) s :=
      (hasDerivAt_id s).prodMk ((hasDerivAt_id s).const_add (x - t))
    have hd := hp_at.hasFDerivAt.comp_hasDerivAt s hline
    rw [← fderivWithin_Ico_eq_fderiv ⟨hsT, mem_univ _⟩] at hd
    have hsub := fderivWithin_apply_one_one_sub_eq hu hw hwave hsT (x - t + s)
    have hval : D1 (s, x - t + s) (1, 1) =
        h (2 * s + (x - t)) + ∫ r in (0 : ℝ)..s, w r (x - t + 2 * s - r) := by
      have heq : x - t + s + s = 2 * s + (x - t) := by ring
      rw [eq_add_of_sub_eq hsub]
      simp only [h, D1, S, U, heq]
      rw [add_comm]
      congr 1
      refine integral_congr fun r _ ↦ ?_
      ring_nf
    exact hd.congr_deriv hval
  have hint_w : IntervalIntegrable
      (fun s ↦ ∫ r in (0 : ℝ)..s, w r (x - t + 2 * s - r)) volume 0 t := by
    have hw_rect : ContinuousOn (uncurry fun r s ↦ w r (x - t + 2 * s - r))
        (Icc 0 t ×ˢ Icc 0 t) :=
      hw.comp (continuousOn_fst.prodMk
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_snd)).sub
          continuousOn_fst))
        fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, mem_univ _⟩
    have hcont_int : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, w r (x - t + 2 * s - r))
        (Icc 0 t) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hw_rect
        ⟨le_rfl, ht0.le⟩ continuousOn_id (fun _ hs ↦ hs)
    exact hcont_int.intervalIntegrable_of_Icc ht0.le
  have hint_h : IntervalIntegrable (fun s ↦ h (2 * s + (x - t))) volume 0 t :=
    ((hcont (1, 1)).comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 t
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le ht0.le hψ_cont hψ_deriv (hint_h.add hint_w)
  simp only [sub_add_cancel, add_zero] at hFTC
  rw [integral_add hint_h hint_w] at hFTC
  have hsub_u0 : ∫ y in x - t..x + t, D1 (0, y) (0, 1) = u 0 (x + t) - u 0 (x - t) :=
    integral_eq_sub_of_hasDerivAt (fun z _ ↦ hf' z) ((hcont _).intervalIntegrable _ _)
  have hcomp : ∫ s in (0 : ℝ)..t, h (2 * s + (x - t)) =
      (2 : ℝ)⁻¹ • ((∫ y in x - t..x + t, g y) + (u 0 (x + t) - u 0 (x - t))) := by
    rw [integral_comp_mul_add _ two_ne_zero, mul_zero, zero_add,
      show 2 * t + (x - t) = x + t by ring, hh, integral_add ?_ ((hcont _).intervalIntegrable _ _),
      hsub_u0]
    simp only [g, funext hg]
    exact (hcont _).intervalIntegrable _ _
  have hw_rect' : ContinuousOn (uncurry w) (Icc 0 t ×ˢ Icc (x - t) (x + t)) :=
    hw.mono fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, mem_univ _⟩
  have hduh := integral_triangular_duhamel_eq ht0.le hw_rect'
  rw [sub_eq_iff_eq_add.1 hFTC.symm, hcomp, hduh, dAlembert_def]
  module

/-- **Duhamel representation on `[0, T) × ℝ` with full initial derivative.** Specialization of
`eq_dAlembert_add_waveDuhamel_of_Ico` when `s ↦ u s y` is two-sided differentiable at `0`. -/
theorem eq_dAlembert_add_waveDuhamel_of_Ico_deriv {T : ℝ} {u w : ℝ → ℝ → F}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ))
    (hw : ContinuousOn (uncurry w) (Ico 0 T ×ˢ univ))
    (hwave : ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + w t x)
    (hdiff0 : ∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ u s y) 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    u t x = dAlembert (u 0) (fun y ↦ deriv (fun s ↦ u s y) 0) t x + waveDuhamel w t x := by
  have hrep := eq_dAlembert_add_waveDuhamel_of_Ico hu hw hwave ht x
  have hinit : (fun y ↦ derivWithin (fun s ↦ u s y) (Ici 0) 0) =
      fun y ↦ deriv (fun s ↦ u s y) 0 := by
    ext y
    exact (hdiff0 y).derivWithin (uniqueDiffWithinAt_Ici 0)
  rwa [hinit] at hrep

/-- **Global Duhamel representation.** Every `C²` solution `u` on `ℝ × ℝ` of the inhomogeneous
one-dimensional wave equation `∂ₜ²u = ∂ₓ²u + w` with continuous source `w` satisfies
`u t x = dAlembert (u 0) (fun y ↦ deriv (fun s ↦ u s y) 0) t x + waveDuhamel w t x` for all
`t x : ℝ` (including `t < 0`). -/
theorem eq_dAlembert_add_waveDuhamel {u w : ℝ → ℝ → F}
    (hu : ContDiff ℝ 2 (uncurry u)) (hw : Continuous (uncurry w))
    (hwave : ∀ t x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + w t x)
    (t x : ℝ) :
    u t x = dAlembert (u 0) (fun y ↦ deriv (fun s ↦ u s y) 0) t x + waveDuhamel w t x := by
  have hdiff0 : ∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ u s y) 0 := fun y ↦
    (TauCeti.hasDerivAt_slice_left (hu.differentiable (by norm_num) ((0 : ℝ), y))).differentiableAt
  rcases le_total 0 t with ht | ht
  · exact eq_dAlembert_add_waveDuhamel_of_Ico_deriv hu.contDiffOn hw.continuousOn
      (fun s _ y ↦ hwave s y) hdiff0 ⟨ht, lt_add_one t⟩ x
  · set v : ℝ → ℝ → F := fun s y ↦ u (-s) y
    set w' : ℝ → ℝ → F := fun s y ↦ w (-s) y
    have hv : ContDiff ℝ 2 (uncurry v) :=
      hu.comp (contDiff_fst.neg.prodMk contDiff_snd)
    have hw' : Continuous (uncurry w') :=
      hw.comp (continuous_fst.neg.prodMk continuous_snd)
    have hwave' : ∀ s ∈ Ioo 0 (-t + 1), ∀ y : ℝ,
        deriv (fun a ↦ deriv (fun b ↦ v b y) a) s = deriv (deriv (v s)) y + w' s y := by
      intro s _ y
      have hderiv_u : ∀ q : ℝ,
          HasDerivAt (fun b ↦ u b y) (deriv (fun b ↦ u b y) q) q := fun q ↦
        (TauCeti.hasDerivAt_slice_left
          (hu.differentiable (by norm_num) (q, y))).differentiableAt.hasDerivAt
      have hv1 : deriv (fun b ↦ v b y) = fun q ↦ -deriv (fun b ↦ u b y) (-q) := by
        ext q
        have hcomp := (HasDerivAt.scomp q (hderiv_u (-q)) (hasDerivAt_neg q)).congr_deriv
          (neg_one_smul ℝ _)
        exact hcomp.deriv
      have hderiv_u' : Differentiable ℝ (fun q ↦ deriv (fun b ↦ u b y) q) := by
        have h1 : (fun q ↦ deriv (fun b ↦ u b y) q) = fun q ↦ fderiv ℝ (uncurry u) (q, y) (1, 0) :=
          funext fun q ↦ (TauCeti.hasDerivAt_slice_left
            (hu.differentiable (by norm_num) (q, y))).deriv
        rw [h1]
        have hD : Differentiable ℝ (fderiv ℝ (uncurry u)) :=
          (hu.fderiv_right (m := 1) one_add_one_eq_two.le).differentiable one_ne_zero
        exact fun q ↦ ((hD (q, y)).comp q
          (TauCeti.hasDerivAt_prodMk_left q y).differentiableAt).clm_apply
            (differentiableAt_const (1, 0))
      have hv2 : deriv (fun a ↦ deriv (fun b ↦ v b y) a) s =
          deriv (fun a ↦ deriv (fun b ↦ u b y) a) (-s) := by
        rw [hv1]
        have hcomp : HasDerivAt (fun q ↦ -deriv (fun b ↦ u b y) (-q))
            (deriv (fun q ↦ deriv (fun b ↦ u b y) q) (-s)) s :=
          ((HasDerivAt.scomp s (hderiv_u' (-s)).hasDerivAt
            (hasDerivAt_neg s)).neg).congr_deriv (by rw [neg_one_smul, neg_neg])
        exact hcomp.deriv
      rw [hv2, hwave (-s) y]
    have hdiff0' : ∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ v s y) 0 := fun y ↦
      (TauCeti.hasDerivAt_slice_left
        (hv.differentiable (by norm_num) ((0 : ℝ), y))).differentiableAt
    have hrep := eq_dAlembert_add_waveDuhamel_of_Ico_deriv hv.contDiffOn hw'.continuousOn hwave'
      hdiff0' ⟨neg_nonneg.mpr ht, lt_add_one (-t)⟩ x
    have hv_init : (fun y ↦ deriv (fun s ↦ v s y) 0) = -fun y ↦ deriv (fun s ↦ u s y) 0 := by
      ext y
      have h0 : HasDerivAt (fun s ↦ u s y) (deriv (fun s ↦ u s y) 0) (-0) := by
        simpa only [neg_zero] using (hdiff0 y).hasDerivAt
      have hd := (HasDerivAt.scomp (0 : ℝ) h0 (hasDerivAt_neg (0 : ℝ))).congr_deriv
        (neg_one_smul ℝ _)
      simpa [v, Function.comp_def] using hd.deriv
    have hneg_w : waveDuhamel w' (-t) x = waveDuhamel w t x := by
      rw [waveDuhamel_neg_time]
      simp [w']
    have hv0 : v 0 = u 0 := by
      ext y
      simp [v]
    rw [hv0, hv_init, dAlembert_neg_time, hneg_w] at hrep
    simpa [v] using hrep

end Representation

/-! ### Active non-vacuity witness -/

section Witness

/-- **Active polynomial witness.** Applying `eq_dAlembert_add_waveDuhamel` to the quadratic
time-pure profile `u t x := (1 / 2 : ℝ) * t ^ 2` with unit source `w t x := 1` verifies all
representation hypotheses and recovers `(1 / 2 : ℝ) * t ^ 2 = 0 + waveDuhamel (fun _ _ ↦ 1) t x`
for every `t x : ℝ` (covering both positive and negative times). -/
theorem waveDuhamel_poly_witness (t x : ℝ) :
    (1 / 2 : ℝ) * t ^ 2 = 0 + waveDuhamel (fun _ _ ↦ (1 : ℝ)) t x := by
  let u : ℝ → ℝ → ℝ := fun s _ ↦ (1 / 2 : ℝ) * s ^ 2
  let w : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hu : ContDiff ℝ 2 (uncurry u) := by
    change ContDiff ℝ 2 fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2
    exact contDiff_const.mul (contDiff_fst.pow 2)
  have hw : Continuous (uncurry w) := continuous_const
  have hwave : ∀ s y : ℝ,
      deriv (fun a ↦ deriv (fun b ↦ u b y) a) s = deriv (deriv (u s)) y + w s y := by
    intro s y
    have h1 : (fun b ↦ u b y) = fun b : ℝ ↦ (1 / 2 : ℝ) * b ^ 2 := rfl
    have hderiv1 : deriv (fun b ↦ u b y) = fun a : ℝ ↦ a := by
      ext a
      simp [h1]
    have hderiv2 : deriv (fun a ↦ deriv (fun b ↦ u b y) a) s = 1 := by
      rw [hderiv1]
      exact (hasDerivAt_id s).deriv
    have hx : deriv (deriv (u s)) y = 0 := by
      have hx1 : deriv (u s) = 0 := by
        ext z
        simp [u]
      rw [hx1]
      simp
    rw [hderiv2, hx]
    norm_num [w]
  have hrep := eq_dAlembert_add_waveDuhamel hu hw hwave t x
  have hu0 : u 0 = 0 := by
    ext y
    simp [u]
  have hg0 : (fun y ↦ deriv (fun s ↦ u s y) 0) = 0 := by
    ext y
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ))
    exact hd.deriv
  rw [hu0, hg0, dAlembert_zero_right] at hrep
  simpa [u, w] using hrep

end Witness

end PDE

end TauCeti
