/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NaturalGradient.EuclideanSobolevDuality
public import PaperLib.Optimization.NaturalGradient.FenchelMirror
public import PaperLib.Optimization.NaturalGradient.PeriodicSobolevDuality

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sobolev Mirror Duality, Bessel Potential Mirror Maps, and Low-Pass Spectral Filtering

This module connects the general Fenchel–Legendre mirror descent framework
(`PaperLib.Optimization.NaturalGradient.FenchelMirror`) with the real-order periodic Sobolev
spaces `UnitAddTorus.PeriodicRealSobolev d L s` ($\mathbb{T}^d$) and whole-space Sobolev spaces
`Optimization.RealAngularSobolev E s` ($\mathbb{R}^d$), and establishes the analytical low-pass
spectral filter properties of the Bessel inverse multiplier `(1 + |\omega|^2)^{-s}`.

## Main declarations

- `Optimization.besselLowPassFilter`, `Optimization.besselLowPassFilter_strictAntiOn`,
  `Optimization.tendsto_besselLowPassFilter_atTop`,
  `Optimization.tendsto_besselLowPassFilter_nhds_zero`:
  low-pass filter properties of `r ↦ (1 + r ^ 2) ^ (-s)` (`0 < s`): unit gain `1` at `r = 0`,
  strict monotone decay for `0 ≤ r`, limit `0` as `r → +∞`, and limit `1` as `r → 0`.
- `UnitAddTorus.periodicSobolevPotential`, `UnitAddTorus.hasFDerivAt_periodicSobolevPotential`,
  `UnitAddTorus.strictConvexOn_periodicSobolevPotential`,
  `UnitAddTorus.realBilinFenchelConjugate_periodicSobolevPotential`,
  `UnitAddTorus.hasFDerivAt_realBilinFenchelConjugate_periodicSobolevPotential`,
  `UnitAddTorus.periodicSobolevMirrorStep_eq`,
  `UnitAddTorus.periodicSobolevMirrorStep_complexCoeff`,
  `UnitAddTorus.periodicSobolevMirrorTrajectory_succ`:
  periodic Sobolev potential `Φ(u) = (1 / 2) ‖u‖_{H^s}^2`, Fréchet derivative `(I - Δ)^s u`,
  Fenchel conjugate `Φ*(y) = (1 / 2) ‖y‖_{H^{-s}}^2`, inverse mirror map `(I - Δ)^{-s} y`, and
  two-step Sobolev mirror descent equivalence on $\mathbb{T}^d$.
- `Optimization.RealAngularSobolev.angularSobolevPotential`,
  `Optimization.RealAngularSobolev.hasFDerivAt_angularSobolevPotential`,
  `Optimization.RealAngularSobolev.strictConvexOn_angularSobolevPotential`,
  `Optimization.RealAngularSobolev.realBilinFenchelConjugate_angularSobolevPotential`,
  `Optimization.RealAngularSobolev.hasFDerivAt_realBilinFenchelConjugate_angularSobolevPotential`,
  `Optimization.RealAngularSobolev.angularSobolevMirrorStep_eq`,
  `Optimization.RealAngularSobolev.angularSobolevMirrorStep_fourier_ae`,
  `Optimization.RealAngularSobolev.angularSobolevMirrorTrajectory_succ`:
  whole-space Sobolev potential, Fenchel conjugate, inverse mirror map, and Fourier-division
  equivalence on $E$.

## References

* Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*,
  arXiv:2607.01634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate InnerProductSpace NNReal Real

namespace Optimization

section LowPassFilter

/-- Radial Bessel inverse spectral filter `r ↦ (1 + r ^ 2) ^ (-s)` for radial frequency `r : ℝ`
and Sobolev order `s : ℝ`. -/
def besselLowPassFilter (s r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-s)

/-- Definitional unfolding of `besselLowPassFilter`. -/
theorem besselLowPassFilter_def (s r : ℝ) :
    besselLowPassFilter s r = (1 + r ^ 2) ^ (-s) :=
  rfl

@[simp]
theorem besselLowPassFilter_neg (s r : ℝ) :
    besselLowPassFilter s (-r) = besselLowPassFilter s r := by
  simp [besselLowPassFilter_def]

@[simp]
theorem besselLowPassFilter_zero (s : ℝ) :
    besselLowPassFilter s 0 = 1 := by
  simp [besselLowPassFilter_def]

@[simp]
theorem besselLowPassFilter_zero_order (r : ℝ) :
    besselLowPassFilter 0 r = 1 := by
  simp [besselLowPassFilter_def]

/-- Strict positivity `0 < (1 + r ^ 2) ^ (-s)` for every frequency `r` and order `s`. -/
theorem besselLowPassFilter_pos (s r : ℝ) :
    0 < besselLowPassFilter s r :=
  Real.rpow_pos_of_pos (by positivity) (-s)

/-- Non-amplifying bound `(1 + r ^ 2) ^ (-s) ≤ 1` for nonnegative Sobolev order `0 ≤ s`. -/
theorem besselLowPassFilter_le_one {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    besselLowPassFilter s r ≤ 1 := by
  rw [besselLowPassFilter_def]
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg r]) (neg_nonpos.mpr hs)

/-- Strict high-frequency damping `< 1` at every nonzero frequency `r ≠ 0` when `0 < s`. -/
theorem besselLowPassFilter_lt_one {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : r ≠ 0) :
    besselLowPassFilter s r < 1 := by
  rw [besselLowPassFilter_def]
  simpa only [Real.one_rpow] using
    Real.rpow_lt_rpow_of_neg zero_lt_one (by linarith [sq_pos_of_ne_zero hr]) (neg_neg_of_pos hs)

/-- Strict monotone decay of `besselLowPassFilter s` on `[0, ∞)` when `0 < s`: as frequency
magnitude `r` increases (`0 ≤ r₁ < r₂`), high-frequency modes are strictly more strongly damped. -/
theorem besselLowPassFilter_strictAntiOn {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (besselLowPassFilter s) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [besselLowPassFilter_def, besselLowPassFilter_def]
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hr₁, Set.mem_Ici.mp hr₂]
  exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (neg_neg_of_pos hs)

/-- High-frequency asymptotic vanishing: `(1 + r ^ 2) ^ (-s) → 0` as `r → +∞` when `0 < s`. -/
theorem tendsto_besselLowPassFilter_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (besselLowPassFilter s) atTop (𝓝 0) := by
  have hbase : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
  exact (tendsto_rpow_neg_atTop hs).comp hbase

/-- Low-frequency preservation limit: `(1 + r ^ 2) ^ (-s) → 1` as `r → 0` for all `s : ℝ`. -/
theorem tendsto_besselLowPassFilter_nhds_zero (s : ℝ) :
    Tendsto (besselLowPassFilter s) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous (besselLowPassFilter s) := by
    rw [funext (besselLowPassFilter_def s)]
    exact Continuous.rpow_const (by fun_prop) fun r ↦ Or.inl (by positivity)
  simpa using hcont.tendsto 0

end LowPassFilter

private lemma strictConvexOn_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    StrictConvexOn ℝ Set.univ (fun u : H ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hinner : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  have hsq : ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
    rw [hinner, hsub]
    calc
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2
          = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 -
              a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by ring
      _ = a * 1 * ‖u‖ ^ 2 + b * 1 * ‖v‖ ^ 2 -
              a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by rw [hab]
      _ = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 -
              a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by ring
  have hpos : 0 < a * b * ‖u - v‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr huv))
  simp only [smul_eq_mul]
  rw [hsq]
  linarith

end Optimization

namespace UnitAddTorus

section PeriodicSobolevMirror

variable (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]

/-- Periodic Sobolev distance-generating potential on `PeriodicRealSobolev d L s`:
`Φ_s(u) = (1 / 2) ⟨u, (I - Δ)^s u⟩_{H^s × H^{-s}} = (1 / 2) ‖u‖_{H^s}²`. -/
def periodicSobolevPotential (s : ℝ) (u : PeriodicRealSobolev d L s) : ℝ :=
  Optimization.quadraticPairingPotential (periodicRealDualPairing d L s)
    (periodicBesselDualEquiv d L s) u

variable {d L}

/-- Definitional unfolding of `periodicSobolevPotential`. -/
theorem periodicSobolevPotential_def (s : ℝ) (u : PeriodicRealSobolev d L s) :
    periodicSobolevPotential d L s u =
      Optimization.quadraticPairingPotential (periodicRealDualPairing d L s)
        (periodicBesselDualEquiv d L s) u :=
  rfl

/-- Unfolding `periodicSobolevPotential` as `(1 / 2) * ‖u‖ ^ 2`. -/
theorem periodicSobolevPotential_eq_half_norm_sq (s : ℝ) (u : PeriodicRealSobolev d L s) :
    periodicSobolevPotential d L s u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [periodicSobolevPotential, Optimization.quadraticPairingPotential_def,
    periodicRealDualPairing_besselDualEquiv_self]

/-- Fourier cosine/sine series representation of `periodicSobolevPotential`:
`Φ_s(u) = (1 / 2) ∑'_k L^d (1 + |ω_k|^2)^s (c_k(u)^2 + s_k(u)^2)`. -/
theorem periodicSobolevPotential_eq_tsum (s : ℝ) (u : PeriodicRealSobolev d L s) :
    periodicSobolevPotential d L s u =
      (1 / 2 : ℝ) * ∑' k : Fin d → ℤ,
        L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  rw [periodicSobolevPotential_eq_half_norm_sq, PeriodicRealSobolev.norm_sq_eq_tsum,
    ← tsum_mul_left]
  refine congr_arg _ (tsum_congr fun k ↦ ?_)
  ring

/-- Complex Fourier coefficient series representation of `periodicSobolevPotential`:
`Φ_s(u) = (1 / 2) ∑'_k L^d (1 + |ω_k|^2)^s ‖û_k‖^2`. -/
theorem periodicSobolevPotential_eq_tsum_complex (s : ℝ) (u : PeriodicRealSobolev d L s) :
    periodicSobolevPotential d L s u =
      (1 / 2 : ℝ) * ∑' k : Fin d → ℤ,
        L ^ d * (1 + periodicFreqSq L k) ^ s * ‖u.complexCoeff k‖ ^ 2 := by
  rw [periodicSobolevPotential_eq_half_norm_sq, PeriodicRealSobolev.norm_sq_eq_tsum_complexCoeff,
    ← tsum_mul_left]
  refine congr_arg _ (tsum_congr fun k ↦ ?_)
  ring

/-- Exact Fréchet derivative of `periodicSobolevPotential d L s` at `u`:
`DΦ_s(u) = (periodicRealDualPairing d L s).flip ((I - Δ)^s u)`. -/
theorem hasFDerivAt_periodicSobolevPotential (s : ℝ) (u : PeriodicRealSobolev d L s) :
    HasFDerivAt (periodicSobolevPotential d L s)
      ((periodicRealDualPairing d L s).flip (periodicBesselDualEquiv d L s u)) u :=
  Optimization.hasFDerivAt_quadraticPairingPotential
    (periodicRealDualPairing_besselDualEquiv_symm s) u

/-- Convexity of `periodicSobolevPotential d L s` on `PeriodicRealSobolev d L s`. -/
theorem convexOn_periodicSobolevPotential (s : ℝ) :
    ConvexOn ℝ Set.univ (periodicSobolevPotential d L s) :=
  Optimization.convexOn_quadraticPairingPotential
    (periodicRealDualPairing_besselDualEquiv_symm s)
    (fun u ↦ by rw [periodicRealDualPairing_besselDualEquiv_self]; exact sq_nonneg _)

/-- Strict convexity of `periodicSobolevPotential d L s` on `PeriodicRealSobolev d L s`. -/
theorem strictConvexOn_periodicSobolevPotential (s : ℝ) :
    StrictConvexOn ℝ Set.univ (periodicSobolevPotential d L s) := by
  have hfun : periodicSobolevPotential d L s =
      fun u : PeriodicRealSobolev d L s ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
    funext (periodicSobolevPotential_eq_half_norm_sq s)
  rw [hfun]
  exact Optimization.strictConvexOn_half_norm_sq

/-- Closed-form extended-real Fenchel conjugate of `periodicSobolevPotential d L s`:
`Φ_s*(y) = (1 / 2) ‖y‖_{H^{-s}}^2`. -/
theorem bilinFenchelConjugate_periodicSobolevPotential (s : ℝ)
    (y : PeriodicRealSobolev d L (-s)) :
    Optimization.bilinFenchelConjugate (periodicRealDualPairing d L s)
        (periodicSobolevPotential d L s) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have hpot : periodicSobolevPotential d L s =
      Optimization.quadraticPairingPotential (periodicRealDualPairing d L s)
        (periodicBesselDualEquiv d L s) :=
    funext fun _ ↦ rfl
  rw [hpot,
    Optimization.bilinFenchelConjugate_quadraticPairingPotential
      (periodicRealDualPairing_besselDualEquiv_symm s)
      (fun u ↦ by rw [periodicRealDualPairing_besselDualEquiv_self]; exact sq_nonneg _) y]
  have hpair : periodicRealDualPairing d L s ((periodicBesselDualEquiv d L s).symm y) y =
      ‖y‖ ^ 2 := by
    have hy : y = periodicBesselDualEquiv d L s ((periodicBesselDualEquiv d L s).symm y) :=
      ((periodicBesselDualEquiv d L s).apply_symm_apply y).symm
    have hnorm : ‖(periodicBesselDualEquiv d L s).symm y‖ = ‖y‖ := by
      have h1 : (periodicBesselDualEquiv d L s).symm y =
          (periodicBesselEquiv d L s s).symm (y.copy (by ring : -s = s - 2 * s)) := rfl
      rw [h1, (periodicBesselEquiv d L s s).symm.norm_map, PeriodicRealSobolev.norm_copy]
    nth_rw 2 [hy]
    rw [periodicRealDualPairing_besselDualEquiv_self, hnorm]
  rw [hpair]

/-- Closed-form real-valued Fenchel conjugate of `periodicSobolevPotential d L s`:
`Φ_s*(y) = (1 / 2) ‖y‖_{H^{-s}}^2`. -/
theorem realBilinFenchelConjugate_periodicSobolevPotential (s : ℝ)
    (y : PeriodicRealSobolev d L (-s)) :
    Optimization.realBilinFenchelConjugate (periodicRealDualPairing d L s)
        (periodicSobolevPotential d L s) y =
      (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [Optimization.realBilinFenchelConjugate_def,
    bilinFenchelConjugate_periodicSobolevPotential s y, EReal.toReal_coe]

/-- Series formula for the Fenchel conjugate
`Φ_s*(y) = (1 / 2) ∑'_k L^d (1 + |ω_k|^2)^{-s} |ŷ_k|^2` on `PeriodicRealSobolev d L (-s)`. -/
theorem realBilinFenchelConjugate_periodicSobolevPotential_eq_tsum (s : ℝ)
    (y : PeriodicRealSobolev d L (-s)) :
    Optimization.realBilinFenchelConjugate (periodicRealDualPairing d L s)
        (periodicSobolevPotential d L s) y =
      (1 / 2 : ℝ) * ∑' k : Fin d → ℤ,
        L ^ d * (1 + periodicFreqSq L k) ^ (-s) * (y.cosCoeff k ^ 2 + y.sinCoeff k ^ 2) := by
  rw [realBilinFenchelConjugate_periodicSobolevPotential s y, PeriodicRealSobolev.norm_sq_eq_tsum,
    ← tsum_mul_left]
  refine congr_arg _ (tsum_congr fun k ↦ ?_)
  ring

/-- Exact Fréchet derivative of the Fenchel conjugate `Φ_s*` at `y ∈ H^{-s}`:
`DΦ_s*(y) = periodicRealDualPairing d L s ((I - Δ)^{-s} y)` (inverse mirror map `(I - Δ)^{-s}`). -/
theorem hasFDerivAt_realBilinFenchelConjugate_periodicSobolevPotential (s : ℝ)
    (y : PeriodicRealSobolev d L (-s)) :
    HasFDerivAt
      (Optimization.realBilinFenchelConjugate (periodicRealDualPairing d L s)
        (periodicSobolevPotential d L s))
      (periodicRealDualPairing d L s ((periodicBesselDualEquiv d L s).symm y)) y :=
  Optimization.hasFDerivAt_realBilinFenchelConjugate_quadraticPairingPotential
    (periodicRealDualPairing_besselDualEquiv_symm s)
    (fun u ↦ by rw [periodicRealDualPairing_besselDualEquiv_self]; exact sq_nonneg _) y

/-- Equivalence between two-step periodic Sobolev Mirror Descent and preconditioned gradient descent
`u - α • (I - Δ)^{-s} g`. -/
theorem periodicSobolevMirrorStep_eq (s α : ℝ)
    (u : PeriodicRealSobolev d L s) (g : PeriodicRealSobolev d L (-s)) :
    Optimization.mirrorDescentStep (periodicBesselDualEquiv d L s)
        (periodicBesselDualEquiv d L s).symm α u g =
      u - α • (periodicBesselDualEquiv d L s).symm g :=
  Optimization.mirrorDescentStep_quadraticPairing_eq (periodicBesselDualEquiv d L s) α u g

/-- Complex Fourier-mode decomposition of the periodic Sobolev Mirror Descent update:
1. Dual update: `y_{t+1} = (I - Δ)^s u_t - α g_t` has mode `(1 + |ω_k|^2)^s û_k - α ĝ_k`.
2. Inverse mirror map: `u_{t+1} = (I - Δ)^{-s} y_{t+1}` divides by `(1 + |ω_k|^2)^s`.
3. Primal equivalence: `û_{t+1, k} = û_{t, k} - α ĝ_{t, k} / (1 + |ω_k|^2)^s`. -/
theorem periodicSobolevMirrorStep_complexCoeff (s α : ℝ)
    (u : PeriodicRealSobolev d L s) (g : PeriodicRealSobolev d L (-s)) (k : Fin d → ℤ) :
    let yNext := periodicBesselDualEquiv d L s u - α • g
    let uNext := Optimization.mirrorDescentStep (periodicBesselDualEquiv d L s)
      (periodicBesselDualEquiv d L s).symm α u g
    yNext.complexCoeff k =
        (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * u.complexCoeff k - α * g.complexCoeff k ∧
      uNext.complexCoeff k =
        yNext.complexCoeff k / (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) ∧
      uNext.complexCoeff k =
        u.complexCoeff k - α * g.complexCoeff k / (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) := by
  intro yNext uNext
  have hpos : (0 : ℝ) < 1 + periodicFreqSq L k :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  have hne : (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (one_add_periodicFreqSq_rpow_pos L s k).ne'
  have hy_cos : yNext.cosCoeff k =
      (1 + periodicFreqSq L k) ^ s * u.cosCoeff k - α * g.cosCoeff k := by
    simp [yNext]
  have hy_sin : yNext.sinCoeff k =
      (1 + periodicFreqSq L k) ^ s * u.sinCoeff k - α * g.sinCoeff k := by
    simp [yNext]
  have hy_c : yNext.complexCoeff k =
      (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * u.complexCoeff k - α * g.complexCoeff k := by
    simp only [PeriodicRealSobolev.complexCoeff_def, hy_cos, hy_sin, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  have hu_def : uNext = (periodicBesselDualEquiv d L s).symm yNext := rfl
  have hu_c : uNext.complexCoeff k =
      yNext.complexCoeff k / (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) := by
    rw [hu_def]
    have hcos : ((periodicBesselDualEquiv d L s).symm yNext).cosCoeff k =
        (1 + periodicFreqSq L k) ^ (-s) * yNext.cosCoeff k :=
      periodicBesselDualEquiv_symm_cosCoeff s yNext k
    have hsin : ((periodicBesselDualEquiv d L s).symm yNext).sinCoeff k =
        (1 + periodicFreqSq L k) ^ (-s) * yNext.sinCoeff k :=
      periodicBesselDualEquiv_symm_sinCoeff s yNext k
    simp only [PeriodicRealSobolev.complexCoeff_def, hcos, hsin, Real.rpow_neg hpos.le,
      Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  refine ⟨hy_c, hu_c, ?_⟩
  rw [hu_c, hy_c]
  field_simp [hne]

/-- Recursive trajectory step identity for periodic Sobolev Mirror Descent:
`u_{t+1} = u_t - α • (I - Δ)^{-s} (gradJ u_t)`. -/
theorem periodicSobolevMirrorTrajectory_succ (s α : ℝ)
    (gradJ : PeriodicRealSobolev d L s → PeriodicRealSobolev d L (-s))
    (u₀ : PeriodicRealSobolev d L s) (t : ℕ) :
    Optimization.mirrorDescentTrajectory (periodicBesselDualEquiv d L s)
        (periodicBesselDualEquiv d L s).symm α gradJ u₀ (t + 1) =
      Optimization.mirrorDescentTrajectory (periodicBesselDualEquiv d L s)
          (periodicBesselDualEquiv d L s).symm α gradJ u₀ t -
        α • (periodicBesselDualEquiv d L s).symm
          (gradJ (Optimization.mirrorDescentTrajectory (periodicBesselDualEquiv d L s)
            (periodicBesselDualEquiv d L s).symm α gradJ u₀ t)) :=
  periodicSobolevMirrorStep_eq s α _ _

/-- Variational Bregman optimality of the periodic Sobolev Mirror Descent update. -/
theorem isMinOn_periodicSobolevBregmanProx (s α : ℝ)
    (u : PeriodicRealSobolev d L s) (g : PeriodicRealSobolev d L (-s)) :
    IsMinOn
      (fun z : PeriodicRealSobolev d L s ↦
        α * periodicRealDualPairing d L s (z - u) g +
          Optimization.bregmanDiv (periodicRealDualPairing d L s)
            (periodicSobolevPotential d L s) (periodicBesselDualEquiv d L s) z u)
      Set.univ
      (Optimization.mirrorDescentStep (periodicBesselDualEquiv d L s)
        (periodicBesselDualEquiv d L s).symm α u g) :=
  Optimization.isMinOn_bregmanProx_of_hasFDerivAt
    (convexOn_periodicSobolevPotential s)
    (hasFDerivAt_periodicSobolevPotential s)
    (periodicBesselDualEquiv d L s).apply_symm_apply
    α u g

/-- $L^2_{\mathrm{per}}$ non-amplifying contraction of `(I - Δ)^{-s}` for `0 ≤ s`. -/
theorem norm_periodicBesselInv_toLower_le {s : ℝ} (hs : 0 ≤ s)
    (g : PeriodicRealSobolev d L 0) :
    ‖PeriodicRealSobolev.toLower (by linarith : 0 ≤ 2 * s)
        ((periodicBesselEquiv d L (2 * s) s).symm (g.copy (by ring)))‖ ≤ ‖g‖ := by
  set u := (periodicBesselEquiv d L (2 * s) s).symm (g.copy (by ring))
  set uL2 := PeriodicRealSobolev.toLower (by linarith : 0 ≤ 2 * s) u
  have hsq : ‖uL2‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicRealSobolev.hasSum_norm_sq uL2)
      (PeriodicRealSobolev.hasSum_norm_sq g)
    have hu_cos : u.cosCoeff k = (1 + periodicFreqSq L k) ^ (-s) * g.cosCoeff k := by
      simp [u]
    have hu_sin : u.sinCoeff k = (1 + periodicFreqSq L k) ^ (-s) * g.sinCoeff k := by
      simp [u]
    have hcos : uL2.cosCoeff k = (1 + periodicFreqSq L k) ^ (-s) * g.cosCoeff k := by
      rw [PeriodicRealSobolev.toLower_cosCoeff, hu_cos]
    have hsin : uL2.sinCoeff k = (1 + periodicFreqSq L k) ^ (-s) * g.sinCoeff k := by
      rw [PeriodicRealSobolev.toLower_sinCoeff, hu_sin]
    rw [Real.rpow_zero, mul_one, hcos, hsin]
    have hpos : 0 < 1 + periodicFreqSq L k :=
      lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
    have hle1 : (1 + periodicFreqSq L k) ^ (-s) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one
          (one_le_one_add_periodicFreqSq L k) (neg_nonpos.mpr hs)
    have hsq1 : ((1 + periodicFreqSq L k) ^ (-s)) ^ 2 ≤ 1 := by
      nlinarith [Real.rpow_nonneg hpos.le (-s), hle1]
    have hmain : L ^ d * (((1 + periodicFreqSq L k) ^ (-s) * g.cosCoeff k) ^ 2 +
        ((1 + periodicFreqSq L k) ^ (-s) * g.sinCoeff k) ^ 2) =
        ((1 + periodicFreqSq L k) ^ (-s)) ^ 2 *
          (L ^ d * (g.cosCoeff k ^ 2 + g.sinCoeff k ^ 2)) := by ring
    rw [hmain]
    exact mul_le_of_le_one_left
      (mul_nonneg (pow_nonneg hL.out.le d) (by positivity)) hsq1
  exact (sq_le_sq₀ (norm_nonneg uL2) (norm_nonneg g)).mp hsq

end PeriodicSobolevMirror

end UnitAddTorus

namespace Optimization

namespace RealAngularSobolev

section EuclideanSobolevMirror

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Whole-space Sobolev distance-generating potential on `RealAngularSobolev E s`:
`Φ_s(u) = (1 / 2) ⟨u, (I - Δ)^s u⟩_{H^s × H^{-s}} = (1 / 2) ‖u‖_{H^s}²`. -/
def angularSobolevPotential (s : ℝ) (u : RealAngularSobolev E s) : ℝ :=
  quadraticPairingPotential (angularDualPairing E s) (angularBesselDualEquiv E s) u

variable {E}

/-- Definitional unfolding of `angularSobolevPotential`. -/
theorem angularSobolevPotential_def (s : ℝ) (u : RealAngularSobolev E s) :
    angularSobolevPotential E s u =
      quadraticPairingPotential (angularDualPairing E s) (angularBesselDualEquiv E s) u :=
  rfl

/-- Unfolding `angularSobolevPotential` as `(1 / 2) * ‖u‖ ^ 2`. -/
theorem angularSobolevPotential_eq_half_norm_sq (s : ℝ) (u : RealAngularSobolev E s) :
    angularSobolevPotential E s u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [angularSobolevPotential, quadraticPairingPotential_def,
    angularDualPairing_besselDualEquiv_self]

/-- Fourier integral representation of `angularSobolevPotential`:
`Φ_s(u) = (1 / 2) ∫ ξ, (1 + ‖ξ‖²)^s ‖û(ξ)‖²`. -/
theorem angularSobolevPotential_eq_integral (s : ℝ) (u : RealAngularSobolev E s) :
    angularSobolevPotential E s u =
      (1 / 2 : ℝ) * ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2 := by
  rw [angularSobolevPotential_eq_half_norm_sq, u.integral_weighted_norm_sq_fourier]

/-- Exact Fréchet derivative of `angularSobolevPotential E s` at `u`:
`DΦ_s(u) = (angularDualPairing E s).flip ((I - Δ)^s u)`. -/
theorem hasFDerivAt_angularSobolevPotential (s : ℝ) (u : RealAngularSobolev E s) :
    HasFDerivAt (angularSobolevPotential E s)
      ((angularDualPairing E s).flip (angularBesselDualEquiv E s u)) u :=
  hasFDerivAt_quadraticPairingPotential (angularDualPairing_besselDualEquiv_symm s) u

/-- Convexity of `angularSobolevPotential E s` on `RealAngularSobolev E s`. -/
theorem convexOn_angularSobolevPotential (s : ℝ) :
    ConvexOn ℝ Set.univ (angularSobolevPotential E s) :=
  convexOn_quadraticPairingPotential
    (angularDualPairing_besselDualEquiv_symm s)
    (fun u ↦ by rw [angularDualPairing_besselDualEquiv_self]; exact sq_nonneg _)

/-- Strict convexity of `angularSobolevPotential E s` on `RealAngularSobolev E s`. -/
theorem strictConvexOn_angularSobolevPotential (s : ℝ) :
    StrictConvexOn ℝ Set.univ (angularSobolevPotential E s) := by
  have hfun : angularSobolevPotential E s =
      fun u : RealAngularSobolev E s ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
    funext (angularSobolevPotential_eq_half_norm_sq s)
  rw [hfun]
  exact strictConvexOn_half_norm_sq

/-- Closed-form extended-real Fenchel conjugate of `angularSobolevPotential E s`:
`Φ_s*(y) = (1 / 2) ‖y‖_{H^{-s}}^2`. -/
theorem bilinFenchelConjugate_angularSobolevPotential (s : ℝ)
    (y : RealAngularSobolev E (-s)) :
    bilinFenchelConjugate (angularDualPairing E s) (angularSobolevPotential E s) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have hpot : angularSobolevPotential E s =
      quadraticPairingPotential (angularDualPairing E s) (angularBesselDualEquiv E s) :=
    funext fun _ ↦ rfl
  rw [hpot,
    bilinFenchelConjugate_quadraticPairingPotential
      (angularDualPairing_besselDualEquiv_symm s)
      (fun u ↦ by rw [angularDualPairing_besselDualEquiv_self]; exact sq_nonneg _) y]
  have hpair : angularDualPairing E s ((angularBesselDualEquiv E s).symm y) y = ‖y‖ ^ 2 := by
    have hy : y = angularBesselDualEquiv E s ((angularBesselDualEquiv E s).symm y) :=
      ((angularBesselDualEquiv E s).apply_symm_apply y).symm
    have hnorm : ‖(angularBesselDualEquiv E s).symm y‖ = ‖y‖ := by
      have h1 : (angularBesselDualEquiv E s).symm y =
          (angularBesselEquiv E s s).symm (y.copy (by ring : -s = s - 2 * s)) := rfl
      rw [h1, (angularBesselEquiv E s s).symm.norm_map, norm_copy]
    nth_rw 2 [hy]
    rw [angularDualPairing_besselDualEquiv_self, hnorm]
  rw [hpair]

/-- Closed-form real-valued Fenchel conjugate of `angularSobolevPotential E s`:
`Φ_s*(y) = (1 / 2) ‖y‖_{H^{-s}}^2`. -/
theorem realBilinFenchelConjugate_angularSobolevPotential (s : ℝ)
    (y : RealAngularSobolev E (-s)) :
    realBilinFenchelConjugate (angularDualPairing E s) (angularSobolevPotential E s) y =
      (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [realBilinFenchelConjugate_def,
    bilinFenchelConjugate_angularSobolevPotential s y, EReal.toReal_coe]

/-- Fourier integral formula for `Φ_s*(y) = (1 / 2) ∫ ξ, (1 + ‖ξ‖²)^{-s} ‖ŷ(ξ)‖²`. -/
theorem realBilinFenchelConjugate_angularSobolevPotential_eq_integral (s : ℝ)
    (y : RealAngularSobolev E (-s)) :
    realBilinFenchelConjugate (angularDualPairing E s) (angularSobolevPotential E s) y =
      (1 / 2 : ℝ) * ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-s) * ‖y.fourier ξ‖ ^ 2 := by
  rw [realBilinFenchelConjugate_angularSobolevPotential s y, y.integral_weighted_norm_sq_fourier]

/-- Exact Fréchet derivative of the Fenchel conjugate `Φ_s*` at `y ∈ H^{-s}(E)`:
`DΦ_s*(y) = angularDualPairing E s ((I - Δ)^{-s} y)`. -/
theorem hasFDerivAt_realBilinFenchelConjugate_angularSobolevPotential (s : ℝ)
    (y : RealAngularSobolev E (-s)) :
    HasFDerivAt
      (realBilinFenchelConjugate (angularDualPairing E s) (angularSobolevPotential E s))
      (angularDualPairing E s ((angularBesselDualEquiv E s).symm y)) y :=
  hasFDerivAt_realBilinFenchelConjugate_quadraticPairingPotential
    (angularDualPairing_besselDualEquiv_symm s)
    (fun u ↦ by rw [angularDualPairing_besselDualEquiv_self]; exact sq_nonneg _) y

/-- Equivalence between two-step whole-space Sobolev Mirror Descent and preconditioned gradient
descent `u - α • (I - Δ)^{-s} g`. -/
theorem angularSobolevMirrorStep_eq (s α : ℝ)
    (u : RealAngularSobolev E s) (g : RealAngularSobolev E (-s)) :
    mirrorDescentStep (angularBesselDualEquiv E s) (angularBesselDualEquiv E s).symm α u g =
      u - α • (angularBesselDualEquiv E s).symm g :=
  mirrorDescentStep_quadraticPairing_eq (angularBesselDualEquiv E s) α u g

/-- Almost-everywhere Fourier representation of the whole-space Sobolev Mirror Descent step:
1. Inverse mirror map action: `û_{t+1}(ξ) = (1 + ‖ξ‖²)^{-s} ŷ_{t+1}(ξ)` where
   `y_{t+1} = (I - Δ)^s u_t - α g_t`.
2. Preconditioned division identity: `û_{t+1}(ξ) = û_t(ξ) - α (ĝ_t(ξ) / (1 + ‖ξ‖²)^s)`. -/
theorem angularSobolevMirrorStep_fourier_ae (s α : ℝ)
    (u : RealAngularSobolev E s) (g : RealAngularSobolev E (-s)) :
    let yNext := angularBesselDualEquiv E s u - α • g
    let uNext := mirrorDescentStep (angularBesselDualEquiv E s)
      (angularBesselDualEquiv E s).symm α u g
    ((uNext.fourier : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) • yNext.fourier ξ) ∧
      ((uNext.fourier : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ u.fourier ξ - α • (g.fourier ξ / (((1 + ‖ξ‖ ^ 2) ^ s : ℝ) : ℂ))) := by
  intro yNext uNext
  have hu_def : uNext = (angularBesselDualEquiv E s).symm yNext := rfl
  have h1 : (uNext.fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) • yNext.fourier ξ := by
    rw [hu_def]
    exact angularBesselDualEquiv_symm_fourier_ae s yNext
  refine ⟨h1, ?_⟩
  have hy_sub : (yNext.fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((angularBesselDualEquiv E s u).fourier : E → ℂ) ξ -
        ((α • g).fourier : E → ℂ) ξ := by
    change ((angularBesselDualEquiv E s u - α • g).fourier : E → ℂ) =ᵐ[volume] _
    rw [fourier_sub]
    exact AEEqFun.coeFn_sub _ _
  have hag : ((α • g).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ α • (g.fourier : E → ℂ) ξ := by
    rw [fourier_smul]
    exact AEEqFun.coeFn_smul α g.fourier
  filter_upwards [h1, hy_sub, hag, angularBesselDualEquiv_fourier_ae s u] with
    ξ hξ1 hξy hξag hξB
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hne : (((1 + ‖ξ‖ ^ 2) ^ s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (one_add_norm_sq_rpow_pos ξ s).ne'
  rw [hξ1, hξy, hξag, hξB]
  have hsmul : ∀ (r : ℝ) (z : ℂ), (r : ℝ) • z = (r : ℂ) • z := fun _ _ ↦ rfl
  simp only [hsmul, smul_eq_mul, Real.rpow_neg hpos.le, Complex.ofReal_inv]
  field_simp [hne]

/-- Recursive trajectory step identity for whole-space Sobolev Mirror Descent. -/
theorem angularSobolevMirrorTrajectory_succ (s α : ℝ)
    (gradJ : RealAngularSobolev E s → RealAngularSobolev E (-s))
    (u₀ : RealAngularSobolev E s) (t : ℕ) :
    mirrorDescentTrajectory (angularBesselDualEquiv E s)
        (angularBesselDualEquiv E s).symm α gradJ u₀ (t + 1) =
      mirrorDescentTrajectory (angularBesselDualEquiv E s)
          (angularBesselDualEquiv E s).symm α gradJ u₀ t -
        α • (angularBesselDualEquiv E s).symm
          (gradJ (mirrorDescentTrajectory (angularBesselDualEquiv E s)
            (angularBesselDualEquiv E s).symm α gradJ u₀ t)) :=
  angularSobolevMirrorStep_eq s α _ _

/-- Variational Bregman optimality of the whole-space Sobolev Mirror Descent update. -/
theorem isMinOn_angularSobolevBregmanProx (s α : ℝ)
    (u : RealAngularSobolev E s) (g : RealAngularSobolev E (-s)) :
    IsMinOn
      (fun z : RealAngularSobolev E s ↦
        α * angularDualPairing E s (z - u) g +
          bregmanDiv (angularDualPairing E s)
            (angularSobolevPotential E s) (angularBesselDualEquiv E s) z u)
      Set.univ
      (mirrorDescentStep (angularBesselDualEquiv E s)
        (angularBesselDualEquiv E s).symm α u g) :=
  isMinOn_bregmanProx_of_hasFDerivAt
    (convexOn_angularSobolevPotential s)
    (hasFDerivAt_angularSobolevPotential s)
    (angularBesselDualEquiv E s).apply_symm_apply
    α u g

/-- Whole-space $L^2(E)$ non-amplifying contraction of `(I - Δ)^{-s}` for `0 ≤ s`. -/
theorem norm_angularBesselInv_toLower_le {s : ℝ} (hs : 0 ≤ s)
    (g : RealAngularSobolev E 0) :
    ‖toLower E (by linarith : 0 ≤ 2 * s)
        ((angularBesselEquiv E (2 * s) s).symm (g.copy (by ring)))‖ ≤ ‖g‖ := by
  set u := (angularBesselEquiv E (2 * s) s).symm (g.copy (by ring))
  set uL2 := toLower E (by linarith : 0 ≤ 2 * s) u
  have hsq : ‖uL2‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← uL2.integral_weighted_norm_sq_fourier, ← g.integral_weighted_norm_sq_fourier]
    refine integral_mono_ae uL2.integrable_weighted_norm_sq_fourier
      g.integrable_weighted_norm_sq_fourier ?_
    have hu_f : (u.fourier : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) • g.fourier ξ := by
      have h1 : u = (angularBesselEquiv E (2 * s) s).symm (g.copy (by ring)) := rfl
      rw [h1]
      filter_upwards [angularBesselEquiv_symm_fourier_ae (2 * s) s (g.copy (by ring))] with ξ hξ
      rwa [copy_fourier] at hξ
    filter_upwards [toLower_fourier_ae (by linarith : 0 ≤ 2 * s) u, hu_f]
      with ξ hlow huξ
    rw [Real.rpow_zero, one_mul, hlow, huξ, norm_smul,
      Real.norm_of_nonneg (one_add_norm_sq_rpow_pos ξ (-s)).le, mul_pow]
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hle1 : (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg ‖ξ‖])
          (neg_nonpos.mpr hs)
    have hsq1 : ((1 + ‖ξ‖ ^ 2) ^ (-s)) ^ 2 ≤ 1 := by
      nlinarith [(one_add_norm_sq_rpow_pos ξ (-s)).le, hle1]
    simpa only [one_mul] using mul_le_of_le_one_left (sq_nonneg ‖g.fourier ξ‖) hsq1
  exact (sq_le_sq₀ (norm_nonneg uL2) (norm_nonneg g)).mp hsq

end EuclideanSobolevMirror

end RealAngularSobolev

end Optimization
