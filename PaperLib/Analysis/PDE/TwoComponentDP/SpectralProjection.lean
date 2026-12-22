/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.SobolevAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Two-Component Degasperis–Procesi System: Spectral Projections and Hilbert Embedding

1D Fourier frequency-cutoff spectral projections `freqProj R k k' : RealHk k →L[ℝ] RealHk k'`,
Plancherel orthogonality on iterated weak derivatives, the isometric Hilbert-space embedding
`hkEmbed k : RealHk k →ₗᵢ[ℝ] HkHilbert k`, Sobolev interpolation, monotone-convergence lifting
from `H^k(ℝ)` to `H^{k+1}(ℝ)`, and weak-to-strong convergence criteria in `H^{k+1}(ℝ)` and
`H³(ℝ) × H²(ℝ)`, all proved under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.TwoComponentDP.freqCutoffSymbol`, `PaperLib.PDE.TwoComponentDP.freqProj`: sharp
  Fourier frequency cutoff multiplier `1_{|ξ| ≤ R}` mapping `H^k(ℝ) →L[ℝ] H^{k'}(ℝ)` with
  compatibility, idempotency, contraction, high-frequency tail bounds, and strong convergence as `R
  → ∞`.
* `PaperLib.PDE.TwoComponentDP.l2_inner_eq_integral_fourier`,
  `PaperLib.PDE.TwoComponentDP.inner_wkpIterDeriv1D_freqProj`,
  `PaperLib.PDE.TwoComponentDP.inner_wkpIterDeriv1D_freqProj_top`: Plancherel inner-product identity
  and orthogonality of `freqProj` on iterated derivatives.
* `PaperLib.PDE.TwoComponentDP.HkHilbert`, `PaperLib.PDE.TwoComponentDP.hkEmbed`,
  `PaperLib.PDE.TwoComponentDP.inner_hkEmbed`, `PaperLib.PDE.TwoComponentDP.norm_sq_sub_eq_hkEmbed`,
  `PaperLib.PDE.TwoComponentDP.inner_hkEmbed_freqProj_left`: isometric Hilbert-space embedding of
  `H^k(ℝ)`.
* `PaperLib.PDE.TwoComponentDP.exists_lift_of_freqProj_norm_le`,
  `PaperLib.PDE.TwoComponentDP.norm_lowerOrder_sq_le_two_mul`,
  `PaperLib.PDE.TwoComponentDP.tendsto_inner_hkEmbed_of_tendsto_lowerOrder`,
  `PaperLib.PDE.TwoComponentDP.tendsto_of_tendsto_lowerOrder_of_norm_sq_le`,
  `PaperLib.PDE.TwoComponentDP.tendsto_prod_of_tendsto_lowerOrder_of_sum_norm_sq_le`:
  monotone-convergence lifting, Sobolev interpolation, and weak-to-strong convergence.

## Formalization notes

None.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PDE.TwoComponentDP

namespace PaperLib.PDE.TwoComponentDP

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Frequency Cutoff Symbol and Spectral Projection -/

/-- Sharp frequency-cutoff multiplier symbol `1_{|ξ| ≤ R}` on `ℝ`. -/
def freqCutoffSymbol (R : ℝ) (ξ : ℝ) : ℂ :=
  if |ξ| ≤ R then 1 else 0

/-- Defining formula for `freqCutoffSymbol`. -/
theorem freqCutoffSymbol_def (R ξ : ℝ) :
    freqCutoffSymbol R ξ = if |ξ| ≤ R then 1 else 0 := by
  simp only [freqCutoffSymbol]

/-- Pointwise unit bound `‖freqCutoffSymbol R ξ‖ ≤ 1`. -/
theorem norm_freqCutoffSymbol_le_one (R ξ : ℝ) : ‖freqCutoffSymbol R ξ‖ ≤ 1 := by
  rw [freqCutoffSymbol_def]
  split_ifs <;> simp

/-- Evenness of `freqCutoffSymbol`: `freqCutoffSymbol R (-ξ) = freqCutoffSymbol R ξ`. -/
@[simp]
theorem freqCutoffSymbol_neg (R ξ : ℝ) : freqCutoffSymbol R (-ξ) = freqCutoffSymbol R ξ := by
  simp [freqCutoffSymbol_def]

private lemma star_freqCutoffSymbol (R ξ : ℝ) :
    star (freqCutoffSymbol R ξ) = freqCutoffSymbol R ξ := by
  rw [freqCutoffSymbol_def]
  split_ifs <;> simp

private lemma freqCutoffSymbol_mul_freqCutoffSymbol (R₁ R₂ ξ : ℝ) :
    freqCutoffSymbol R₂ ξ * freqCutoffSymbol R₁ ξ = freqCutoffSymbol (min R₁ R₂) ξ := by
  simp only [freqCutoffSymbol_def, le_min_iff]
  split_ifs <;> simp_all

private lemma aestronglyMeasurable_freqCutoffSymbol (R : ℝ) :
    AEStronglyMeasurable (freqCutoffSymbol R) (volume : Measure ℝ) := by
  have heq : freqCutoffSymbol R = Set.indicator {ξ : ℝ | |ξ| ≤ R} (fun _ ↦ (1 : ℂ)) := by
    ext ξ
    simp [freqCutoffSymbol_def, Set.indicator]
  rw [heq]
  exact aestronglyMeasurable_const.indicator
    (isClosed_le continuous_abs continuous_const).measurableSet

private lemma freqCutoffSymbol_sym (R : ℝ) :
    (fun ξ : ℝ ↦ freqCutoffSymbol R (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (freqCutoffSymbol R ξ) :=
  Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [freqCutoffSymbol_neg, star_freqCutoffSymbol]

private lemma freqCutoffSymbol_weight_bound (R : ℝ) (k k' : ℕ) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖freqCutoffSymbol R ξ‖ ≤
        (1 + (2 * Real.pi * max R 0) ^ 2) ^ (((k' - k : ℕ) : ℝ) / 2) *
          (1 + (2 * Real.pi * ξ) ^ 2) ^ ((((-((k' - k : ℕ) : ℤ)) : ℤ) : ℝ) / 2) := by
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  set e : ℝ := ((k' - k : ℕ) : ℝ) / 2
  have he : 0 ≤ e := by positivity
  have hbase_pos : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
  rw [freqCutoffSymbol_def]
  split_ifs with hξ
  · rw [norm_one]
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have habs : |ξ| ≤ max R 0 := hξ.trans (le_max_left R 0)
    have hsq : (2 * Real.pi * ξ) ^ 2 ≤ (2 * Real.pi * max R 0) ^ 2 := by
      have h1 : |2 * Real.pi * ξ| ≤ 2 * Real.pi * max R 0 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact mul_le_mul_of_nonneg_left habs (by positivity)
      nlinarith [sq_abs (2 * Real.pi * ξ), abs_nonneg (2 * Real.pi * ξ)]
    have hle : 1 + (2 * Real.pi * ξ) ^ 2 ≤ 1 + (2 * Real.pi * max R 0) ^ 2 := by linarith
    have hrpow : (1 + (2 * Real.pi * ξ) ^ 2) ^ e ≤ (1 + (2 * Real.pi * max R 0) ^ 2) ^ e :=
      Real.rpow_le_rpow hbase_pos.le hle he
    have hexp : ((((-((k' - k : ℕ) : ℤ)) : ℤ) : ℝ) / 2) = -e := by push_cast; ring
    rw [hexp]
    have hinv : (1 + (2 * Real.pi * ξ) ^ 2) ^ e * (1 + (2 * Real.pi * ξ) ^ 2) ^ (-e) = 1 := by
      rw [← Real.rpow_add hbase_pos, add_neg_cancel, Real.rpow_zero]
    calc (1 : ℝ)
        = (1 + (2 * Real.pi * ξ) ^ 2) ^ e * (1 + (2 * Real.pi * ξ) ^ 2) ^ (-e) := hinv.symm
      _ ≤ (1 + (2 * Real.pi * max R 0) ^ 2) ^ e * (1 + (2 * Real.pi * ξ) ^ 2) ^ (-e) :=
          mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hbase_pos.le _)
  · rw [norm_zero]
    positivity

/-- Sharp Fourier frequency-cutoff spectral projection `P_R : H^k(ℝ) →L[ℝ] H^{k'}(ℝ)` with
symbol `1_{|ξ| ≤ R}`. -/
def freqProj (R : ℝ) (k k' : ℕ) : RealHk k →L[ℝ] RealHk k' :=
  TauCeti.wkpFourierMultiplier (k := k) (k' := k') (d := -((k' - k : ℕ) : ℤ)) (by omega)
    (aestronglyMeasurable_freqCutoffSymbol R) (freqCutoffSymbol_sym R)
    (C := (1 + (2 * Real.pi * max R 0) ^ 2) ^ (((k' - k : ℕ) : ℝ) / 2)) (by positivity)
    (freqCutoffSymbol_weight_bound R k k')

/-- Fourier characterization of `freqProj`:
`𝓕(freqProj R k k' u)(ξ) = freqCutoffSymbol R ξ * 𝓕u(ξ)` almost everywhere. -/
theorem wkpFourier1D_freqProj_ae (R : ℝ) (k k' : ℕ) (u : RealHk k) :
    (TauCeti.wkpFourier1D k' (freqProj R k k' u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ freqCutoffSymbol R ξ * TauCeti.wkpFourier1D k u ξ := by
  rw [freqProj]
  exact TauCeti.wkpFourier1D_wkpFourierMultiplier_ae (k := k) (k' := k') (d := -((k' - k : ℕ) : ℤ))
    (by omega) (aestronglyMeasurable_freqCutoffSymbol R) (freqCutoffSymbol_sym R)
    (C := (1 + (2 * Real.pi * max R 0) ^ 2) ^ (((k' - k : ℕ) : ℝ) / 2)) (by positivity)
    (freqCutoffSymbol_weight_bound R k k') u

private lemma wkpFourier1D_lowerOrder (k : ℕ) (u : RealHk (k + 1)) :
    TauCeti.wkpFourier1D k (TauCeti.Wkp.lowerOrder k u) = TauCeti.wkpFourier1D (k + 1) u := by
  rw [TauCeti.wkpFourier1D_def, TauCeti.wkpFourier1D_def, TauCeti.wkpValue1D_lowerOrder]

private lemma realHk_ext_fourier {k : ℕ} {u v : RealHk k}
    (h : (TauCeti.wkpFourier1D k u : ℝ → ℂ) =ᵐ[volume] TauCeti.wkpFourier1D k v) : u = v := by
  have hF : TauCeti.wkpFourier1D k u = TauCeti.wkpFourier1D k v := Lp.ext h
  rw [TauCeti.wkpFourier1D_def, TauCeti.wkpFourier1D_def] at hF
  have hC : Complex.ofRealCLM.compLp (TauCeti.wkpValue1D k u) =
      Complex.ofRealCLM.compLp (TauCeti.wkpValue1D k v) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).injective hF
  have hval : TauCeti.wkpValue1D k u = TauCeti.wkpValue1D k v := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (TauCeti.wkpValue1D k u),
      Complex.ofRealCLM.coeFn_compLp (TauCeti.wkpValue1D k v),
      Filter.Eventually.of_forall (congrArg (fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ (f : ℝ → ℂ)) hC
        |> congrFun)] with x hxu hxv hx
    have : ((TauCeti.wkpValue1D k u x : ℝ) : ℂ) = ((TauCeti.wkpValue1D k v x : ℝ) : ℂ) := by
      simpa [hxu, hxv] using hx
    exact Complex.ofReal_injective this
  exact TauCeti.wkpValue1D_injective k hval

/-- Order-lowering compatibility on the codomain:
`lowerOrder k' (freqProj R k (k' + 1) u) = freqProj R k k' u`. -/
theorem lowerOrder_freqProj (R : ℝ) (k k' : ℕ) (u : RealHk k) :
    TauCeti.Wkp.lowerOrder k' (freqProj R k (k' + 1) u) = freqProj R k k' u := by
  refine realHk_ext_fourier ?_
  rw [wkpFourier1D_lowerOrder]
  exact (wkpFourier1D_freqProj_ae R k (k' + 1) u).trans (wkpFourier1D_freqProj_ae R k k' u).symm

/-- Order-lowering compatibility on the domain:
`freqProj R k k' (lowerOrder k u) = freqProj R (k + 1) k' u`. -/
theorem freqProj_lowerOrder (R : ℝ) (k k' : ℕ) (u : RealHk (k + 1)) :
    freqProj R k k' (TauCeti.Wkp.lowerOrder k u) = freqProj R (k + 1) k' u := by
  refine realHk_ext_fourier ?_
  filter_upwards [wkpFourier1D_freqProj_ae R k k' (TauCeti.Wkp.lowerOrder k u),
    wkpFourier1D_freqProj_ae R (k + 1) k' u] with ξ h1 h2
  rw [h1, h2, wkpFourier1D_lowerOrder]

/-- Commutation of `freqProj` with the weak spatial derivative `wkpDeriv1D`. -/
theorem wkpDeriv1D_freqProj (R : ℝ) (k k' : ℕ) (u : RealHk (k + 1)) :
    TauCeti.wkpDeriv1D k' (freqProj R (k + 1) (k' + 1) u) =
      freqProj R k k' (TauCeti.wkpDeriv1D k u) := by
  refine realHk_ext_fourier ?_
  filter_upwards [TauCeti.wkpFourier1D_wkpDeriv1D_ae k' (freqProj R (k + 1) (k' + 1) u),
    wkpFourier1D_freqProj_ae R (k + 1) (k' + 1) u,
    wkpFourier1D_freqProj_ae R k k' (TauCeti.wkpDeriv1D k u),
    TauCeti.wkpFourier1D_wkpDeriv1D_ae k u] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- Composition law for spectral projections:
`freqProj R₂ k' k'' (freqProj R₁ k k' u) = freqProj (min R₁ R₂) k k'' u`. -/
theorem freqProj_freqProj (R₁ R₂ : ℝ) (k k' k'' : ℕ) (u : RealHk k) :
    freqProj R₂ k' k'' (freqProj R₁ k k' u) = freqProj (min R₁ R₂) k k'' u := by
  refine realHk_ext_fourier ?_
  filter_upwards [wkpFourier1D_freqProj_ae R₂ k' k'' (freqProj R₁ k k' u),
    wkpFourier1D_freqProj_ae R₁ k k' u,
    wkpFourier1D_freqProj_ae (min R₁ R₂) k k'' u] with ξ h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, freqCutoffSymbol_mul_freqCutoffSymbol]

/-- Idempotency of `freqProj R k k`. -/
theorem freqProj_idem (R : ℝ) (k : ℕ) (u : RealHk k) :
    freqProj R k k (freqProj R k k u) = freqProj R k k u := by
  simpa only [min_self] using freqProj_freqProj R R k k k u

private lemma integrable_fourier_weight_sq (j k : ℕ) (hjk : j ≤ k) (u : RealHk k) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2)
      (volume : Measure ℝ) := by
  have hmem := Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
    (Complex.ofRealCLM.compLp (TauCeti.wkpIterDeriv1D j k hjk u)))
  have hint : Integrable (fun ξ : ℝ ↦
      ‖Lp.fourierTransformₗᵢ ℝ ℂ
        (Complex.ofRealCLM.compLp (TauCeti.wkpIterDeriv1D j k hjk u)) ξ‖ ^ 2)
      (volume : Measure ℝ) := by
    simpa [Real.norm_eq_abs] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  refine hint.congr ?_
  filter_upwards [TauCeti.fourier_wkpIterDeriv1D_ae j k hjk u] with ξ hξ
  rw [hξ, norm_mul, norm_pow, mul_pow]
  have hpi : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = |2 * Real.pi * ξ| := by
    rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hpi, ← pow_mul, mul_comm j 2, pow_mul, sq_abs, ← pow_mul]

/-- Contraction bound `‖freqProj R k k u‖ ≤ ‖u‖` on `H^k(ℝ)`. -/
theorem norm_freqProj_le (R : ℝ) (k : ℕ) (u : RealHk k) : ‖freqProj R k k u‖ ≤ ‖u‖ := by
  have hsq : ‖freqProj R k k u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D, TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    rw [TauCeti.norm_sq_wkpIterDeriv1D_eq_integral j.val k hj (freqProj R k k u),
      TauCeti.norm_sq_wkpIterDeriv1D_eq_integral j.val k hj u]
    refine integral_mono_ae (integrable_fourier_weight_sq j.val k hj (freqProj R k k u))
      (integrable_fourier_weight_sq j.val k hj u) ?_
    filter_upwards [wkpFourier1D_freqProj_ae R k k u] with ξ hξ
    rw [hξ, norm_mul, mul_pow ‖freqCutoffSymbol R ξ‖]
    have hm : ‖freqCutoffSymbol R ξ‖ ^ 2 ≤ 1 := by
      have h1 := norm_freqCutoffSymbol_le_one R ξ
      nlinarith [norm_nonneg (freqCutoffSymbol R ξ)]
    have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) j.val
    refine mul_le_mul_of_nonneg_left ?_ hpow
    calc ‖freqCutoffSymbol R ξ‖ ^ 2 * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2
        ≤ 1 * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2 := one_mul _
  nlinarith [norm_nonneg (freqProj R k k u), norm_nonneg u]

private lemma norm_sub_freqProj_tail_aux {R : ℝ} (hR : 0 < R) (k : ℕ) (u : RealHk (k + 1))
    (v : RealHk k) {m : ℝ → ℂ}
    (hv : (TauCeti.wkpFourier1D k v : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * TauCeti.wkpFourier1D (k + 1) u ξ)
    (hm_le : ∀ ξ : ℝ, ‖m ξ‖ ≤ 1)
    (hm_zero : ∀ ξ : ℝ, |ξ| ≤ R → m ξ = 0) :
    ‖v‖ ≤ (2 * Real.pi * R)⁻¹ * ‖u‖ := by
  have hpiR : 0 < 2 * Real.pi * R := by positivity
  have hsq : ‖v‖ ^ 2 ≤ ((2 * Real.pi * R)⁻¹ * ‖u‖) ^ 2 := by
    rw [TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D k v, mul_pow,
      TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D (k + 1) u, Finset.mul_sum]
    have hle_sum : ∑ j : Fin (k + 1),
        ‖TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) v‖ ^ 2 ≤
        ∑ j : Fin (k + 1), (2 * Real.pi * R)⁻¹ ^ 2 *
          ‖TauCeti.wkpIterDeriv1D (j.val + 1) (k +
            1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)) u‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hj1 : j.val + 1 ≤ k + 1 := Nat.succ_le_succ hj
      rw [TauCeti.norm_sq_wkpIterDeriv1D_eq_integral j.val k hj v,
        TauCeti.norm_sq_wkpIterDeriv1D_eq_integral (j.val + 1) (k + 1) hj1 u,
        ← integral_const_mul]
      refine integral_mono_ae (integrable_fourier_weight_sq j.val k hj v)
        ((integrable_fourier_weight_sq (j.val + 1) (k + 1) hj1 u).const_mul _) ?_
      filter_upwards [hv] with ξ hξ
      rw [hξ, norm_mul, mul_pow ‖m ξ‖]
      by_cases hξR : |ξ| ≤ R
      · rw [hm_zero ξ hξR, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
        have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * (j.val + 1)) := by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
        positivity
      · push Not at hξR
        have h1 : (2 * Real.pi * R) ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
          have hlt : 2 * Real.pi * R ≤ |2 * Real.pi * ξ| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            exact mul_le_mul_of_nonneg_left hξR.le (by positivity)
          nlinarith [sq_abs (2 * Real.pi * ξ)]
        have hinv : 1 ≤ (2 * Real.pi * R)⁻¹ ^ 2 * (2 * Real.pi * ξ) ^ 2 := by
          rw [inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hpiR)]
          exact h1
        have hm1 : ‖m ξ‖ ^ 2 ≤ 1 := by nlinarith [hm_le ξ, norm_nonneg (m ξ)]
        have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
        have hstep : (2 * Real.pi * ξ) ^ (2 * (j.val + 1)) =
            (2 * Real.pi * ξ) ^ 2 * (2 * Real.pi * ξ) ^ (2 * j.val) := by
          rw [show 2 * (j.val + 1) = 2 + 2 * j.val by omega, pow_add]
        rw [hstep]
        calc (2 * Real.pi * ξ) ^ (2 * j.val) * (‖m ξ‖ ^ 2 * ‖TauCeti.wkpFourier1D (k + 1) u ξ‖ ^ 2)
            ≤ (2 * Real.pi * ξ) ^ (2 * j.val) * (1 * ‖TauCeti.wkpFourier1D (k + 1) u ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)) hpow
          _ = 1 * ((2 * Real.pi * ξ) ^ (2 * j.val) * ‖TauCeti.wkpFourier1D (k + 1) u ξ‖ ^ 2) := by
              ring
          _ ≤ ((2 * Real.pi * R)⁻¹ ^ 2 * (2 * Real.pi * ξ) ^ 2) *
                ((2 * Real.pi * ξ) ^ (2 * j.val) * ‖TauCeti.wkpFourier1D (k + 1) u ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hinv (mul_nonneg hpow (sq_nonneg _))
          _ = (2 * Real.pi * R)⁻¹ ^ 2 *
                ((2 * Real.pi * ξ) ^ 2 * (2 * Real.pi * ξ) ^ (2 * j.val) *
                  ‖TauCeti.wkpFourier1D (k + 1) u ξ‖ ^ 2) := by ring
    refine hle_sum.trans ?_
    have hsucc : ∑ j : Fin (k + 2), (2 * Real.pi * R)⁻¹ ^ 2 *
        ‖TauCeti.wkpIterDeriv1D j.val (k + 1) (Nat.lt_succ_iff.mp j.isLt) u‖ ^ 2 =
        (2 * Real.pi * R)⁻¹ ^ 2 * ‖TauCeti.wkpIterDeriv1D 0 (k + 1) (Nat.zero_le _) u‖ ^ 2 +
        ∑ j : Fin (k + 1), (2 * Real.pi * R)⁻¹ ^ 2 *
          ‖TauCeti.wkpIterDeriv1D (j.val + 1) (k +
            1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)) u‖ ^ 2 := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsucc]
    have h0 : 0 ≤ (2 * Real.pi * R)⁻¹ ^ 2 *
        ‖TauCeti.wkpIterDeriv1D 0 (k + 1) (Nat.zero_le _) u‖ ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg v, mul_nonneg (inv_nonneg.mpr hpiR.le) (norm_nonneg u)]

/-- Frequency-annulus tail bound for `freqProj R₂ - freqProj R₁` on `H^{k+1}(ℝ)`. -/
theorem norm_freqProj_sub_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (k : ℕ)
    (u : RealHk (k + 1)) :
    ‖freqProj R₂ k k (TauCeti.Wkp.lowerOrder k u) -
        freqProj R₁ k k (TauCeti.Wkp.lowerOrder k u)‖ ≤
      (2 * Real.pi * R₁)⁻¹ * ‖u‖ := by
  refine norm_sub_freqProj_tail_aux hR₁ k u _
    (m := fun ξ ↦ freqCutoffSymbol R₂ ξ - freqCutoffSymbol R₁ ξ) ?_ ?_ ?_
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub
        (TauCeti.wkpFourier1D k (freqProj R₂ k k (TauCeti.Wkp.lowerOrder k u)))
        (TauCeti.wkpFourier1D k (freqProj R₁ k k (TauCeti.Wkp.lowerOrder k u))),
      wkpFourier1D_freqProj_ae R₂ k k (TauCeti.Wkp.lowerOrder k u),
      wkpFourier1D_freqProj_ae R₁ k k (TauCeti.Wkp.lowerOrder k u)] with ξ hsub h2 h1
    rw [hsub, Pi.sub_apply, h2, h1, wkpFourier1D_lowerOrder]
    ring
  · intro ξ
    simp only [freqCutoffSymbol_def]
    split_ifs <;> simp_all
  · intro ξ hξ
    simp only [freqCutoffSymbol_def, hξ, hξ.trans hR, ↓reduceIte, sub_self]

/-- High-frequency tail bound `‖u - freqProj R u‖_{H^k} ≤ (2πR)⁻¹ ‖u‖_{H^{k+1}}`. -/
theorem norm_sub_freqProj_le {R : ℝ} (hR : 0 < R) (k : ℕ) (u : RealHk (k + 1)) :
    ‖TauCeti.Wkp.lowerOrder k u - freqProj R k k (TauCeti.Wkp.lowerOrder k u)‖ ≤
      (2 * Real.pi * R)⁻¹ * ‖u‖ := by
  refine norm_sub_freqProj_tail_aux hR k u _
    (m := fun ξ ↦ 1 - freqCutoffSymbol R ξ) ?_ ?_ ?_
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub
        (TauCeti.wkpFourier1D k (TauCeti.Wkp.lowerOrder k u))
        (TauCeti.wkpFourier1D k (freqProj R k k (TauCeti.Wkp.lowerOrder k u))),
      wkpFourier1D_freqProj_ae R k k (TauCeti.Wkp.lowerOrder k u)] with ξ hsub h1
    rw [hsub, Pi.sub_apply, h1, wkpFourier1D_lowerOrder]
    ring
  · intro ξ
    simp only [freqCutoffSymbol_def]
    split_ifs <;> simp
  · intro ξ hξ
    simp only [freqCutoffSymbol_def, hξ, ↓reduceIte, sub_self]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa using h1.add h2

/-- Strong convergence `freqProj n k k u → u` in `H^k(ℝ)` as `n → ∞`. -/
theorem tendsto_freqProj (k : ℕ) (u : RealHk k) :
    Filter.Tendsto (fun n : ℕ ↦ freqProj (n : ℝ) k k u) Filter.atTop (nhds u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun n : ℕ ↦ ‖freqProj (n : ℝ) k k u - u‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hsum : ∀ n : ℕ, ‖freqProj (n : ℝ) k k u - u‖ ^ 2 =
        ∑ j : Fin (k + 1),
          ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * j.val) *
            ‖(freqCutoffSymbol (n : ℝ) ξ - 1) * TauCeti.wkpFourier1D k u ξ‖ ^ 2 := by
      intro n
      rw [TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.norm_sq_wkpIterDeriv1D_eq_integral]
      refine integral_congr_ae ?_
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (TauCeti.wkpFourier1D k (freqProj (n : ℝ) k k u))
          (TauCeti.wkpFourier1D k u),
        wkpFourier1D_freqProj_ae (n : ℝ) k k u] with ξ hsub h1
      rw [hsub, Pi.sub_apply, h1]
      congr 1
      ring_nf
    simp_rw [hsum]
    refine tendsto_finset_sum_zero Finset.univ
      (fun (j : Fin (k + 1)) (n : ℕ) ↦
        ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * j.val) *
          ‖(freqCutoffSymbol (n : ℝ) ξ - 1) * TauCeti.wkpFourier1D k u ξ‖ ^ 2) fun j _ ↦ ?_
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hbound_int := integrable_fourier_weight_sq j.val k hj u
    have h0 : (0 : ℝ) = ∫ _ξ : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ (2 * Real.pi * ξ) ^
          (2 * j.val) * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2) ?_ hbound_int ?_ ?_
    · intro n
      have hm1 : AEStronglyMeasurable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j.val)) volume :=
        (by fun_prop : Continuous fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j.val)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable
          (fun ξ : ℝ ↦ (freqCutoffSymbol (n : ℝ) ξ - 1) * TauCeti.wkpFourier1D k u ξ) volume :=
        ((aestronglyMeasurable_freqCutoffSymbol (n : ℝ)).sub aestronglyMeasurable_const).mul
          (Lp.aestronglyMeasurable _)
      exact hm1.mul (hm2.norm.pow 2)
    · intro n
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [Real.norm_of_nonneg (mul_nonneg hpow (sq_nonneg _)), norm_mul,
        mul_pow ‖freqCutoffSymbol (n : ℝ) ξ - 1‖]
      have hsub_le : ‖freqCutoffSymbol (n : ℝ) ξ - 1‖ ^ 2 ≤ 1 := by
        simp only [freqCutoffSymbol_def]
        split_ifs <;> norm_num
      refine mul_le_mul_of_nonneg_left ?_ hpow
      calc ‖freqCutoffSymbol (n : ℝ) ξ - 1‖ ^ 2 * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2
          ≤ 1 * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsub_le (sq_nonneg _)
        _ = ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2 := one_mul _
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |ξ|)] with n hn
      have hle : |ξ| ≤ (n : ℝ) := (Nat.le_ceil |ξ|).trans (Nat.cast_le.mpr hn)
      simp [freqCutoffSymbol_def, hle]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-! ### 2. Plancherel Orthogonality on `L²` Inner Products -/

/-- Plancherel inner-product identity on real `L²(ℝ)`:
`⟪f, g⟫_ℝ = Re ∫ ξ, ⟪𝓕 f(ξ), 𝓕 g(ξ)⟫_ℂ`. -/
theorem l2_inner_eq_integral_fourier (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, g⟫_ℝ =
      (∫ ξ : ℝ,
        ⟪Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ,
          Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp g) ξ⟫_ℂ).re := by
  have hcomp : ⟪f, g⟫_ℝ =
      (⟪Complex.ofRealCLM.compLp f, Complex.ofRealCLM.compLp g⟫_ℂ).re := by
    rw [L2.inner_def, L2.inner_def]
    have hre := Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g))
    change ∫ a : ℝ, ⟪f a, g a⟫_ℝ = Complex.reCLM (∫ a : ℝ,
      ⟪(Complex.ofRealCLM.compLp f) a, (Complex.ofRealCLM.compLp g) a⟫_ℂ)
    rw [← hre]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with
      x hxf hxg
    simp [hxf, hxg, RCLike.inner_apply]
  rw [hcomp, ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, L2.inner_def]

/-- Plancherel orthogonality of `freqProj` on iterated derivatives: if `freqProj R k k u = u`,
then `⟪∂^j u, ∂^j (freqProj R m k' v)⟫ = ⟪∂^j u, ∂^j v⟫`. -/
theorem inner_wkpIterDeriv1D_freqProj {R : ℝ} {j k m k' : ℕ} (hjk : j ≤ k) (hjm : j ≤ m)
    (hjk' : j ≤ k') {u : RealHk k} (hu : freqProj R k k u = u) (v : RealHk m) :
    ⟪TauCeti.wkpIterDeriv1D j k hjk u,
      TauCeti.wkpIterDeriv1D j k' hjk' (freqProj R m k' v)⟫_ℝ =
      ⟪TauCeti.wkpIterDeriv1D j k hjk u, TauCeti.wkpIterDeriv1D j m hjm v⟫_ℝ := by
  rw [l2_inner_eq_integral_fourier, l2_inner_eq_integral_fourier]
  congr 1
  refine integral_congr_ae ?_
  have hu_ae : (TauCeti.wkpFourier1D k u : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ freqCutoffSymbol R ξ * TauCeti.wkpFourier1D k u ξ := by
    have h := wkpFourier1D_freqProj_ae R k k u
    rw [hu] at h
    exact h
  filter_upwards [TauCeti.fourier_wkpIterDeriv1D_ae j k hjk u,
    TauCeti.fourier_wkpIterDeriv1D_ae j k' hjk' (freqProj R m k' v),
    TauCeti.fourier_wkpIterDeriv1D_ae j m hjm v,
    wkpFourier1D_freqProj_ae R m k' v, hu_ae] with ξ hu1 hv1 hv2 hvm huf
  rw [hu1, hv1, hv2, hvm]
  by_cases hξ : |ξ| ≤ R
  · simp [freqCutoffSymbol_def, hξ]
  · have hzero : TauCeti.wkpFourier1D k u ξ = 0 := by
      simpa [freqCutoffSymbol_def, hξ] using huf
    simp [hzero]

/-- Top-derivative Plancherel orthogonality: if `freqProj R (k+1) (k+1) u = u` and
`g ∈ H¹(ℝ)` agrees with `∂^k v`, then
`⟪∂^{k+1} u, ∂^{k+1} (freqProj R m (k+1) v)⟫ = ⟪∂^{k+1} u, ∂ g⟫`. -/
theorem inner_wkpIterDeriv1D_freqProj_top {R : ℝ} {k m : ℕ}
    {u : RealHk (k + 1)} (hu : freqProj R (k + 1) (k + 1) u = u)
    {v : RealHk m} (hm : k ≤ m) {g : RealHk 1}
    (hg : TauCeti.wkpValue1D 1 g = TauCeti.wkpIterDeriv1D k m hm v) :
    ⟪TauCeti.wkpIterDeriv1D (k + 1) (k + 1) le_rfl u,
      TauCeti.wkpIterDeriv1D (k + 1) (k + 1) le_rfl (freqProj R m (k + 1) v)⟫_ℝ =
      ⟪TauCeti.wkpIterDeriv1D (k + 1) (k + 1) le_rfl u,
        TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 g)⟫_ℝ := by
  rw [l2_inner_eq_integral_fourier, l2_inner_eq_integral_fourier]
  congr 1
  refine integral_congr_ae ?_
  have hu_ae : (TauCeti.wkpFourier1D (k + 1) u : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ freqCutoffSymbol R ξ * TauCeti.wkpFourier1D (k + 1) u ξ := by
    have h := wkpFourier1D_freqProj_ae R (k + 1) (k + 1) u
    rw [hu] at h
    exact h
  have hgF : TauCeti.wkpFourier1D 1 g =
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (TauCeti.wkpIterDeriv1D k m hm v)) := by
    rw [TauCeti.wkpFourier1D_def, hg]
  have hdgF : Lp.fourierTransformₗᵢ ℝ ℂ
      (Complex.ofRealCLM.compLp (TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 g))) =
      TauCeti.wkpFourier1D 0 (TauCeti.wkpDeriv1D 0 g) :=
    (TauCeti.wkpFourier1D_def 0 (TauCeti.wkpDeriv1D 0 g)).symm
  rw [hdgF]
  have hg_ae : (TauCeti.wkpFourier1D 1 g : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * ξ) ^ k * TauCeti.wkpFourier1D m v ξ := by
    rw [hgF]
    exact TauCeti.fourier_wkpIterDeriv1D_ae k m hm v
  filter_upwards [TauCeti.fourier_wkpIterDeriv1D_ae (k + 1) (k + 1) le_rfl u,
    TauCeti.fourier_wkpIterDeriv1D_ae (k + 1) (k + 1) le_rfl (freqProj R m (k + 1) v),
    wkpFourier1D_freqProj_ae R m (k + 1) v,
    TauCeti.wkpFourier1D_wkpDeriv1D_ae 0 g, hg_ae, hu_ae] with ξ hu1 hv1 hvm hdg hgf huf
  rw [hu1, hv1, hvm, hdg, hgf]
  by_cases hξ : |ξ| ≤ R
  · simp only [freqCutoffSymbol_def, hξ, ↓reduceIte, one_mul, pow_succ]
    congr 1
    ring
  · have hzero : TauCeti.wkpFourier1D (k + 1) u ξ = 0 := by
      simpa [freqCutoffSymbol_def, hξ] using huf
    simp [hzero]

/-! ### 3. Isometric Hilbert-Space Embedding `hkEmbed` -/

/-- The canonical Hilbert space `ℓ²(Fin (k + 1), L²(ℝ))` receiving `H^k(ℝ)`. -/
abbrev HkHilbert (k : ℕ) : Type :=
  PiLp 2 (fun _ : Fin (k + 1) ↦ Lp ℝ 2 (volume : Measure ℝ))

/-- Isometric linear embedding `H^k(ℝ) →ₗᵢ[ℝ] ℓ²(Fin (k + 1), L²(ℝ))` sending `u` to the tuple
of its weak derivatives `(∂^j u)_{j=0}^k`. -/
def hkEmbed (k : ℕ) : RealHk k →ₗᵢ[ℝ] HkHilbert k where
  toFun u := WithLp.toLp 2 (fun j : Fin (k + 1) ↦
    TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u)
  map_add' u v := by
    refine PiLp.ext fun j ↦ ?_
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add]
  map_smul' c u := by
    refine PiLp.ext fun j ↦ ?_
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, map_smul]
  norm_map' u := by
    change ‖WithLp.toLp 2 (fun j : Fin (k + 1) ↦
      TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u)‖ = ‖u‖
    have hsq : ‖WithLp.toLp 2 (fun j : Fin (k + 1) ↦
        TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin (k + 1) ↦
      TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u)), norm_nonneg u]

/-- Coordinate evaluation formula for `hkEmbed`. -/
@[simp]
theorem hkEmbed_apply (k : ℕ) (u : RealHk k) (j : Fin (k + 1)) :
    (hkEmbed k u).ofLp j = TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u := by
  simp only [hkEmbed]
  rfl

/-- Inner-product expansion for `hkEmbed`. -/
theorem inner_hkEmbed (k : ℕ) (u v : RealHk k) :
    ⟪hkEmbed k u, hkEmbed k v⟫_ℝ =
      ∑ j : Fin (k + 1),
        ⟪TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u,
          TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) v⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hkEmbed_apply, hkEmbed_apply]

/-- Polarization identity `‖u - v‖² = ‖u‖² + ‖v‖² - 2 ⟪hkEmbed k u, hkEmbed k v⟫_ℝ`. -/
theorem norm_sq_sub_eq_hkEmbed (k : ℕ) (u v : RealHk k) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪hkEmbed k u, hkEmbed k v⟫_ℝ := by
  rw [← (hkEmbed k).norm_map (u - v), map_sub, norm_sub_sq_real,
    (hkEmbed k).norm_map, (hkEmbed k).norm_map]
  ring

/-- Self-adjointness of `freqProj R k k` with respect to the `H^k(ℝ)` Hilbert inner product. -/
theorem inner_hkEmbed_freqProj_left (R : ℝ) (k : ℕ) (u v : RealHk k) :
    ⟪hkEmbed k (freqProj R k k u), hkEmbed k v⟫_ℝ =
      ⟪hkEmbed k u, hkEmbed k (freqProj R k k v)⟫_ℝ := by
  rw [inner_hkEmbed, inner_hkEmbed]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  rw [l2_inner_eq_integral_fourier, l2_inner_eq_integral_fourier]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.fourier_wkpIterDeriv1D_ae j.val k hj (freqProj R k k u),
    TauCeti.fourier_wkpIterDeriv1D_ae j.val k hj u,
    TauCeti.fourier_wkpIterDeriv1D_ae j.val k hj (freqProj R k k v),
    TauCeti.fourier_wkpIterDeriv1D_ae j.val k hj v,
    wkpFourier1D_freqProj_ae R k k u,
    wkpFourier1D_freqProj_ae R k k v] with ξ hu1 hu2 hv1 hv2 huf hvf
  rw [hu1, hu2, hv1, hv2, huf, hvf]
  by_cases hξ : |ξ| ≤ R
  · simp [freqCutoffSymbol_def, hξ]
  · simp [freqCutoffSymbol_def, hξ]

/-! ### 4. Monotone-Convergence Lifting, Interpolation, and Weak-to-Strong Convergence -/

/-- Monotone-convergence lifting from `H^k(ℝ)` to `H^{k+1}(ℝ)`: if the frequency cutoffs
`freqProj n k (k + 1) u` are uniformly bounded by `B` in `H^{k+1}(ℝ)`, then `u` lifts to
`v ∈ H^{k+1}(ℝ)` with `lowerOrder k v = u` and `‖v‖ ≤ B`. -/
theorem exists_lift_of_freqProj_norm_le {k : ℕ} {u : RealHk k} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n : ℕ, ‖freqProj (n : ℝ) k (k + 1) u‖ ≤ B) :
    ∃ v : RealHk (k + 1), TauCeti.Wkp.lowerOrder k v = u ∧ ‖v‖ ≤ B := by
  have hint : ∀ j ≤ k + 1, Integrable
      (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) *
        ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (TauCeti.wkpValue1D k u)) ξ‖ ^ 2)
      (volume : Measure ℝ) := by
    intro j hj
    rw [← TauCeti.wkpFourier1D_def k u]
    set φ : ℝ → ℝ := fun ξ ↦ (2 * Real.pi * ξ) ^ (2 * j) * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2
    have hφ_nonneg : ∀ ξ : ℝ, 0 ≤ φ ξ := fun ξ ↦ by
      have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      exact mul_nonneg hpow (sq_nonneg _)
    have hφ_meas : AEStronglyMeasurable φ (volume : Measure ℝ) :=
      ((by fun_prop : Continuous fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j)).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)
    refine ⟨hφ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hφ_nonneg)]
    set g : ℕ → ℝ → ℝ≥0∞ := fun n ξ ↦
      ENNReal.ofReal ((2 * Real.pi * ξ) ^ (2 * j) *
        ‖freqCutoffSymbol (n : ℝ) ξ * TauCeti.wkpFourier1D k u ξ‖ ^ 2)
    have hg_meas : ∀ n : ℕ, AEMeasurable (g n) (volume : Measure ℝ) := fun n ↦ by
      have hm1 : AEStronglyMeasurable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j)) volume :=
        (by fun_prop : Continuous fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable
          (fun ξ : ℝ ↦ freqCutoffSymbol (n : ℝ) ξ * TauCeti.wkpFourier1D k u ξ) volume :=
        (aestronglyMeasurable_freqCutoffSymbol (n : ℝ)).mul (Lp.aestronglyMeasurable _)
      exact (hm1.mul (hm2.norm.pow 2)).aemeasurable.ennreal_ofReal
    have hg_mono : ∀ᵐ ξ ∂(volume : Measure ℝ), Monotone (fun n : ℕ ↦ g n ξ) := by
      refine Filter.Eventually.of_forall fun ξ m n hmn ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      refine mul_le_mul_of_nonneg_left ?_ hpow
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp only [freqCutoffSymbol_def]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans (Nat.cast_le.mpr hmn)) h2
      · norm_num
      · exact le_rfl
    have hsup : (fun ξ : ℝ ↦ ENNReal.ofReal (φ ξ)) =ᵐ[volume] fun ξ ↦ ⨆ n : ℕ, g n ξ := by
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
      · refine le_iSup_of_le (Nat.ceil |ξ|) ?_
        have hle : |ξ| ≤ ((Nat.ceil |ξ| : ℕ) : ℝ) := Nat.le_ceil |ξ|
        simp [g, φ, freqCutoffSymbol_def, hle]
      · have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) := by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
        rw [norm_mul, mul_pow ‖freqCutoffSymbol (n : ℝ) ξ‖]
        have hm1 : ‖freqCutoffSymbol (n : ℝ) ξ‖ ^ 2 ≤ 1 := by
          nlinarith [norm_freqCutoffSymbol_le_one (n : ℝ) ξ,
            norm_nonneg (freqCutoffSymbol (n : ℝ) ξ)]
        refine mul_le_mul_of_nonneg_left ?_ hpow
        calc ‖freqCutoffSymbol (n : ℝ) ξ‖ ^ 2 * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2
            ≤ 1 * ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
          _ = ‖TauCeti.wkpFourier1D k u ξ‖ ^ 2 := one_mul _
    rw [lintegral_congr_ae hsup, lintegral_iSup' hg_meas hg_mono]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := B ^ 2))
    have hae_n : g n =ᵐ[volume] fun ξ ↦
        ENNReal.ofReal ((2 * Real.pi * ξ) ^ (2 * j) *
          ‖TauCeti.wkpFourier1D (k + 1) (freqProj (n : ℝ) k (k + 1) u) ξ‖ ^ 2) := by
      filter_upwards [wkpFourier1D_freqProj_ae (n : ℝ) k (k + 1) u] with ξ hξ
      simp only [g, hξ]
    rw [lintegral_congr_ae hae_n]
    have hint_n := integrable_fourier_weight_sq j (k + 1) hj (freqProj (n : ℝ) k (k + 1) u)
    have hnn_n : ∀ ξ : ℝ,
        0 ≤ (2 * Real.pi * ξ) ^ (2 * j) *
          ‖TauCeti.wkpFourier1D (k + 1) (freqProj (n : ℝ) k (k + 1) u) ξ‖ ^ 2 := fun ξ ↦ by
      have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      exact mul_nonneg hpow (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall hnn_n),
      ← TauCeti.norm_sq_wkpIterDeriv1D_eq_integral j (k + 1) hj (freqProj (n : ℝ) k (k + 1) u)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖TauCeti.wkpIterDeriv1D j (k + 1) hj (freqProj (n : ℝ) k (k + 1) u)‖ ≤ B :=
      (TauCeti.norm_wkpIterDeriv1D_le j (k + 1) hj (freqProj (n : ℝ) k (k + 1) u)).trans (h n)
    nlinarith [norm_nonneg (TauCeti.wkpIterDeriv1D j (k + 1) hj (freqProj (n : ℝ) k (k + 1) u))]
  obtain ⟨v, hv_val, _⟩ :=
    TauCeti.existsUnique_wkp_of_forall_integrable_fourier (k + 1) (TauCeti.wkpValue1D k u) hint
  have hlo : TauCeti.Wkp.lowerOrder k v = u := by
    apply TauCeti.wkpValue1D_injective k
    rw [TauCeti.wkpValue1D_lowerOrder, hv_val]
  refine ⟨v, hlo, ?_⟩
  have hnorm_tend : Filter.Tendsto (fun n : ℕ ↦ ‖freqProj (n : ℝ) (k + 1) (k + 1) v‖)
      Filter.atTop (nhds ‖v‖) :=
    (tendsto_freqProj (k + 1) v).norm
  refine le_of_tendsto hnorm_tend (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [← freqProj_lowerOrder (n : ℝ) k (k + 1) v, hlo]
  exact h n

private lemma norm_wkpIterDeriv1D_succ_sq_le :
    ∀ (k : ℕ) (u : RealHk (k + 2)),
      ‖TauCeti.wkpIterDeriv1D (k + 1) (k + 2) (by omega) u‖ ^ 2 ≤
        ‖TauCeti.wkpIterDeriv1D k (k + 2) (by omega) u‖ *
          ‖TauCeti.wkpIterDeriv1D (k + 2) (k + 2) le_rfl u‖
  | 0, u => by
      simpa only [TauCeti.wkpIterDeriv1D_zero] using TauCeti.norm_wkpIterDeriv1D_one_sq_le u
  | k + 1, u => by
      have ih := norm_wkpIterDeriv1D_succ_sq_le k (TauCeti.wkpDeriv1D (k + 2) u)
      have h1 : TauCeti.wkpIterDeriv1D (k + 1 + 1) (k + 1 + 2) (by omega) u =
          TauCeti.wkpIterDeriv1D (k + 1) (k + 2) (by omega) (TauCeti.wkpDeriv1D (k + 2) u) :=
        TauCeti.wkpIterDeriv1D_succ_apply (k + 1) (k + 2) (by omega) u
      have h2 : TauCeti.wkpIterDeriv1D (k + 1) (k + 1 + 2) (by omega) u =
          TauCeti.wkpIterDeriv1D k (k + 2) (by omega) (TauCeti.wkpDeriv1D (k + 2) u) :=
        TauCeti.wkpIterDeriv1D_succ_apply k (k + 2) (by omega) u
      have h3 : TauCeti.wkpIterDeriv1D (k + 1 + 2) (k + 1 + 2) le_rfl u =
          TauCeti.wkpIterDeriv1D (k + 2) (k + 2) le_rfl (TauCeti.wkpDeriv1D (k + 2) u) :=
        TauCeti.wkpIterDeriv1D_succ_apply (k + 2) (k + 2) le_rfl u
      rw [h1, h2, h3]
      exact ih

/-- Sobolev interpolation inequality between consecutive orders:
`‖u‖_{H^{k+1}}² ≤ 2 ‖u‖_{H^k} ‖u‖_{H^{k+2}}`. -/
theorem norm_lowerOrder_sq_le_two_mul (k : ℕ) (u : RealHk (k + 2)) :
    ‖TauCeti.Wkp.lowerOrder (k + 1) u‖ ^ 2 ≤
      2 * ‖TauCeti.Wkp.lowerOrder k (TauCeti.Wkp.lowerOrder (k + 1) u)‖ * ‖u‖ := by
  set u1 : RealHk (k + 1) := TauCeti.Wkp.lowerOrder (k + 1) u
  set u0 : RealHk k := TauCeti.Wkp.lowerOrder k u1
  have hdecomp : ‖u1‖ ^ 2 =
      ‖u0‖ ^ 2 + ‖TauCeti.wkpIterDeriv1D (k + 1) (k + 2) (by omega) u‖ ^ 2 := by
    rw [TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D (k + 1) u1, Fin.sum_univ_castSucc,
      TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D k u0]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : TauCeti.wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u0 =
          TauCeti.wkpIterDeriv1D j.castSucc.val (k + 1) (Nat.lt_succ_iff.mp j.castSucc.isLt) u1 :=
        TauCeti.wkpIterDeriv1D_lowerOrder j.val k (Nat.lt_succ_iff.mp j.isLt) u1
      rw [heq]
    · have heq : TauCeti.wkpIterDeriv1D (k + 1) (k + 1) le_rfl u1 =
          TauCeti.wkpIterDeriv1D (k + 1) (k + 2) (by omega) u :=
        TauCeti.wkpIterDeriv1D_lowerOrder (k + 1) (k + 1) le_rfl u
      rw [← heq]
      rfl
  have hlo_le : ‖u0‖ ≤ ‖u‖ := by
    have hsq : ‖u0‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have h1 : ‖u0‖ ^ 2 ≤ ‖u1‖ ^ 2 := by
        linarith [sq_nonneg ‖TauCeti.wkpIterDeriv1D (k + 1) (k + 2) (by omega) u‖]
      have h2 : ‖u1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D (k + 2) u, Fin.sum_univ_castSucc,
          TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D (k + 1) u1]
        have hsum : ∑ i : Fin (k + 2),
            ‖TauCeti.wkpIterDeriv1D i.castSucc.val (k +
                2) (Nat.lt_succ_iff.mp i.castSucc.isLt) u‖ ^ 2 =
            ∑ j : Fin (k + 2),
              ‖TauCeti.wkpIterDeriv1D j.val (k + 1) (Nat.lt_succ_iff.mp j.isLt) u1‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have heq : TauCeti.wkpIterDeriv1D j.val (k + 1) (Nat.lt_succ_iff.mp j.isLt) u1 =
              TauCeti.wkpIterDeriv1D j.castSucc.val (k +
                  2) (Nat.lt_succ_iff.mp j.castSucc.isLt) u :=
            TauCeti.wkpIterDeriv1D_lowerOrder j.val (k + 1) (Nat.lt_succ_iff.mp j.isLt) u
          rw [heq]
        linarith [sq_nonneg ‖TauCeti.wkpIterDeriv1D (Fin.last (k + 2)).val (k + 2)
          (Nat.lt_succ_iff.mp (Fin.last (k + 2)).isLt) u‖]
      exact h1.trans h2
    nlinarith [norm_nonneg u0, norm_nonneg u]
  have hterm1 : ‖u0‖ ^ 2 ≤ ‖u0‖ * ‖u‖ := by
    nlinarith [norm_nonneg u0]
  have hk_le : ‖TauCeti.wkpIterDeriv1D k (k + 2) (by omega) u‖ ≤ ‖u0‖ := by
    have heq : TauCeti.wkpIterDeriv1D k (k + 2) (by omega) u =
        TauCeti.wkpIterDeriv1D k k le_rfl u0 := by
      rw [TauCeti.wkpIterDeriv1D_lowerOrder, TauCeti.wkpIterDeriv1D_lowerOrder]
    rw [heq]
    exact TauCeti.norm_wkpIterDeriv1D_le k k le_rfl u0
  have hk2_le : ‖TauCeti.wkpIterDeriv1D (k + 2) (k + 2) le_rfl u‖ ≤ ‖u‖ :=
    TauCeti.norm_wkpIterDeriv1D_le (k + 2) (k + 2) le_rfl u
  have hterm2 : ‖TauCeti.wkpIterDeriv1D (k + 1) (k + 2) (by omega) u‖ ^ 2 ≤ ‖u0‖ * ‖u‖ :=
    (norm_wkpIterDeriv1D_succ_sq_le k u).trans
      (mul_le_mul hk_le hk2_le (norm_nonneg _) (norm_nonneg _))
  linarith

/-- Weak `H^{k+1}` convergence from `H^k` convergence and uniform `H^{k+1}` boundedness. -/
theorem tendsto_inner_hkEmbed_of_tendsto_lowerOrder {α : Type*} {l : Filter α}
    {k : ℕ} {f : α → RealHk (k + 1)} {u₀ : RealHk (k + 1)} {B : ℝ}
    (hlo : Filter.Tendsto (fun a ↦ TauCeti.Wkp.lowerOrder k (f a)) l
      (nhds (TauCeti.Wkp.lowerOrder k u₀)))
    (hbdd : ∀ᶠ a in l, ‖f a‖ ≤ B) (v : RealHk (k + 1)) :
    Filter.Tendsto (fun a ↦ ⟪hkEmbed (k + 1) (f a), hkEmbed (k + 1) v⟫_ℝ) l
      (nhds ⟪hkEmbed (k + 1) u₀, hkEmbed (k + 1) v⟫_ℝ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := max B ‖u₀‖ + 1
  have hM : 0 < M := by
    have : 0 ≤ max B ‖u₀‖ := le_trans (norm_nonneg u₀) (le_max_right B ‖u₀‖)
    linarith
  have hεM : 0 < ε / (4 * M) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_freqProj (k + 1) v) (ε / (4 * M)) hεM)
  have hvN : ‖freqProj (N : ℝ) (k + 1) (k + 1) v - v‖ < ε / (4 * M) := by
    simpa [dist_eq_norm] using hN N le_rfl
  have hcont : Filter.Tendsto
      (fun a ↦ ⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k (f a))),
        hkEmbed (k + 1) v⟫_ℝ)
      l (nhds ⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k u₀)),
        hkEmbed (k + 1) v⟫_ℝ) := by
    have h1 := ((freqProj (N : ℝ) k (k + 1)).continuous.tendsto _).comp hlo
    have h2 := ((hkEmbed (k + 1)).continuous.tendsto _).comp h1
    exact ((continuous_id.inner continuous_const).tendsto _).comp h2
  have hsmall := Metric.tendsto_nhds.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [hbdd, hsmall] with a ha hfa
  rw [Real.dist_eq] at hfa ⊢
  have hdiff_norm : ‖f a - u₀‖ ≤ 2 * M := by
    have h1 : ‖f a‖ ≤ M := ha.trans (by linarith [le_max_left B ‖u₀‖])
    have h2 : ‖u₀‖ ≤ M := by linarith [le_max_right B ‖u₀‖]
    calc ‖f a - u₀‖ ≤ ‖f a‖ + ‖u₀‖ := norm_sub_le (f a) u₀
      _ ≤ 2 * M := by linarith
  have hsplit : ⟪hkEmbed (k + 1) (f a), hkEmbed (k + 1) v⟫_ℝ -
      ⟪hkEmbed (k + 1) u₀, hkEmbed (k + 1) v⟫_ℝ =
      (⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k (f a))),
          hkEmbed (k + 1) v⟫_ℝ -
        ⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k u₀)),
          hkEmbed (k + 1) v⟫_ℝ) -
      ⟪hkEmbed (k + 1) (f a - u₀),
        hkEmbed (k + 1) (freqProj (N : ℝ) (k + 1) (k + 1) v - v)⟫_ℝ := by
    rw [freqProj_lowerOrder, freqProj_lowerOrder,
      inner_hkEmbed_freqProj_left, inner_hkEmbed_freqProj_left,
      map_sub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit]
  have htail : |⟪hkEmbed (k + 1) (f a - u₀),
      hkEmbed (k + 1) (freqProj (N : ℝ) (k + 1) (k + 1) v - v)⟫_ℝ| ≤ ε / 2 := by
    calc |⟪hkEmbed (k + 1) (f a - u₀),
            hkEmbed (k + 1) (freqProj (N : ℝ) (k + 1) (k + 1) v - v)⟫_ℝ|
        ≤ ‖hkEmbed (k + 1) (f a - u₀)‖ *
            ‖hkEmbed (k + 1) (freqProj (N : ℝ) (k + 1) (k + 1) v - v)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖f a - u₀‖ * ‖freqProj (N : ℝ) (k + 1) (k + 1) v - v‖ := by
          rw [(hkEmbed (k + 1)).norm_map, (hkEmbed (k + 1)).norm_map]
      _ ≤ (2 * M) * (ε / (4 * M)) :=
          mul_le_mul hdiff_norm hvN.le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp; ring
  calc |(⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k (f a))),
            hkEmbed (k + 1) v⟫_ℝ -
          ⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k u₀)),
            hkEmbed (k + 1) v⟫_ℝ) -
        ⟪hkEmbed (k + 1) (f a - u₀),
          hkEmbed (k + 1) (freqProj (N : ℝ) (k + 1) (k + 1) v - v)⟫_ℝ|
      ≤ |⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k (f a))),
            hkEmbed (k + 1) v⟫_ℝ -
          ⟪hkEmbed (k + 1) (freqProj (N : ℝ) k (k + 1) (TauCeti.Wkp.lowerOrder k u₀)),
            hkEmbed (k + 1) v⟫_ℝ| +
        |⟪hkEmbed (k + 1) (f a - u₀),
          hkEmbed (k + 1) (freqProj (N : ℝ) (k + 1) (k + 1) v - v)⟫_ℝ| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hfa htail
    _ = ε := add_halves ε

/-- Weak-to-strong convergence in `H^{k+1}(ℝ)`: convergence in `H^k(ℝ)`, uniform `H^{k+1}(ℝ)`
boundedness, and upper semicontinuity of `‖·‖²` imply strong convergence in `H^{k+1}(ℝ)`. -/
theorem tendsto_of_tendsto_lowerOrder_of_norm_sq_le {α : Type*} {l : Filter α}
    {k : ℕ} {f : α → RealHk (k + 1)} {u₀ : RealHk (k + 1)} {B : ℝ}
    (hlo : Filter.Tendsto (fun a ↦ TauCeti.Wkp.lowerOrder k (f a)) l
      (nhds (TauCeti.Wkp.lowerOrder k u₀)))
    (hbdd : ∀ᶠ a in l, ‖f a‖ ≤ B)
    (hnorm : ∀ ε > 0, ∀ᶠ a in l, ‖f a‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ε) :
    Filter.Tendsto f l (nhds u₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε ^ 2 / 4
  have hδ : 0 < δ := by positivity
  have hinner := Metric.tendsto_nhds.mp
    (tendsto_inner_hkEmbed_of_tendsto_lowerOrder hlo hbdd u₀) δ hδ
  filter_upwards [hnorm (2 * δ) (by positivity), hinner] with a hn hi
  rw [dist_eq_norm]
  rw [Real.dist_eq, real_inner_self_eq_norm_sq, (hkEmbed (k + 1)).norm_map] at hi
  have hsub_inner : ‖u₀‖ ^ 2 - ⟪hkEmbed (k + 1) (f a), hkEmbed (k + 1) u₀⟫_ℝ < δ := by
    linarith [(abs_lt.mp hi).1]
  have hsq : ‖f a - u₀‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_sub_eq_hkEmbed]
    have h4δ : 4 * δ = ε ^ 2 := by dsimp only [δ]; ring
    linarith
  nlinarith [norm_nonneg (f a - u₀)]

/-- Joint weak-to-strong convergence in `H³(ℝ) × H²(ℝ)` from lower-order convergence, uniform
bounds, and an upper-semicontinuous joint squared-norm bound. -/
theorem tendsto_prod_of_tendsto_lowerOrder_of_sum_norm_sq_le {α : Type*} {l : Filter α}
    {f : α → RealHk 3} {g : α → RealHk 2} {u₀ : RealHk 3} {ρ₀ : RealHk 2} {B : ℝ}
    (hf_lo : Filter.Tendsto (fun a ↦ TauCeti.Wkp.lowerOrder 2 (f a)) l
      (nhds (TauCeti.Wkp.lowerOrder 2 u₀)))
    (hg_lo : Filter.Tendsto (fun a ↦ TauCeti.Wkp.lowerOrder 1 (g a)) l
      (nhds (TauCeti.Wkp.lowerOrder 1 ρ₀)))
    (hbdd : ∀ᶠ a in l, ‖f a‖ ≤ B ∧ ‖g a‖ ≤ B)
    (hnorm : ∀ ε > 0, ∀ᶠ a in l, ‖f a‖ ^ 2 + ‖g a‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + ε) :
    Filter.Tendsto f l (nhds u₀) ∧ Filter.Tendsto g l (nhds ρ₀) := by
  have hf_bdd : ∀ᶠ a in l, ‖f a‖ ≤ B := hbdd.mono fun _ h ↦ h.1
  have hg_bdd : ∀ᶠ a in l, ‖g a‖ ≤ B := hbdd.mono fun _ h ↦ h.2
  have hjoint : ∀ ε > 0, ∀ᶠ a in l, ‖f a - u₀‖ ^ 2 + ‖g a - ρ₀‖ ^ 2 < ε ^ 2 := by
    intro ε hε
    set δ : ℝ := ε ^ 2 / 6
    have hδ : 0 < δ := by positivity
    have hif := Metric.tendsto_nhds.mp
      (tendsto_inner_hkEmbed_of_tendsto_lowerOrder hf_lo hf_bdd u₀) δ hδ
    have hig := Metric.tendsto_nhds.mp
      (tendsto_inner_hkEmbed_of_tendsto_lowerOrder hg_lo hg_bdd ρ₀) δ hδ
    filter_upwards [hnorm (2 * δ) (by positivity), hif, hig] with a hn hfa hga
    rw [Real.dist_eq, real_inner_self_eq_norm_sq, (hkEmbed 3).norm_map] at hfa
    rw [Real.dist_eq, real_inner_self_eq_norm_sq, (hkEmbed 2).norm_map] at hga
    have h1 : ‖u₀‖ ^ 2 - ⟪hkEmbed 3 (f a), hkEmbed 3 u₀⟫_ℝ < δ := by linarith [(abs_lt.mp hfa).1]
    have h2 : ‖ρ₀‖ ^ 2 - ⟪hkEmbed 2 (g a), hkEmbed 2 ρ₀⟫_ℝ < δ := by linarith [(abs_lt.mp hga).1]
    rw [norm_sq_sub_eq_hkEmbed, norm_sq_sub_eq_hkEmbed]
    have h6δ : 6 * δ = ε ^ 2 := by dsimp only [δ]; ring
    linarith
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [hjoint ε hε] with a ha
    rw [dist_eq_norm]
    have hsq : ‖f a - u₀‖ ^ 2 < ε ^ 2 := by linarith [sq_nonneg ‖g a - ρ₀‖]
    nlinarith [norm_nonneg (f a - u₀)]
  · filter_upwards [hjoint ε hε] with a ha
    rw [dist_eq_norm]
    have hsq : ‖g a - ρ₀‖ ^ 2 < ε ^ 2 := by linarith [sq_nonneg ‖f a - u₀‖]
    nlinarith [norm_nonneg (g a - ρ₀)]

end PaperLib.PDE.TwoComponentDP

end
end
