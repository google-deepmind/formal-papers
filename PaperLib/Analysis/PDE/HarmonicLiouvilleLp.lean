/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Liouville Theorem for Weakly Harmonic $L^p$ Functions and Elliptic Cayley Bounds

This module provides two general analytic tools for whole-space elliptic PDE theory:

1. **Weakly harmonic $L^p$ Liouville theorem**: If $E$ is a nontrivial finite-dimensional real
   inner product space, $1 < p < \infty$, and $g \in L^p(E)$ satisfies
   $\int_E g(x) \Delta \varphi(x) \, \mathrm{d}x = 0$ for every smooth compactly supported test
   function $\varphi \in \mathcal{D}(E, \mathbb{R})$, then $g = 0$. The proof tests against cut-off
   heat kernels to deduce that $t \mapsto (K_t \star g)(y)$ has zero time derivative on
   $(0, \infty)$, uses the $L^p$--$L^{p'}$ decay of the heat kernel as $t \to \infty$ to conclude
   $K_t \star g = 0$, and lets $t \to 0^+$ via strong continuity of the heat semigroup on $L^p$.

2. **Symmetric uniformly elliptic matrices and their Cayley transform**: For a symmetric matrix
   $M \in \mathbb{R}^{d \times d}$ satisfying $K^{-1} \|\xi\|^2 \le \langle \xi, M \xi \rangle
   \le K \|\xi\|^2$ with $K > 1$, we establish the spectral contraction bound
   $\|M\xi - \xi\| \le \frac{K - 1}{K + 1} \|M\xi + \xi\|$, the coercivity bound
   $\|\xi\| \le \frac{K}{K + 1} \|M\xi + \xi\|$, invertibility of $M + I$, operator-norm bounds for
   $(M + I)^{-1}$ and the elliptic Cayley transform $(M - I)(M + I)^{-1}$, and measurability of
   these matrix operations.

All results in this module are proved under standard Lean axioms.

## References

* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Distributions Convolution Matrix
open scoped Laplacian Gradient

namespace EllipticPDE

/-! ### Part 1: Liouville theorem for weakly harmonic $L^p$ functions -/

section HarmonicLiouville

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_heatKernel_sub_left (t : ℝ) (y x : E) :
    Δ (fun z ↦ TauCeti.heatKernel t (y - z)) x = Δ (TauCeti.heatKernel t : E → ℝ) (y - x) := by
  have hfun : (fun z ↦ TauCeti.heatKernel t (y - z)) = fun z ↦ TauCeti.heatKernel t (z + (-y)) := by
    ext z
    rw [← TauCeti.heatKernel_neg, neg_sub, sub_eq_add_neg]
  rw [hfun, TauCeti.laplacian_comp_add_right]
  dsimp only
  rw [← sub_eq_add_neg, TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel,
    ← neg_sub y x, norm_neg, TauCeti.heatKernel_neg]

private theorem memLp_heatKernel_sub_left {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q) (y : E) :
    MemLp (fun x ↦ TauCeti.heatKernel t (y - x)) q (volume : Measure E) := by
  have hmp : MeasurePreserving (fun x : E ↦ y - x) (volume : Measure E) (volume : Measure E) :=
    Measure.measurePreserving_sub_left volume y
  exact (TauCeti.memLp_heatKernel (E := E) ht
    (zero_lt_one.trans_le hq).ne').comp_measurePreserving hmp

private theorem integrable_mul_of_memLp {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f h : E → ℝ} (hf : MemLp f p (volume : Measure E)) (hh : MemLp h q (volume : Measure E)) :
    Integrable (fun x ↦ f x * h x) (volume : Measure E) := by
  rw [← memLp_one_iff_integrable]
  have hbound := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := (volume : Measure E))
    (f := f) (g := h) (p := p) (q := q) (fun a b : ℝ ↦ a * b) 1 continuous_mul
    (ae_of_all _ fun x ↦ by simp [norm_mul]) zero_lt_one
  simp only [ENNReal.coe_one, one_mul] at hbound
  exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    (hbound.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hh.eLpNorm_lt_top))

private theorem integrable_abs_mul_heatKernel_sub_left {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) (y : E) (g : Lp ℝ p (volume : Measure E)) :
    Integrable (fun x ↦ ‖g x‖ * TauCeti.heatKernel t (y - x)) (volume : Measure E) :=
  integrable_mul_of_memLp (Lp.memLp g).norm (memLp_heatKernel_sub_left ht hq y)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_grad_heatKernel_sub_left_le {t : ℝ} (ht : 0 < t) (y : E) :
    ∃ C > 0, ∀ x : E,
      ‖∇ (fun z ↦ TauCeti.heatKernel t (y - z)) x‖ ≤ C * TauCeti.heatKernel (2 * t) (y - x) := by
  obtain ⟨C, hCpos, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht 1
  refine ⟨C, hCpos, fun x ↦ ?_⟩
  have hfun : (fun z ↦ TauCeti.heatKernel t (y - z)) = fun z ↦ TauCeti.heatKernel t (z + (-y)) := by
    ext z
    rw [← TauCeti.heatKernel_neg, neg_sub, sub_eq_add_neg]
  rw [hfun]
  have hfd : fderiv ℝ (fun z ↦ TauCeti.heatKernel t (z + (-y))) x =
      fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x + (-y)) :=
    fderiv_comp_add_right (-y)
  have hgr : ‖∇ (fun z ↦ TauCeti.heatKernel t (z + (-y))) x‖ =
      ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x + (-y))‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map, hfd]
  rw [hgr, ← norm_iteratedFDeriv_one, ← sub_eq_add_neg]
  have heq : TauCeti.heatKernel (2 * t) (x - y) = TauCeti.heatKernel (2 * t) (y - x) := by
    rw [← TauCeti.heatKernel_neg, neg_sub]
  rw [← heq]
  exact hC (x - y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_fderiv_fderiv_eq_iteratedFDeriv_two (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_laplacian_heatKernel_sub_left_le {t : ℝ} (ht : 0 < t) (y : E) :
    ∃ C > 0, ∀ x : E,
      ‖Δ (fun z ↦ TauCeti.heatKernel t (y - z)) x‖ ≤ C * TauCeti.heatKernel (2 * t) (y - x) := by
  obtain ⟨C, hCpos, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht 2
  refine ⟨(Module.finrank ℝ E : ℝ) * C + 1, by positivity, fun x ↦ ?_⟩
  rw [laplacian_heatKernel_sub_left]
  calc
    ‖Δ (TauCeti.heatKernel t : E → ℝ) (y - x)‖
        ≤ Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (y - x)‖ :=
          TauCeti.norm_laplacian_le _ _
    _ = Module.finrank ℝ E * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel t : E → ℝ) (y - x)‖ := by
          rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
    _ ≤ Module.finrank ℝ E * (C * TauCeti.heatKernel (2 * t) (y - x)) := by
          gcongr
          exact hC (y - x)
    _ ≤ ((Module.finrank ℝ E : ℝ) * C + 1) * TauCeti.heatKernel (2 * t) (y - x) := by
          have hk : 0 ≤ TauCeti.heatKernel (2 * t) (y - x) :=
            (TauCeti.heatKernel_pos (by positivity) _).le
          nlinarith

private theorem integral_mul_laplacian_heatKernel_eq_zero
    {p : ℝ≥0∞} (hp : 1 < p) (g : Lp ℝ p (volume : Measure E))
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, g x * (Δ (φ : E → ℝ) x) = 0)
    {t : ℝ} (ht : 0 < t) (y : E) :
    ∫ x, g x * Δ (TauCeti.heatKernel t : E → ℝ) (y - x) = 0 := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq1 : 1 ≤ q := hpq.symm.one_le
  -- Choose a smooth compactly supported bump equal to `1` on the closed unit ball.
  let ρ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) (ρ : E → ℝ) := ρ.contDiff
  have hρ_cpt : HasCompactSupport (ρ : E → ℝ) := ρ.hasCompactSupport
  -- Uniform bounds on `∇ ρ` and `Δ ρ` from continuity and compact support.
  have hgrad_cpt : HasCompactSupport (∇ (ρ : E → ℝ)) := by
    refine HasCompactSupport.of_support_subset_isCompact hρ_cpt fun x hx ↦ ?_
    by_contra hx'
    have hzero : (ρ : E → ℝ) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport (ρ : E → ℝ))ᶜ := (isClosed_tsupport (ρ : E → ℝ)).isOpen_compl
      filter_upwards [hopen.mem_nhds hx'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hgrad0 : ∇ (ρ : E → ℝ) x = 0 := by
      rw [gradient, hzero.fderiv_eq]
      simp
    exact hx hgrad0
  have hgrad_cont : Continuous (∇ (ρ : E → ℝ)) := by
    change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ρ : E → ℝ) x))
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hρ_smooth.continuous_fderiv (by simp))
  obtain ⟨C₁, hC₁⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_cpt
  have hC₁' : 0 ≤ max C₁ 0 := le_max_right _ _
  have hlap_cpt : HasCompactSupport (Δ (ρ : E → ℝ)) := hρ_cpt.laplacian
  have hlap_cont : Continuous (Δ (ρ : E → ℝ)) := (hρ_smooth.of_le (by simp)).continuous_laplacian
  obtain ⟨C₂, hC₂⟩ := hlap_cont.bounded_above_of_compact_support hlap_cpt
  have hC₂' : 0 ≤ max C₂ 0 := le_max_right _ _
  -- Bounds on `heatKernel t (y - ·)` and its gradient and Laplacian.
  let K : E → ℝ := fun z ↦ TauCeti.heatKernel t (y - z)
  have hK_smooth : ContDiff ℝ (⊤ : ℕ∞) K :=
    (TauCeti.contDiff_heatKernel t).comp (contDiff_const.sub contDiff_id)
  obtain ⟨Cg, hCg_pos, hCg⟩ := norm_grad_heatKernel_sub_left_le ht y
  obtain ⟨Cl, hCl_pos, hCl⟩ := norm_laplacian_heatKernel_sub_left_le ht y
  have hK_le : ∀ x, ‖K x‖ ≤ 2 ^ ((Module.finrank ℝ E : ℝ) / 2) *
      TauCeti.heatKernel (2 * t) (y - x) := by
    intro x
    rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le]
    simpa [mul_div_cancel_right₀ _ ht.ne'] using
      TauCeti.heatKernel_le_mul_heatKernel (E := E) ht (by linarith : t ≤ 2 * t) (y - x)
  -- Sequence of scaled cutoffs `χ_n(x) = ρ ((n + 1)⁻¹ • x)` and test functions `φ_n = χ_n * K`.
  let χ : ℕ → E → ℝ := fun n x ↦ ρ ((((n : ℝ) + 1)⁻¹) • x)
  have hχ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) := fun n ↦
    hρ_smooth.comp (contDiff_const.smul contDiff_id)
  have hχ_cpt : ∀ n, HasCompactSupport (χ n) := by
    intro n
    have hr : (((n : ℝ) + 1)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    simpa [χ] using hρ_cpt.comp_smul hr
  let φ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun n ↦
    TestFunction.mk (fun x ↦ χ n x * K x) ((hχ_smooth n).mul hK_smooth)
      ((hχ_cpt n).mul_right) (Set.subset_univ _)
  -- Compute `Δ (φ n) x` and bound it uniformly.
  have hlap_bound : ∀ n x, ‖g x * Δ (φ n : E → ℝ) x‖ ≤
      (Cl + 2 * max C₁ 0 * Cg + max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (‖g x‖ * TauCeti.heatKernel (2 * t) (y - x)) := by
    intro n x
    have hprod : Δ (φ n : E → ℝ) x =
        χ n x * Δ K x + 2 * ⟪∇ (χ n) x, ∇ K x⟫ + K x * Δ (χ n) x := by
      change Δ (fun z ↦ χ n z * K z) x = _
      exact ContDiffAt.laplacian_fun_mul ((hχ_smooth n).contDiffAt.of_le (by simp))
        (hK_smooth.contDiffAt.of_le (by simp))
    have hχ_norm : ‖χ n x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg ρ.nonneg]
      exact ρ.le_one
    have hr_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hr_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hgrad_chi_norm : ‖∇ (χ n) x‖ ≤ max C₁ 0 := by
      have hfd : fderiv ℝ (χ n) x =
          (((n : ℝ) + 1)⁻¹) • fderiv ℝ (ρ : E → ℝ) ((((n : ℝ) + 1)⁻¹) • x) := by
        have hcomp : HasFDerivAt (χ n)
            ((fderiv ℝ (ρ : E → ℝ) ((((n : ℝ) + 1)⁻¹) • x)).comp
              ((((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ E)) x := by
          exact (hρ_smooth.differentiable (by simp) _).hasFDerivAt.comp x
            ((hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹))
        rw [hcomp.fderiv]
        ext v
        simp
      rw [gradient, LinearIsometryEquiv.norm_map, hfd, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have h1 : ‖fderiv ℝ (ρ : E → ℝ) ((((n : ℝ) + 1)⁻¹) • x)‖ ≤ max C₁ 0 := by
        have : ‖∇ (ρ : E → ℝ) ((((n : ℝ) + 1)⁻¹) • x)‖ ≤ C₁ := hC₁ _
        rw [gradient, LinearIsometryEquiv.norm_map] at this
        exact this.trans (le_max_left _ _)
      calc
        ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ (ρ : E → ℝ) ((((n : ℝ) + 1)⁻¹) • x)‖
            ≤ 1 * max C₁ 0 := by gcongr
        _ = max C₁ 0 := one_mul _
    have hlap_chi_norm : ‖Δ (χ n) x‖ ≤ max C₂ 0 := by
      have hlap := congrFun (TauCeti.laplacian_comp_smul_right (((n : ℝ) + 1)⁻¹) (ρ : E → ℝ)) x
      change ‖Δ (fun z ↦ ρ ((((n : ℝ) + 1)⁻¹) • z)) x‖ ≤ max C₂ 0
      rw [hlap, smul_eq_mul, norm_mul, norm_pow, Real.norm_of_nonneg hr_pos.le]
      have h2 : ‖Δ (ρ : E → ℝ) ((((n : ℝ) + 1)⁻¹) • x)‖ ≤ max C₂ 0 :=
        (hC₂ _).trans (le_max_left _ _)
      have hsq : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by nlinarith
      calc
        (((n : ℝ) + 1)⁻¹) ^ 2 * ‖Δ (ρ : E → ℝ) ((((n : ℝ) + 1)⁻¹) • x)‖
            ≤ 1 * max C₂ 0 := by gcongr
        _ = max C₂ 0 := one_mul _
    rw [norm_mul, hprod]
    have htri : ‖χ n x * Δ K x + 2 * ⟪∇ (χ n) x, ∇ K x⟫ + K x * Δ (χ n) x‖ ≤
        (Cl + 2 * max C₁ 0 * Cg + max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          TauCeti.heatKernel (2 * t) (y - x) := by
      have hinner : ‖2 * ⟪∇ (χ n) x, ∇ K x⟫‖ ≤
          2 * max C₁ 0 * Cg * TauCeti.heatKernel (2 * t) (y - x) := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have hcs : ‖⟪∇ (χ n) x, ∇ K x⟫‖ ≤ ‖∇ (χ n) x‖ * ‖∇ K x‖ := norm_inner_le_norm _ _
        calc
          2 * ‖⟪∇ (χ n) x, ∇ K x⟫‖
              ≤ 2 * (‖∇ (χ n) x‖ * ‖∇ K x‖) := by gcongr
          _ ≤ 2 * (max C₁ 0 * (Cg * TauCeti.heatKernel (2 * t) (y - x))) := by
                gcongr
                exact hCg x
          _ = 2 * max C₁ 0 * Cg * TauCeti.heatKernel (2 * t) (y - x) := by ring
      have hterm1 : ‖χ n x * Δ K x‖ ≤ Cl * TauCeti.heatKernel (2 * t) (y - x) := by
        rw [norm_mul]
        calc
          ‖χ n x‖ * ‖Δ K x‖ ≤ 1 * (Cl * TauCeti.heatKernel (2 * t) (y - x)) := by
            gcongr
            exact hCl x
          _ = Cl * TauCeti.heatKernel (2 * t) (y - x) := one_mul _
      have hterm3 : ‖K x * Δ (χ n) x‖ ≤
          max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2) *
            TauCeti.heatKernel (2 * t) (y - x) := by
        rw [norm_mul]
        have hk_nn : 0 ≤ TauCeti.heatKernel (2 * t) (y - x) :=
          (TauCeti.heatKernel_pos (by positivity) _).le
        calc
          ‖K x‖ * ‖Δ (χ n) x‖
              ≤ (2 ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (2 * t) (y - x)) *
                  max C₂ 0 :=
                mul_le_mul (hK_le x) hlap_chi_norm (norm_nonneg _) (by positivity)
          _ = max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2) *
                TauCeti.heatKernel (2 * t) (y - x) := by ring
      calc
        ‖χ n x * Δ K x + 2 * ⟪∇ (χ n) x, ∇ K x⟫ + K x * Δ (χ n) x‖
            ≤ ‖χ n x * Δ K x + 2 * ⟪∇ (χ n) x, ∇ K x⟫‖ + ‖K x * Δ (χ n) x‖ :=
              norm_add_le _ _
        _ ≤ ‖χ n x * Δ K x‖ + ‖2 * ⟪∇ (χ n) x, ∇ K x⟫‖ + ‖K x * Δ (χ n) x‖ := by
              gcongr
              exact norm_add_le _ _
        _ ≤ Cl * TauCeti.heatKernel (2 * t) (y - x) +
              2 * max C₁ 0 * Cg * TauCeti.heatKernel (2 * t) (y - x) +
              max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2) *
                TauCeti.heatKernel (2 * t) (y - x) := by gcongr
        _ = (Cl + 2 * max C₁ 0 * Cg + max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
              TauCeti.heatKernel (2 * t) (y - x) := by ring
    calc
      ‖g x‖ * ‖χ n x * Δ K x + 2 * ⟪∇ (χ n) x, ∇ K x⟫ + K x * Δ (χ n) x‖
          ≤ ‖g x‖ * ((Cl + 2 * max C₁ 0 * Cg + max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
              TauCeti.heatKernel (2 * t) (y - x)) := by gcongr
      _ = (Cl + 2 * max C₁ 0 * Cg + max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            (‖g x‖ * TauCeti.heatKernel (2 * t) (y - x)) := by ring
  -- Pointwise convergence: for fixed `x`, eventually `φ n` agrees with `K` near `x`.
  have hlim : ∀ x : E, Tendsto (fun n : ℕ ↦ g x * Δ (φ n : E → ℝ) x) atTop
      (𝓝 (g x * Δ (TauCeti.heatKernel t : E → ℝ) (y - x))) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hxR : ‖x‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      linarith
    have heq_nhds : (φ n : E → ℝ) =ᶠ[𝓝 x] K := by
      have hmem : Metric.ball (0 : E) ((n : ℝ) + 1) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hxR)
      filter_upwards [hmem] with z hz
      have hz_norm : ‖(((n : ℝ) + 1)⁻¹) • z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)]
        have hz' : ‖z‖ < (n : ℝ) + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      have hρ1 : ρ ((((n : ℝ) + 1)⁻¹) • z) = 1 :=
        ρ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, ρ] using hz_norm)
      change χ n z * K z = K z
      simp [χ, hρ1]
    have hlap_eq : Δ (φ n : E → ℝ) x = Δ K x := by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
      have hfd : fderiv ℝ (φ n : E → ℝ) =ᶠ[𝓝 x] fderiv ℝ K := heq_nhds.fderiv
      rw [hfd.fderiv_eq]
    rw [hlap_eq, laplacian_heatKernel_sub_left]
  -- Apply dominated convergence.
  have hint_dom : Integrable (fun x ↦
      (Cl + 2 * max C₁ 0 * Cg + max C₂ 0 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (‖g x‖ * TauCeti.heatKernel (2 * t) (y - x))) (volume : Measure E) :=
    (integrable_abs_mul_heatKernel_sub_left (p := p) (q := q) hq1 (by positivity) y g).const_mul _
  have hmeas : ∀ n,
      AEStronglyMeasurable (fun x ↦ g x * Δ (φ n : E → ℝ) x) (volume : Measure E) := by
    intro n
    refine (Lp.aestronglyMeasurable g).mul ?_
    exact (((φ n).contDiff.of_le (by simp)).continuous_laplacian).aestronglyMeasurable
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence _ hmeas hint_dom
    (fun n ↦ ae_of_all _ (hlap_bound n)) (ae_of_all _ hlim)
  have hzero : ∀ n, ∫ x, g x * Δ (φ n : E → ℝ) x = 0 := fun n ↦ h (φ n)
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private theorem hasDerivAt_integral_mul_heatKernel
    {p : ℝ≥0∞} (hp : 1 < p) (g : Lp ℝ p (volume : Measure E))
    (y : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ ∫ x, g x * TauCeti.heatKernel t (y - x))
      (∫ x, g x * Δ (TauCeti.heatKernel t₀ : E → ℝ) (y - x)) t₀ := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq1 : 1 ≤ q := hpq.symm.one_le
  obtain ⟨C, hCpos, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 2
  let bound : E → ℝ := fun x ↦
    ((Module.finrank ℝ E : ℝ) * C * (2 / t₀) * 4 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
      (‖g x‖ * TauCeti.heatKernel (4 * t₀) (y - x))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (t₀ / 2) (2 * t₀))
    (F := fun t x ↦ g x * TauCeti.heatKernel t (y - x))
    (F' := fun t x ↦ g x * Δ (TauCeti.heatKernel t : E → ℝ) (y - x))
    (bound := bound)
    (Ioo_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    exact (Lp.aestronglyMeasurable g).mul
      (((TauCeti.contDiff_heatKernel (k := (⊤ : ℕ∞)) t).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · exact integrable_mul_of_memLp (Lp.memLp g) (memLp_heatKernel_sub_left ht₀ hq1 y)
  · exact (Lp.aestronglyMeasurable g).mul
      ((((TauCeti.contDiff_heatKernel (k := 2) t₀).continuous_laplacian).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · refine ae_of_all _ fun x s hs ↦ ?_
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_le : 2 * s ≤ 4 * t₀ := by linarith [hs.2]
    have h2s_pos : 0 < 2 * s := by linarith
    have hlap_le : ‖Δ (TauCeti.heatKernel s : E → ℝ) (y - x)‖ ≤
        (Module.finrank ℝ E : ℝ) * C * (2 / t₀) * 4 ^ ((Module.finrank ℝ E : ℝ) / 2) *
          TauCeti.heatKernel (4 * t₀) (y - x) := by
      have h1 : ‖Δ (TauCeti.heatKernel s : E → ℝ) (y - x)‖ ≤
          Module.finrank ℝ E * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : E → ℝ) (y - x)‖ := by
        rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        exact TauCeti.norm_laplacian_le _ _
      have h2 : ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : E → ℝ) (y - x)‖ ≤
          C * s ^ (-(2 : ℝ) / 2) * TauCeti.heatKernel (2 * s) (y - x) := by
        simpa using hC s hs_pos (y - x)
      have hs_inv : s ^ (-(2 : ℝ) / 2) ≤ 2 / t₀ := by
        have : (-(2 : ℝ) / 2 : ℝ) = -1 := by norm_num
        rw [this, Real.rpow_neg_one, inv_le_comm₀ hs_pos (by positivity)]
        have : (2 / t₀)⁻¹ = t₀ / 2 := by field_simp
        rw [this]
        exact hs.1.le
      have hk_le : TauCeti.heatKernel (2 * s) (y - x) ≤
          4 ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (4 * t₀) (y - x) := by
        have hstep := TauCeti.heatKernel_le_mul_heatKernel (E := E) h2s_pos hs_le (y - x)
        have hratio : (4 * t₀) / (2 * s) ≤ 4 := by
          rw [div_le_iff₀ h2s_pos]
          linarith [hs.1]
        have hpow : ((4 * t₀) / (2 * s)) ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
            4 ^ ((Module.finrank ℝ E : ℝ) / 2) := by
          gcongr
        exact hstep.trans (by gcongr; exact (TauCeti.heatKernel_pos (by positivity) _).le)
      calc
        ‖Δ (TauCeti.heatKernel s : E → ℝ) (y - x)‖
            ≤ Module.finrank ℝ E * (C * s ^ (-(2 : ℝ) / 2) *
                TauCeti.heatKernel (2 * s) (y - x)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        _ ≤ Module.finrank ℝ E * (C * (2 / t₀) *
              (4 ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (4 * t₀) (y - x))) := by
              have hkh : 0 ≤ TauCeti.heatKernel (2 * s) (y - x) :=
                (TauCeti.heatKernel_pos h2s_pos _).le
              gcongr
        _ = (Module.finrank ℝ E : ℝ) * C * (2 / t₀) * 4 ^ ((Module.finrank ℝ E : ℝ) / 2) *
              TauCeti.heatKernel (4 * t₀) (y - x) := by ring
    rw [norm_mul]
    calc
      ‖g x‖ * ‖Δ (TauCeti.heatKernel s : E → ℝ) (y - x)‖
          ≤ ‖g x‖ * ((Module.finrank ℝ E : ℝ) * C * (2 / t₀) *
              4 ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (4 * t₀) (y - x)) := by
            gcongr
      _ = bound x := by simp only [bound]; ring
  · exact (integrable_abs_mul_heatKernel_sub_left (p := p) (q := q) hq1 (by positivity) y g
      ).const_mul _
  · refine ae_of_all _ fun x s hs ↦ ?_
    have hs_pos : 0 < s := by linarith [hs.1]
    exact (TauCeti.hasDerivAt_heatKernel hs_pos (y - x)).const_mul (g x)

private theorem integral_mul_heatKernel_eq_zero [Nontrivial E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (g : Lp ℝ p (volume : Measure E))
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, g x * (Δ (φ : E → ℝ) x) = 0)
    {t : ℝ} (ht : 0 < t) (y : E) :
    ∫ x, g x * TauCeti.heatKernel t (y - x) = 0 := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq1 : 1 ≤ q := hpq.symm.one_le
  let u : ℝ → ℝ := fun s ↦ ∫ x, g x * TauCeti.heatKernel s (y - x)
  -- `u` has zero derivative on `(0, ∞)`, hence is constant on `(0, ∞)`.
  have hu_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt u 0 s := by
    intro s hs
    have hd := hasDerivAt_integral_mul_heatKernel hp g y hs
    rwa [integral_mul_laplacian_heatKernel_eq_zero hp g h hs y] at hd
  have hu_const : ∀ s > 0, u s = u t := by
    intro s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hu_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hu_deriv r hr).deriv) hs ht
  -- `u(s) → 0` as `s → ∞` by Hölder's inequality and `eLpNorm_heatKernel_le`.
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have hinv_enn : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
    have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpq.ne_zero
    have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpq.symm.ne_zero
    have h' := congrArg ENNReal.toReal hinv_enn
    rwa [ENNReal.toReal_add hp_inv_top hq_inv_top, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h'
  have h1mq : 1 - 1 / q.toReal = p.toReal⁻¹ := by
    rw [one_div]
    linarith
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  let α : ℝ := (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / q.toReal)
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [h1mq]
    have hp_inv_pos : 0 < p.toReal⁻¹ := inv_pos.2 (by linarith)
    positivity
  have hnegα : -(Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / q.toReal) = -α := by
    dsimp only [α]
    ring
  have hu_le : ∀ s > 0, ‖u s‖ ≤ ‖g‖ * (4 * Real.pi * s) ^ (-α) := by
    intro s hs
    have hmp : MeasurePreserving (fun x : E ↦ y - x) (volume : Measure E) (volume : Measure E) :=
      Measure.measurePreserving_sub_left volume y
    have hholder : ‖u s‖ₑ ≤ eLpNorm g p volume *
        eLpNorm (fun x ↦ TauCeti.heatKernel s (y - x)) q volume :=
      TauCeti.enorm_integral_mul_le
    have htrans : eLpNorm (fun x ↦ TauCeti.heatKernel s (y - x)) q volume =
        eLpNorm (TauCeti.heatKernel s : E → ℝ) q volume :=
      eLpNorm_comp_measurePreserving
        (TauCeti.contDiff_heatKernel (k := (⊤ : ℕ∞)) s).continuous.aestronglyMeasurable hmp
    have hk := TauCeti.eLpNorm_heatKernel_le (E := E) hs hq1
    rw [hnegα] at hk
    have hcomb : ‖u s‖ₑ ≤ eLpNorm g p volume * ENNReal.ofReal ((4 * Real.pi * s) ^ (-α)) := by
      refine hholder.trans ?_
      rw [htrans]
      gcongr
    have hfin : eLpNorm g p volume * ENNReal.ofReal ((4 * Real.pi * s) ^ (-α)) ≠ ∞ :=
      ENNReal.mul_ne_top (Lp.memLp g).eLpNorm_lt_top.ne ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hfin hcomb
    rw [toReal_eNorm, ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_ofReal (by positivity)]
      at hreal
    exact hreal
  have htend_rhs : Tendsto (fun s : ℝ ↦ ‖g‖ * (4 * Real.pi * s) ^ (-α)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ ↦ 4 * Real.pi * s) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
    have hrpow : Tendsto (fun s : ℝ ↦ (4 * Real.pi * s) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα_pos).comp hlin
    simpa using hrpow.const_mul ‖g‖
  have hu_zero_norm : ‖u t‖ ≤ 0 := by
    refine ge_of_tendsto htend_rhs ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    rw [← hu_const s hs]
    exact hu_le s hs
  exact norm_le_zero_iff.1 hu_zero_norm

/-- **Liouville theorem for weakly harmonic $L^p$ functions**: if $1 < p < \infty$ and
$g \in L^p(E)$ satisfies $\int_E g(x) \Delta \varphi(x) \, \mathrm{d}x = 0$ for every smooth
compactly supported test function $\varphi \in \mathcal{D}(E, \mathbb{R})$, then $g = 0$. -/
theorem eq_zero_of_integral_mul_laplacian_eq_zero [Nontrivial E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (g : Lp ℝ p (volume : Measure E))
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, g x * (Δ (φ : E → ℝ) x) = 0) :
    g = 0 := by
  have hconv_zero : ∀ t : ℝ, 0 < t →
      TauCeti.convolutionLp hp_top (TauCeti.heatKernel t) volume g = 0 := by
    intro t ht
    let t₀ : ℝ≥0 := ⟨t, ht.le⟩
    have ht₀ : t₀ ≠ 0 := by
      intro h0
      exact ht.ne' (congrArg NNReal.toReal h0)
    have hae := TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ) hp_top ht₀ g
    rw [TauCeti.heatSemigroup_apply hp_top ht₀] at hae
    change (TauCeti.convolutionLp hp_top (TauCeti.heatKernel t) volume g : E → ℝ) =ᵐ[volume]
      TauCeti.heatKernel t ⋆ (g : E → ℝ) at hae
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℝ p (volume : Measure E)] with y hy hy0
    rw [hy, hy0, Pi.zero_apply]
    change (TauCeti.heatKernel t ⋆ (g : E → ℝ)) y = 0
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun x ↦ TauCeti.heatKernel t x * g (y - x)) volume y]
    simp only [sub_sub_cancel]
    simpa [mul_comm] using integral_mul_heatKernel_eq_zero hp hp_top g h ht y
  have htend_g := TauCeti.tendsto_convolutionLp_heatKernel (E := E) (F := ℝ) hp_top g
  have htend_zero : Tendsto
      (fun t : ℝ ↦ TauCeti.convolutionLp hp_top (TauCeti.heatKernel t) volume g)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      (hconv_zero t ht).symm)
  exact tendsto_nhds_unique htend_g htend_zero

end HarmonicLiouville

/-! ### Part 2: Symmetric uniformly elliptic matrices and Cayley transform bounds -/

section EllipticMatrix

variable {d : ℕ}

/-- A real $d \times d$ matrix $M$ is **symmetric $K$-elliptic** if $K \ge 1$, $M$ is symmetric,
and its quadratic form satisfies $K^{-1} \|\xi\|^2 \le \langle \xi, M \xi \rangle \le K \|\xi\|^2$
for all $\xi \in \mathbb{R}^d$. -/
def IsSymmetricElliptic (K : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  1 ≤ K ∧ M.IsSymm ∧
    ∀ ξ : EuclideanSpace ℝ (Fin d),
      K⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (M *ᵥ ξ) ∧ ξ ⬝ᵥ (M *ᵥ ξ) ≤ K * ‖ξ‖ ^ 2

/-- Definitional characterization of `IsSymmetricElliptic`. -/
theorem isSymmetricElliptic_iff (K : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    IsSymmetricElliptic K M ↔
      1 ≤ K ∧ M.IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          K⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (M *ᵥ ξ) ∧ ξ ⬝ᵥ (M *ᵥ ξ) ≤ K * ‖ξ‖ ^ 2 := by
  rfl

private theorem dotProduct_mulVec_eq_inner (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ξ ⬝ᵥ (M *ᵥ ξ) = ⟪(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)), ξ⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

private theorem toEuclideanLin_eq_toLp_mulVec (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    M.toEuclideanLin ξ = (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) := by
  rfl

private theorem sq_sub_one_le_cayley_sq {K t : ℝ} (hK : 1 < K) (ht_lo : K⁻¹ ≤ t) (ht_hi : t ≤ K) :
    (t - 1) ^ 2 ≤ ((K - 1) / (K + 1)) ^ 2 * (t + 1) ^ 2 := by
  have hKpos : 0 < K := by linarith
  have hKp : 0 < K + 1 := by linarith
  have hKt : 1 ≤ K * t := by
    have := mul_le_mul_of_nonneg_left ht_lo hKpos.le
    rwa [mul_inv_cancel₀ hKpos.ne'] at this
  have hdiff : ((K - 1) * (t + 1)) ^ 2 - ((K + 1) * (t - 1)) ^ 2 =
      4 * (K - t) * (K * t - 1) := by ring
  have hnn : 0 ≤ ((K - 1) * (t + 1)) ^ 2 - ((K + 1) * (t - 1)) ^ 2 := by
    rw [hdiff]
    have h1 : 0 ≤ K - t := sub_nonneg.2 ht_hi
    have h2 : 0 ≤ K * t - 1 := sub_nonneg.2 hKt
    positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hKp 2)]
  nlinarith

/-- Spectral Cayley contraction estimate: for a symmetric $K$-elliptic matrix $M$ ($K > 1$) and
every $\xi \in \mathbb{R}^d$,
$\|M\xi - \xi\| \le \frac{K - 1}{K + 1} \|M\xi + \xi\|$. -/
theorem IsSymmetricElliptic.norm_mulVec_sub_le {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) - ξ‖ ≤
      ((K - 1) / (K + 1)) * ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ‖ := by
  have hH : M.IsHermitian := by
    change Mᴴ = M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.2.1
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  let c : Fin d → ℝ := fun j ↦ b.repr ξ j
  have hξ : ξ = ∑ j, c j • b j := (b.sum_repr ξ).symm
  have hMξ : (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) =
      ∑ j, (ev j * c j) • b j := by
    rw [← toEuclideanLin_eq_toLp_mulVec, hξ, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis, smul_smul, mul_comm]
    rfl
  have hsub : (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) - ξ =
      ∑ j, ((ev j - 1) * c j) • b j := by
    rw [hMξ, hξ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_mul, one_mul, sub_smul]
  have hadd : (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ =
      ∑ j, ((ev j + 1) * c j) • b j := by
    rw [hMξ, hξ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mul, one_mul, add_smul]
  have hnorm_sum : ∀ a : Fin d → ℝ, ‖∑ j, a j • b j‖ ^ 2 = ∑ j, (a j) ^ 2 := by
    intro a
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [map_sum, map_smul, OrthonormalBasis.repr_self, Real.norm_eq_abs, sq_abs,
      Pi.single_apply]
  have hev_bounds : ∀ j : Fin d, K⁻¹ ≤ ev j ∧ ev j ≤ K := by
    intro j
    have hbj := hM.2.2 (b j)
    have hnorm_bj : ‖b j‖ = 1 := b.orthonormal.1 j
    have hquad : (b j) ⬝ᵥ (M *ᵥ (b j)) = ev j := by
      rw [dotProduct_mulVec_eq_inner, ← toEuclideanLin_eq_toLp_mulVec,
        hH.toEuclideanLin_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hnorm_bj, one_pow, mul_one]
      rfl
    simpa [hnorm_bj, hquad] using hbj
  have hsq : ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) - ξ‖ ^ 2 ≤
      (((K - 1) / (K + 1)) * ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ‖) ^ 2 := by
    rw [hsub, hadd, mul_pow, hnorm_sum, hnorm_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsc := sq_sub_one_le_cayley_sq hK (hev_bounds j).1 (hev_bounds j).2
    have hcj : 0 ≤ (c j) ^ 2 := sq_nonneg _
    calc
      ((ev j - 1) * c j) ^ 2 = (ev j - 1) ^ 2 * (c j) ^ 2 := by ring
      _ ≤ (((K - 1) / (K + 1)) ^ 2 * (ev j + 1) ^ 2) * (c j) ^ 2 := by gcongr
      _ = ((K - 1) / (K + 1)) ^ 2 * ((ev j + 1) * c j) ^ 2 := by ring
  have hrhs_nn : 0 ≤ ((K - 1) / (K + 1)) *
      ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ‖ := by
    have hfrac : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
    exact mul_nonneg hfrac (norm_nonneg _)
  exact le_of_sq_le_sq hsq hrhs_nn

/-- Coercivity of $M + I$: for a symmetric $K$-elliptic matrix $M$ ($K > 1$) and every
$\xi \in \mathbb{R}^d$, $\|\xi\| \le \frac{K}{K + 1} \|M\xi + \xi\|$. -/
theorem IsSymmetricElliptic.norm_le_mul_norm_add {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ≤ (K / (K + 1)) * ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ‖ := by
  have hKpos : 0 < K := by linarith
  have hKp : 0 < K + 1 := by linarith
  by_cases hξ : ‖ξ‖ = 0
  · rw [hξ]
    positivity
  · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ)
    have hinner_lo : (K⁻¹ + 1) * ‖ξ‖ ^ 2 ≤
        ⟪(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ, ξ⟫ := by
      rw [inner_add_left, ← dotProduct_mulVec_eq_inner, real_inner_self_eq_norm_sq, add_mul,
        one_mul]
      linarith [(hM.2.2 ξ).1]
    have hinner_hi :
        ⟪(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ, ξ⟫ ≤
          ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ‖ * ‖ξ‖ :=
      real_inner_le_norm _ _
    have h1 : (K⁻¹ + 1) * ‖ξ‖ ≤
        ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ‖ := by
      nlinarith
    have hfactor : K⁻¹ + 1 = (K + 1) / K := by
      field_simp
      ring
    rw [hfactor] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hKpos.le hKp.le)
    have hcancel : (K / (K + 1)) * ((K + 1) / K) = 1 := by field_simp
    calc
      ‖ξ‖ = (K / (K + 1)) * ((K + 1) / K) * ‖ξ‖ := by rw [hcancel, one_mul]
      _ = (K / (K + 1)) * (((K + 1) / K) * ‖ξ‖) := by ring
      _ ≤ (K / (K + 1)) * ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ‖ := hmul

/-- If $M$ is symmetric $K$-elliptic with $K > 1$, then $M + I$ is invertible. -/
theorem IsSymmetricElliptic.isUnit_add_one {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) : IsUnit (M + 1) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hzero : (M + 1) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (x - y)
  have hsum : (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ = 0 := by
    ext i
    have hi := congrFun hzero i
    simpa [ξ, Matrix.add_mulVec, Matrix.one_mulVec] using hi
  have hle := hM.norm_le_mul_norm_add hK ξ
  rw [hsum, norm_zero, mul_zero] at hle
  have hξ0 : ξ = 0 := norm_le_zero_iff.1 hle
  ext i
  have hi : ξ i = 0 := by rw [hξ0]; rfl
  exact sub_eq_zero.1 hi

/-- The elliptic **Cayley transform** $(M - I)(M + I)^{-1}$ of a $d \times d$ real matrix $M$. -/
def cayleyElliptic (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (M - 1) * (M + 1)⁻¹

/-- Definitional expansion of `cayleyElliptic`. -/
theorem cayleyElliptic_def (M : Matrix (Fin d) (Fin d) ℝ) :
    cayleyElliptic M = (M - 1) * (M + 1)⁻¹ := by
  rfl

/-- Right-cancellation identity `cayleyElliptic M * (M + 1) = M - 1` for symmetric $K$-elliptic
matrices ($K > 1$). -/
theorem cayleyElliptic_mul_add_one {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) :
    cayleyElliptic M * (M + 1) = M - 1 := by
  rw [cayleyElliptic_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hM.isUnit_add_one hK)),
    Matrix.mul_one]

/-- Euclidean operator-norm bound for $(M + I)^{-1}$:
$\|(M + I)^{-1} w\| \le \frac{K}{K + 1} \|w\|$. -/
theorem IsSymmetricElliptic.norm_inv_add_one_mulVec_le {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) (w : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 ((M + 1)⁻¹ *ᵥ w) : EuclideanSpace ℝ (Fin d))‖ ≤ (K / (K + 1)) * ‖w‖ := by
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((M + 1)⁻¹ *ᵥ w)
  have hsum : (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ = w := by
    have hmul : M *ᵥ ((M + 1)⁻¹ *ᵥ w.ofLp) + (M + 1)⁻¹ *ᵥ w.ofLp = w.ofLp := by
      calc
        M *ᵥ ((M + 1)⁻¹ *ᵥ w.ofLp) + (M + 1)⁻¹ *ᵥ w.ofLp
            = (M + 1) *ᵥ ((M + 1)⁻¹ *ᵥ w.ofLp) := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
        _ = ((M + 1) * (M + 1)⁻¹) *ᵥ w.ofLp := by rw [Matrix.mulVec_mulVec]
        _ = 1 *ᵥ w.ofLp := by
              rw [Matrix.mul_nonsing_inv _
                ((Matrix.isUnit_iff_isUnit_det _).1 (hM.isUnit_add_one hK))]
        _ = w.ofLp := Matrix.one_mulVec _
    ext i
    exact congrFun hmul i
  simpa [hsum] using hM.norm_le_mul_norm_add hK ξ

/-- Euclidean operator-norm contraction bound for the elliptic Cayley transform:
$\|(M - I)(M + I)^{-1} w\| \le \frac{K - 1}{K + 1} \|w\|$. -/
theorem IsSymmetricElliptic.norm_cayleyElliptic_mulVec_le {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) (w : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (cayleyElliptic M *ᵥ w) : EuclideanSpace ℝ (Fin d))‖ ≤
      ((K - 1) / (K + 1)) * ‖w‖ := by
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((M + 1)⁻¹ *ᵥ w)
  have hsum : (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) + ξ = w := by
    have hmul : M *ᵥ ((M + 1)⁻¹ *ᵥ w.ofLp) + (M + 1)⁻¹ *ᵥ w.ofLp = w.ofLp := by
      calc
        M *ᵥ ((M + 1)⁻¹ *ᵥ w.ofLp) + (M + 1)⁻¹ *ᵥ w.ofLp
            = (M + 1) *ᵥ ((M + 1)⁻¹ *ᵥ w.ofLp) := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
        _ = ((M + 1) * (M + 1)⁻¹) *ᵥ w.ofLp := by rw [Matrix.mulVec_mulVec]
        _ = 1 *ᵥ w.ofLp := by
              rw [Matrix.mul_nonsing_inv _
                ((Matrix.isUnit_iff_isUnit_det _).1 (hM.isUnit_add_one hK))]
        _ = w.ofLp := Matrix.one_mulVec _
    ext i
    exact congrFun hmul i
  have hsub : (WithLp.toLp 2 (cayleyElliptic M *ᵥ w) : EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d)) - ξ := by
    have hcw : cayleyElliptic M *ᵥ w.ofLp =
        M *ᵥ ((M + 1)⁻¹ *ᵥ w.ofLp) - (M + 1)⁻¹ *ᵥ w.ofLp := by
      rw [cayleyElliptic_def, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    exact congrFun hcw i
  rw [hsub]
  simpa [hsum] using hM.norm_mulVec_sub_le hK ξ

/-- If $M \colon X \to \mathbb{R}^{d \times d}$ is measurable, then $x \mapsto (M(x) + I)^{-1}$ is
measurable. -/
theorem measurable_inv_add_one {X : Type*} [MeasurableSpace X]
    {M : X → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M) :
    Measurable (fun x ↦ (M x + 1)⁻¹) := by
  have hadd : Measurable (fun x ↦ M x + 1) := by
    rw [Matrix.measurable_iff]
    intro i j
    exact hM.eval_matrix.add measurable_const
  exact hadd.inv

/-- If $M \colon X \to \mathbb{R}^{d \times d}$ is measurable, then its elliptic Cayley transform
$x \mapsto (M(x) - I)(M(x) + I)^{-1}$ is measurable. -/
theorem measurable_cayleyElliptic {X : Type*} [MeasurableSpace X]
    {M : X → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M) :
    Measurable (fun x ↦ cayleyElliptic (M x)) := by
  have hsub : Measurable (fun x ↦ M x - 1) := by
    rw [Matrix.measurable_iff]
    intro i j
    exact hM.eval_matrix.sub measurable_const
  simp_rw [cayleyElliptic_def]
  exact hsub.mul (measurable_inv_add_one hM)

end EllipticMatrix

end EllipticPDE
