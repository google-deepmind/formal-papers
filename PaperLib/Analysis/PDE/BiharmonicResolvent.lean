module

public import PaperLib.Analysis.PDE.BiharmonicCalderonZygmund
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# All-Exponent `Lᵖ` and `C₀` Biharmonic Resolvent Operators

This module develops the resolvent theory of the constant-coefficient biharmonic operator `Δ²` on
a finite-dimensional real inner product space `E` for all exponents `1 ≤ p ≤ ∞` and on `C₀(E, ℂ)`,
extending the Fourier multiplier `(Δ² + λ)⁻¹` from Schwartz space to `Lᵖ(E, ℂ)` (`1 ≤ p < ∞`)
and `C₀(E, ℂ)` with uniform sectorial operator-norm bounds `‖R(λ)‖ ≤ C(E) / ‖λ‖`.

## Main declarations

- `TauCeti.PDE.hasTemperateGrowth_inv_biharmonic_add`,
  `TauCeti.PDE.biharmonicResolventSchwartz`,
  `TauCeti.PDE.laplacian_laplacian_biharmonicResolventSchwartz_add`,
  `TauCeti.PDE.biharmonicResolventSchwartz_laplacian_laplacian_add`,
  `TauCeti.PDE.biharmonicResolventSchwartzReal`:
  Schwartz-space sectorial resolvent `(Δ² + λ)⁻¹` for `0 ≤ λ.re`, `λ ≠ 0` (and its real
  counterpart for `λ > 0`), with exact two-sided inverse identities.
- `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_all_p`,
  `TauCeti.PDE.exists_eLpNorm_biharmonic_resolvent_all_p`,
  `TauCeti.PDE.exists_eLpNorm_biharmonic_resolvent_all_p_real`:
  uniform all-exponent (`1 ≤ p ≤ ∞`) sectorial resolvent bounds on Schwartz space, controlling
  `‖λ‖^{1 - k/4} ‖Dᵏ u‖_p` (`k ≤ 3`) and `‖Δ² u‖_p` by `C(E) ‖Δ² u + λ u‖_p`.
- `TauCeti.PDE.biharmonicResolventLp`, `TauCeti.PDE.opNorm_biharmonicResolventLp_le`,
  `TauCeti.PDE.integral_laplacian_laplacian_smul_biharmonicResolventLp`,
  `TauCeti.PDE.eq_biharmonicResolventLp_of_forall_integral`,
  `TauCeti.PDE.biharmonicResolventZeroAtInfty`,
  `TauCeti.PDE.opNorm_biharmonicResolventZeroAtInfty_le`:
  bounded extensions of `(Δ² + λ)⁻¹` to `Lᵖ(E, ℂ)` (`1 ≤ p < ∞`) and `C₀(E, ℂ)` with operator-norm
  bound `‖R(λ)‖ ≤ C(E) / ‖λ‖`, plus the distributional identity and uniqueness.
- `TauCeti.PDE.biharmonicResolventSchwartz_gaussian_ne_zero`,
  `TauCeti.PDE.biharmonic_symbol_neg_one_vanishes`:
  nontrivial positive Gaussian witness and sharpness witness at `λ = -1`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter FourierTransform InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal FourierTransform LineDeriv NNReal Real
  RealInnerProductSpace SchwartzMap Topology

/-! ### Part 1: Uniform Bracket Bounds and Schwartz-Space Biharmonic Resolvent -/

section SymbolBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth angle parametrization mapping `ℝ` into `[-π/2, π/2]` surjectively on `[-π/2, π/2]`. -/
private def resUnit (s : ℝ) : ℂ := Complex.exp (((π / 2 * Real.sin s : ℝ) : ℂ) * Complex.I)

private lemma resUnit_re_nonneg (s : ℝ) : 0 ≤ (resUnit s).re := by
  simpa only [resUnit, Complex.exp_ofReal_mul_I_re] using
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.neg_one_le_sin s, Real.pi_pos],
      by nlinarith [Real.sin_le_one s, Real.pi_pos]⟩

private lemma resUnit_surj {u : ℂ} (hu : ‖u‖ = 1) (hre : 0 ≤ u.re) :
    ∃ s ∈ Icc (-(π / 2)) (π / 2), resUnit s = u := by
  have him : u.im ∈ Icc (-1 : ℝ) 1 := by
    have h1 := Complex.abs_im_le_norm u; rw [hu] at h1; exact abs_le.1 h1
  set θ : ℝ := Real.arcsin u.im
  have hθ : θ / (π / 2) ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ (by positivity)).2 (by linarith [Real.neg_pi_div_two_le_arcsin u.im]),
      (div_le_iff₀ (by positivity)).2 (by linarith [Real.arcsin_le_pi_div_two u.im])⟩
  refine ⟨Real.arcsin (θ / (π / 2)),
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩, Complex.ext ?_ ?_⟩
  · have hs : π / 2 * Real.sin (Real.arcsin (θ / (π / 2))) = θ := by
      rw [Real.sin_arcsin hθ.1 hθ.2]; field_simp [Real.pi_ne_zero]
    rw [resUnit, hs, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
    have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Complex.normSq_apply u
      rw [Complex.normSq_eq_norm_sq, hu, one_pow] at this; linarith
    rw [show 1 - u.im ^ 2 = u.re ^ 2 by linarith, Real.sqrt_sq hre]
  · have hs : π / 2 * Real.sin (Real.arcsin (θ / (π / 2))) = θ := by
      rw [Real.sin_arcsin hθ.1 hθ.2]; field_simp [Real.pi_ne_zero]
    rw [resUnit, hs, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin him.1 him.2]

omit [FiniteDimensional ℝ E] in
/-- Slice derivative formula for `y ↦ f (a + ι y)` on an open set `U`. -/
private lemma iteratedFDeriv_slice_open {W G : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set W} (hU : IsOpen U) {f : W → G} (hf : ContDiffOn ℝ ∞ f U) (ι : E →L[ℝ] W) (a : W)
    {y : E} (hy : a + ι y ∈ U) (m : ℕ) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun z : E ↦ f (a + ι z)) y w =
      iteratedFDeriv ℝ m f (a + ι y) (fun i ↦ ι (w i)) := by
  set Vset : Set E := (fun z ↦ a + ι z) ⁻¹' U
  have hVopen : IsOpen Vset := hU.preimage (continuous_const.add ι.continuous)
  have hshift_U : IsOpen ((fun z : W ↦ a + z) ⁻¹' U) :=
    hU.preimage (continuous_const.add continuous_id)
  have hf_shift : ContDiffOn ℝ ∞ (fun z : W ↦ f (a + z)) ((fun z : W ↦ a + z) ⁻¹' U) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz ↦ hz
  have key := ι.iteratedFDerivWithin_comp_right hf_shift hshift_U.uniqueDiffOn hVopen.uniqueDiffOn
    (x := y) hy (i := m) (mod_cast le_top)
  rw [show ι ⁻¹' ((fun z : W ↦ a + z) ⁻¹' U) = Vset from rfl,
    iteratedFDerivWithin_of_isOpen m hVopen hy,
    iteratedFDerivWithin_of_isOpen (x := ι y) m hshift_U hy] at key
  simpa [Function.comp_def, iteratedFDeriv_comp_add_left (f := f) m a (ι y)] using
    congrArg (fun M ↦ M w) key

/-- **Uniform bracket symbol bounds of order `k - 4`** for `biharmonicResolventSymbol v u` over
all unit-norm sectorial parameters `0 ≤ u.re`, `‖u‖ = 1`, proved directly via homogeneity of
`(s, (t, ξ)) ↦ (∏ j, (2π i) ⟪ξ, v j⟫) / ((2π ‖ξ‖)⁴ + t⁴ resUnit s)` of degree `k - 4`. -/
private lemma exists_norm_iteratedFDeriv_biharmonicResolventSymbol_unit_bracket_le {k : ℕ}
    (v : Fin k → E) (m : ℕ) :
    ∃ C : ℝ, ∀ {u : ℂ}, 0 ≤ u.re → ‖u‖ = 1 → ∀ ξ : E,
      ‖iteratedFDeriv ℝ m (biharmonicResolventSymbol v u) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) := by
  let H : ℝ × (ℝ × E) → ℂ := fun p ↦
    (∏ j : Fin k, (2 * π * Complex.I) * (⟪p.2.2, v j⟫ : ℂ)) /
      ((((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ) + ((p.2.1 ^ 4 : ℝ) : ℂ) * resUnit p.1)
  have hU : IsOpen {p : ℝ × (ℝ × E) | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hH_cd : ContDiffOn ℝ ∞ H {p : ℝ × (ℝ × E) | p.2 ≠ 0} := by
    have hnum : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × E) ↦
        ∏ j : Fin k, (2 * π * Complex.I) * (⟪p.2.2, v j⟫ : ℂ)) :=
      contDiff_prod fun j _ ↦ contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.comp contDiff_snd).inner ℝ contDiff_const))
    have hden : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × E) ↦
        ((((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ) + ((p.2.1 ^ 4 : ℝ) : ℂ) * resUnit p.1)) := by
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × E) ↦ (((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ)) := by
        rw [show (fun p : ℝ × (ℝ × E) ↦ (((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ)) =
            fun p ↦ (((2 * π) ^ 4 * (‖p.2.2‖ ^ 2) ^ 2 : ℝ) : ℂ) from
            funext fun _ ↦ by congr 1; ring]
        exact Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)).pow 2))
      have h2 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × E) ↦ ((p.2.1 ^ 4 : ℝ) : ℂ) * resUnit p.1) :=
        (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow 4)).mul
          (Complex.contDiff_exp.comp
            ((Complex.ofRealCLM.contDiff.comp
              (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).mul contDiff_const))
      exact h1.add h2
    have hden_ne : ∀ p ∈ {p : ℝ × (ℝ × E) | p.2 ≠ 0},
        ((((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ) + ((p.2.1 ^ 4 : ℝ) : ℂ) * resUnit p.1) ≠ 0 := by
      intro p hp
      have hne : (2 * π * ‖p.2.2‖) ^ 4 ≠ 0 ∨ ((p.2.1 ^ 4 : ℝ) : ℂ) * resUnit p.1 ≠ 0 := by
        by_cases hξ : p.2.2 = 0
        · right; exact mul_ne_zero (Complex.ofReal_ne_zero.2
            (pow_ne_zero 4 fun ht0 ↦ hp (Prod.ext ht0 hξ))) (Complex.exp_ne_zero _)
        · left; exact pow_ne_zero 4 (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 hξ))
      exact add_sectorial_ne_zero (by positivity)
        (by rw [Complex.re_ofReal_mul]; exact mul_nonneg (by positivity) (resUnit_re_nonneg p.1))
        hne
    intro p hp
    have hinv_cd : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × E) ↦
        ((((2 * π * ‖q.2.2‖) ^ 4 : ℝ) : ℂ) + ((q.2.1 ^ 4 : ℝ) : ℂ) * resUnit q.1)⁻¹) p :=
      (contDiffAt_inv (𝕜 := ℝ) (𝕜' := ℂ) (hden_ne p hp)).comp p hden.contDiffAt
    have hmul := (hnum.contDiffAt.mul hinv_cd).contDiffWithinAt (s := {p : ℝ × (ℝ × E) | p.2 ≠ 0})
    exact hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [H, div_eq_mul_inv])
      (by simp [H, div_eq_mul_inv])
  have hhom : ∀ s (z : ℝ × E), z ≠ 0 → ∀ r : ℝ, 0 < r →
      H (s, r • z) = r ^ ((k : ℝ) - 4) • H (s, z) := fun s ⟨t, ξ⟩ _ r hr ↦ by
    have hnum : (∏ j : Fin k, (2 * π * Complex.I) * (⟪r • ξ, v j⟫ : ℂ)) =
        ((r ^ k : ℝ) : ℂ) * ∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ) := by
      simp_rw [inner_smul_left, RCLike.conj_to_real, Complex.ofReal_mul, mul_left_comm _ (r : ℂ),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Complex.ofReal_pow]
    have hden : (((2 * π * ‖r • ξ‖) ^ 4 : ℝ) : ℂ) + (((r * t) ^ 4 : ℝ) : ℂ) * resUnit s =
        ((r ^ 4 : ℝ) : ℂ) * ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + ((t ^ 4 : ℝ) : ℂ) * resUnit s) := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]; push_cast; ring
    have hrpow : (r ^ ((k : ℝ) - 4) : ℝ) = r ^ k / r ^ 4 := by
      rw [Real.rpow_sub hr, Real.rpow_natCast, show (4 : ℝ) = (4 : ℕ) by norm_num,
        Real.rpow_natCast]
    change (∏ j : Fin k, (2 * π * Complex.I) * (⟪r • ξ, v j⟫ : ℂ)) /
        ((((2 * π * ‖r • ξ‖) ^ 4 : ℝ) : ℂ) + (((r * t) ^ 4 : ℝ) : ℂ) * resUnit s) =
      (r ^ ((k : ℝ) - 4) : ℝ) • H (s, (t, ξ))
    rw [hnum, hden, Complex.real_smul, hrpow, Complex.ofReal_div]
    change _ = (((r ^ k : ℝ) : ℂ) / ((r ^ 4 : ℝ) : ℂ)) *
      ((∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) /
        ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + ((t ^ 4 : ℝ) : ℂ) * resUnit s))
    rw [div_mul_div_comm]
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le_of_smul_snd_eq
    (K := Icc (-(π / 2)) (π / 2)) isCompact_Icc hH_cd hhom (k := m) (mod_cast le_top)
  set P : ℝ := max ((1 / 2 : ℝ) ^ ((((k : ℝ) - 4) - m) / 2))
    ((1 : ℝ) ^ ((((k : ℝ) - 4) - m) / 2))
  refine ⟨C * P, fun {u} hre hu ξ ↦ ?_⟩
  obtain ⟨s, hs, hs_eq⟩ := resUnit_surj hu hre
  let ι : E →L[ℝ] ℝ × (ℝ × E) :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have heq : biharmonicResolventSymbol v u = fun y : E ↦ H ((s, ((1 : ℝ), (0 : E))) + ι y) := by
    ext y; simp [H, biharmonicResolventSymbol_def, hs_eq, hu, ι]
  have hnorm_pos : 0 < ‖((1 : ℝ), ξ)‖ := lt_of_lt_of_le (by simp) (le_max_left ‖(1 : ℝ)‖ ‖ξ‖)
  have hcomp : (1 / 2 : ℝ) * ‖((1 : ℝ), ξ)‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧
      1 + ‖ξ‖ ^ 2 ≤ 1 * (2 * ‖((1 : ℝ), ξ)‖ ^ 2) := by
    rw [Prod.norm_def, norm_one]
    have hsq : max 1 ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
      rcases le_total 1 ‖ξ‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith [sq_nonneg ‖ξ‖]
    have hsq2 : 1 + ‖ξ‖ ^ 2 ≤ 2 * max 1 ‖ξ‖ ^ 2 := by
      have h1 : (1 : ℝ) ≤ max 1 ‖ξ‖ ^ 2 := by
        nlinarith [le_max_left (1 : ℝ) ‖ξ‖]
      have h2 : ‖ξ‖ ^ 2 ≤ max 1 ‖ξ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖ξ‖) 2
      linarith
    exact ⟨by linarith, by linarith⟩
  have hrpow_le : ‖((1 : ℝ), ξ)‖ ^ (((k : ℝ) - 4) - m) ≤
      P * (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) := by
    have h12 : (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ≤ ‖((1 : ℝ), ξ)‖ ^ 2 ∧
        ‖((1 : ℝ), ξ)‖ ^ 2 ≤ 1 * (1 + ‖ξ‖ ^ 2) := by
      refine ⟨by linarith [hcomp.2], ?_⟩
      rw [Prod.norm_def, norm_one]
      have hsq : max 1 ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
        rcases le_total 1 ‖ξ‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith [sq_nonneg ‖ξ‖]
      linarith
    have h_eq1 : ‖((1 : ℝ), ξ)‖ ^ (((k : ℝ) - 4) - m) =
        (‖((1 : ℝ), ξ)‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
    rw [h_eq1]
    rcases le_total 0 ((((k : ℝ) - 4) - m) / 2) with hpos | hneg
    · calc (‖((1 : ℝ), ξ)‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2)
          ≤ (1 * (1 + ‖ξ‖ ^ 2)) ^ ((((k : ℝ) - 4) - m) / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) h12.2 hpos
        _ = (1 : ℝ) ^ ((((k : ℝ) - 4) - m) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) :=
            Real.mul_rpow zero_le_one (by positivity)
        _ ≤ P * (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) := by
            gcongr; exact le_max_right _ _
    · calc (‖((1 : ℝ), ξ)‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2)
          ≤ ((1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2)) ^ ((((k : ℝ) - 4) - m) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h12.1 hneg
        _ = (1 / 2 : ℝ) ^ ((((k : ℝ) - 4) - m) / 2) *
              (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ P * (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) := by
            gcongr; exact le_max_left _ _
  have hP0 : 0 ≤ P := le_max_of_le_right (by positivity)
  rw [heq]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  have hmem : (s, ((1 : ℝ), (0 : E))) + ι ξ ∈ {p : ℝ × (ℝ × E) | p.2 ≠ 0} := by simp [ι]
  rw [iteratedFDeriv_slice_open hU hH_cd ι (s, ((1 : ℝ), (0 : E))) hmem m w,
    show (s, ((1 : ℝ), (0 : E))) + ι ξ = (s, ((1 : ℝ), ξ)) by simp [ι]]
  have hstep := hC s hs ((1 : ℝ), ξ) (fun h ↦ one_ne_zero (congrArg Prod.fst h)) (fun i ↦ ι (w i))
  have hprod : ∏ i : Fin m, ‖((ι (w i)).1, ‖((1 : ℝ), ξ)‖⁻¹ • (ι (w i)).2)‖ =
      ‖((1 : ℝ), ξ)‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by
    calc ∏ i : Fin m, ‖((ι (w i)).1, ‖((1 : ℝ), ξ)‖⁻¹ • (ι (w i)).2)‖
        = ∏ i : Fin m, (‖((1 : ℝ), ξ)‖⁻¹ * ‖w i‖) := Finset.prod_congr rfl fun i _ ↦ by
          change max ‖(0 : ℝ)‖ ‖‖((1 : ℝ), ξ)‖⁻¹ • ((0 : ℝ), w i)‖ = _
          rw [norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
            show ‖((0 : ℝ), w i)‖ = ‖w i‖ by simp [Prod.norm_def],
            max_eq_right (by positivity)]
      _ = ‖((1 : ℝ), ξ)‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod] at hstep
  have hrpow_sub : ‖((1 : ℝ), ξ)‖ ^ (((k : ℝ) - 4) - m) =
      ‖((1 : ℝ), ξ)‖ ^ ((k : ℝ) - 4) * ‖((1 : ℝ), ξ)‖⁻¹ ^ m := by
    rw [Real.rpow_sub hnorm_pos, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  calc ‖iteratedFDeriv ℝ m H (s, ((1 : ℝ), ξ)) (fun i ↦ ι (w i))‖
      ≤ C * (‖((1 : ℝ), ξ)‖ ^ ((k : ℝ) - 4) * ‖((1 : ℝ), ξ)‖⁻¹ ^ m) * ∏ i, ‖w i‖ := by
        linarith [hstep]
    _ = C * ‖((1 : ℝ), ξ)‖ ^ (((k : ℝ) - 4) - m) * ∏ i, ‖w i‖ := by
        rw [hrpow_sub]
    _ ≤ C * (P * (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2)) * ∏ i, ‖w i‖ := by
        have : 0 ≤ ∏ i : Fin m, ‖w i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        gcongr
    _ = C * P * (1 + ‖ξ‖ ^ 2) ^ ((((k : ℝ) - 4) - m) / 2) * ∏ i, ‖w i‖ := by ring

/-- **Temperate growth of `biharmonicResolventSymbol v lam`** for `k ≤ 4`, `0 ≤ lam.re`,
`lam ≠ 0`. -/
theorem hasTemperateGrowth_biharmonicResolventSymbol {k : ℕ} (hk : k ≤ 4) (v : Fin k → E)
    {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) :
    (biharmonicResolventSymbol v lam).HasTemperateGrowth := by
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  set u₀ : ℂ := ((‖lam‖ : ℝ)⁻¹ : ℝ) • lam
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  have hu₀_re : 0 ≤ u₀.re := by
    simp only [u₀, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 hr.le) hre
  have hunit_tg : (biharmonicResolventSymbol v u₀).HasTemperateGrowth := by
    refine ⟨contDiff_biharmonicResolventSymbol v hu₀_re (norm_pos_iff.1 (by linarith)), fun n ↦ ?_⟩
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_biharmonicResolventSymbol_unit_bracket_le v n
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    exact ⟨0, max C 0, fun x ↦ by
      simpa using (hC hu₀_re hu₀_norm x).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
            (le_add_of_nonneg_right (sq_nonneg _)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (le_max_right C 0)).trans_eq (mul_one _)))⟩
  rw [show biharmonicResolventSymbol v lam = biharmonicResolventSymbol v u₀ ∘
      ((‖lam‖ ^ (-(1 / 4 : ℝ)) : ℝ) • ContinuousLinearMap.id ℝ E) from
      funext fun ξ ↦ biharmonicResolventSymbol_eq_rescaled v hlam ξ]
  exact hunit_tg.comp ((‖lam‖ ^ (-(1 / 4 : ℝ)) : ℝ) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth

/-- **Temperate growth of the sectorial biharmonic resolvent symbol.** For every `lam : ℂ` with
`0 ≤ lam.re` and `lam ≠ 0`, `ξ ↦ ((2π ‖ξ‖)⁴ + lam)⁻¹` has temperate growth. -/
theorem hasTemperateGrowth_inv_biharmonic_add {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) :
    (fun ξ : E ↦ ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam)⁻¹).HasTemperateGrowth := by
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  have h0 := hasTemperateGrowth_biharmonicResolventSymbol (E := E) (k := 0) (by omega) Fin.elim0
    hre hlam
  rw [show (fun ξ : E ↦ ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam)⁻¹) =
      (fun _ : E ↦ ((‖lam‖ : ℂ)⁻¹)) * biharmonicResolventSymbol (Fin.elim0 : Fin 0 → E) lam from
      funext fun ξ ↦ by
        simp [biharmonicResolventSymbol_def, div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')]]
  exact (Function.HasTemperateGrowth.const _).mul h0

end SymbolBounds

section SchwartzResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equality of Schwartz functions from pointwise equality of their Fourier transforms. -/
private lemma schwartz_eq_of_fourier_eq {u v : 𝓢(E, ℂ)} (h : ∀ ξ : E, 𝓕 u ξ = 𝓕 v ξ) : u = v := by
  have hF : 𝓕 u = 𝓕 v := by ext ξ; exact h ξ
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ hF

/-- The **Schwartz-space sectorial biharmonic resolvent** `(Δ² + λ)⁻¹ : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)`,
defined as the Fourier multiplier with symbol `ξ ↦ ((2π ‖ξ‖)⁴ + λ)⁻¹`. -/
def biharmonicResolventSchwartz (lam : ℂ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam)⁻¹)

theorem biharmonicResolventSchwartz_def (lam : ℂ) :
    biharmonicResolventSchwartz (E := E) lam =
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ : E ↦ ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam)⁻¹) := rfl

/-- Fourier transform of `biharmonicResolventSchwartz lam f` for `0 ≤ lam.re`, `lam ≠ 0`. -/
theorem fourier_biharmonicResolventSchwartz_apply {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0)
    (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (biharmonicResolventSchwartz lam f) ξ =
      ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam)⁻¹ * 𝓕 f ξ := by
  rw [biharmonicResolventSchwartz_def, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_inv_biharmonic_add hre hlam),
    smul_eq_mul]

/-- Right-inverse identity on `𝓢(E, ℂ)`: `Δ² (R(λ) f) + λ • R(λ) f = f`. -/
@[simp]
theorem laplacian_laplacian_biharmonicResolventSchwartz_add {lam : ℂ} (hre : 0 ≤ lam.re)
    (hlam : lam ≠ 0) (f : 𝓢(E, ℂ)) :
    Δ (Δ (biharmonicResolventSchwartz lam f)) + lam • biharmonicResolventSchwartz lam f = f := by
  refine schwartz_eq_of_fourier_eq fun ξ ↦ ?_
  have hne : ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam) ≠ 0 :=
    add_sectorial_ne_zero (by positivity) hre (Or.inr hlam)
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply, smul_apply,
    fourier_laplacian_laplacian_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    fourier_biharmonicResolventSchwartz_apply hre hlam]
  simp only [smul_eq_mul]
  rw [show (2 * π) ^ 4 * ‖ξ‖ ^ 4 = (2 * π * ‖ξ‖) ^ 4 by ring, ← add_mul, ← mul_assoc]
  exact (congrArg (· * 𝓕 f ξ) (mul_inv_cancel₀ hne)).trans (one_mul _)

/-- Left-inverse identity on `𝓢(E, ℂ)`: `R(λ) (Δ² u + λ • u) = u`. -/
@[simp]
theorem biharmonicResolventSchwartz_laplacian_laplacian_add {lam : ℂ} (hre : 0 ≤ lam.re)
    (hlam : lam ≠ 0) (u : 𝓢(E, ℂ)) :
    biharmonicResolventSchwartz lam (Δ (Δ u) + lam • u) = u := by
  refine schwartz_eq_of_fourier_eq fun ξ ↦ ?_
  have hne : ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam) ≠ 0 :=
    add_sectorial_ne_zero (by positivity) hre (Or.inr hlam)
  rw [fourier_biharmonicResolventSchwartz_apply hre hlam, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, add_apply, smul_apply, fourier_laplacian_laplacian_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_eq_mul]
  rw [show (2 * π) ^ 4 * ‖ξ‖ ^ 4 = (2 * π * ‖ξ‖) ^ 4 by ring, ← add_mul, ← mul_assoc]
  exact (congrArg (· * 𝓕 u ξ) (inv_mul_cancel₀ hne)).trans (one_mul _)

/-- The **real Schwartz-space biharmonic resolvent** `(Δ² + λ)⁻¹ : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℝ)` for
real `λ > 0`, obtained by complexification and taking real parts. -/
def biharmonicResolventSchwartzReal (lam : ℝ) : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℝ) :=
  (SchwartzMap.postcompCLM Complex.reCLM).comp
    (((biharmonicResolventSchwartz (E := E) (lam : ℂ)).restrictScalars ℝ).comp
      (SchwartzMap.postcompCLM Complex.ofRealCLM))

theorem biharmonicResolventSchwartzReal_def (lam : ℝ) (f : 𝓢(E, ℝ)) :
    biharmonicResolventSchwartzReal lam f =
      (biharmonicResolventSchwartz (lam : ℂ) (f.postcompCLM Complex.ofRealCLM)).postcompCLM
        Complex.reCLM := rfl

/-- Right-inverse identity on `𝓢(E, ℝ)` for `lam > 0`. -/
@[simp]
theorem laplacian_laplacian_biharmonicResolventSchwartzReal_add {lam : ℝ} (hlam : 0 < lam)
    (f : 𝓢(E, ℝ)) :
    Δ (Δ (biharmonicResolventSchwartzReal lam f)) +
      lam • biharmonicResolventSchwartzReal lam f = f := by
  have hc := congrArg (SchwartzMap.postcompCLM Complex.reCLM)
    (laplacian_laplacian_biharmonicResolventSchwartz_add (by simpa using hlam.le)
      (Complex.ofReal_ne_zero.2 hlam.ne') (f.postcompCLM Complex.ofRealCLM))
  ext x
  have hre_smul : ∀ (g : 𝓢(E, ℂ)),
      SchwartzMap.postcompCLM Complex.reCLM ((lam : ℂ) • g) =
        lam • SchwartzMap.postcompCLM Complex.reCLM g := fun g ↦ by
    ext y; simp [SchwartzMap.postcompCLM_apply]
  simpa only [biharmonicResolventSchwartzReal_def, map_add, SchwartzMap.laplacian_postcompCLM,
    hre_smul, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_re] using congrFun (congrArg DFunLike.coe hc) x

/-- Left-inverse identity on `𝓢(E, ℝ)` for `lam > 0`. -/
@[simp]
theorem biharmonicResolventSchwartzReal_laplacian_laplacian_add {lam : ℝ} (hlam : 0 < lam)
    (u : 𝓢(E, ℝ)) :
    biharmonicResolventSchwartzReal lam (Δ (Δ u) + lam • u) = u := by
  have hpost : (Δ (Δ u) + lam • u).postcompCLM Complex.ofRealCLM =
      Δ (Δ (u.postcompCLM Complex.ofRealCLM)) +
        (lam : ℂ) • u.postcompCLM Complex.ofRealCLM := by
    ext x
    simp only [map_add, SchwartzMap.laplacian_postcompCLM, add_apply, SchwartzMap.postcompCLM_apply,
      smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [biharmonicResolventSchwartzReal_def, hpost,
    biharmonicResolventSchwartz_laplacian_laplacian_add (by simpa using hlam.le)
      (Complex.ofReal_ne_zero.2 hlam.ne')]
  ext x; simp [SchwartzMap.postcompCLM_apply]

end SchwartzResolvent

/-! ### Part 2: Uniform All-Exponent (`1 ≤ p ≤ ∞`) Sectorial Resolvent Estimates -/

section AllExponentResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform `L¹`-kernel bound for a parametrized family of smooth symbols of order `-s < 0`:
if `m a` obeys order-`-s` bracket bounds uniformly for `a ∈ S`, then there exists `C : ℝ≥0`
independent of `a ∈ S` and `1 ≤ p ≤ ∞` such that `‖T_{m a} f‖_p ≤ C ‖f‖_p`. -/
private lemma exists_eLpNorm_fourierMultiplierCLM_param_le_of_bracket_symbol
    {ι : Type*} {S : Set ι} {m : ι → E → ℂ} {s : ℝ} (hs : 0 < s)
    (hm_cd : ∀ a ∈ S, ContDiff ℝ ∞ (m a)) (hm_tg : ∀ a ∈ S, (m a).HasTemperateGrowth)
    (hmb : ∀ k : ℕ, ∃ C, ∀ a ∈ S, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (m a) ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (((-s) - k) / 2)) :
    ∃ C : ℝ≥0, ∀ a ∈ S, ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ f : 𝓢(E, ℂ),
      eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ (m a) f) p volume ≤
        C * eLpNorm f p volume := by
  classical
  set d : ℕ := finrank ℝ E; set N : ℕ := d + 1
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set e := stdOrthonormalBasis ℝ E
  obtain ⟨C_L1, hC_L1_nonneg, hC_L1⟩ :=
    SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ) e
      (by omega : d < 2 * N)
  choose B hB0 hB using φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le
  choose Cm hCm using hmb
  have hsupp_comp : ∀ j : ℕ, ∀ ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j),
      (1 / 16 : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧
      1 + ‖ξ‖ ^ 2 ≤ (2 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := fun j ξ hξ ↦ by
    have hupper : ‖ξ‖ ≤ 2 ^ j := by
      simpa [φ] using mem_closedBall_zero_iff.1
        (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j hξ)
    have h1le : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
    refine ⟨?_, by linarith [pow_le_pow_left₀ (norm_nonneg _) hupper 2]⟩
    rcases j with _ | j
    · simp only [pow_zero, one_pow, mul_one]; linarith [sq_nonneg ‖ξ‖]
    · have hlo : 2 ^ j * (1 / 2 : ℝ) ≤ ‖ξ‖ := by
        simpa [φ] using (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j hξ).1
      have : (1 / 16 : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ 2 = (2 ^ j * (1 / 2 : ℝ)) ^ 2 := by
        rw [pow_succ]; ring
      linarith [pow_le_pow_left₀ (by positivity) hlo 2]
  have hψ_cd : ∀ j : ℕ, ContDiff ℝ (∞ : ℕ∞ω) (φ.inhomogeneousLittlewoodPaley j) := fun j ↦
    φ.contDiff_inhomogeneousLittlewoodPaley (n := (⊤ : ℕ∞)) j
  set P : ℕ → ℝ := fun i ↦
    max ((1 / 16 : ℝ) ^ (((-s) - i) / 2)) ((2 : ℝ) ^ (((-s) - i) / 2))
  have hP0 : ∀ i, 0 ≤ P i := fun i ↦ le_max_of_le_left (by positivity)
  set Sk : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (max (Cm (k - i)) 0 * P (k - i))
  have hSk0 : ∀ k, 0 ≤ Sk k := fun k ↦ Finset.sum_nonneg fun i _ ↦ by
    have := hB0 i; have := hP0 (k - i); positivity
  set K : ℝ := ∑ k ∈ Finset.range (N + 1), Sk k
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun k _ ↦ hSk0 k
  set M_L1 : ℝ := C_L1 * K; have hM_L1 : 0 ≤ M_L1 := mul_nonneg hC_L1_nonneg hK0
  have h2neg : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C_sum : ℝ := M_L1 / (1 - (2 : ℝ) ^ (-s))
  refine ⟨C_sum.toNNReal, fun a ha {p} hp f ↦ ?_⟩
  rw [ENNReal.ofNNReal_toNNReal]
  let σ : ℕ → 𝓢(E, ℂ) := fun j ↦
    ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).smul_right).toSchwartzMap
      ((hψ_cd j).smul (hm_cd a ha))
  have hσ_fun : ∀ j, (⇑(σ j) : E → ℂ) = fun y ↦ φ.inhomogeneousLittlewoodPaley j y • m a y :=
    fun j ↦ funext fun x ↦ HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hσ_supp : ∀ j, Function.support (σ j) ⊆ closedBall (0 : E) (2 ^ j) := fun j ξ hξ ↦ by
    simpa [φ] using φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j
      (subset_tsupport _ fun h0 ↦ hξ (by simp [hσ_fun, h0]))
  have hK : ∀ (j : ℕ), ∀ k ≤ N, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (σ j) ξ‖ ≤ K * ((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k := by
    intro j k hk ξ; have hR : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [hσ_fun j]
    by_cases hξ : ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j)
    · refine (norm_iteratedFDeriv_smul_le (hψ_cd j) (hm_cd a ha) ξ (mod_cast le_top)).trans ?_
      calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (φ.inhomogeneousLittlewoodPaley j) ξ‖ *
              ‖iteratedFDeriv ℝ (k - i) (m a) ξ‖
          ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * B i * (max (Cm (k - i)) 0 * P (k - i)) *
                (((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hmi : ‖iteratedFDeriv ℝ (k - i) (m a) ξ‖ ≤
                max (Cm (k - i)) 0 * (P (k - i) * ((2 : ℝ) ^ j) ^ ((-s) - (k - i : ℕ))) :=
              (hCm (k - i) a ha ξ).trans
                ((mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity)).trans
                  (mul_le_mul_of_nonneg_left
                    (TauCeti.one_add_norm_sq_rpow_le_max_mul_rpow (a := 1 / 16)
                      (b := 2) (by norm_num) hR (hsupp_comp j ξ hξ) ((-s) - (k - i : ℕ)))
                    (le_max_right _ 0)))
            have hpow : ((2 : ℝ) ^ j) ^ ((-s) - (k - i : ℕ)) / ((2 : ℝ) ^ j) ^ i =
                ((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k := by
              rw [Real.rpow_sub hR, Real.rpow_natCast, div_div, ← pow_add, Nat.sub_add_cancel hik]
            have := hB0 i; have := hP0 (k - i)
            calc (k.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (φ.inhomogeneousLittlewoodPaley j) ξ‖ *
                  ‖iteratedFDeriv ℝ (k - i) (m a) ξ‖
                ≤ (k.choose i : ℝ) * (B i / ((2 : ℝ) ^ j) ^ i) *
                    (max (Cm (k - i)) 0 *
                      (P (k - i) * ((2 : ℝ) ^ j) ^ ((-s) - (k - i : ℕ)))) := by
                  gcongr; exact hB i j ξ
              _ = _ := by rw [← hpow]; ring
        _ ≤ K * ((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k := by
            rw [← Finset.sum_mul, mul_div_assoc]; gcongr
            exact Finset.single_le_sum (fun l _ ↦ hSk0 l)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hξ
          ((tsupport_iteratedFDeriv_subset k).trans (tsupport_smul_subset_left _ _) h)),
        norm_zero]
      exact div_nonneg (mul_nonneg hK0 (by positivity)) (by positivity)
  have hL1 : ∀ j : ℕ, eLpNorm (⇑(𝓕⁻ (σ j) : 𝓢(E, ℂ)) : E → ℂ) 1 volume ≤
      ENNReal.ofReal (M_L1 * ((2 : ℝ) ^ (-s)) ^ j) := fun j ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (σ j)).continuous.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (𝓕⁻ (σ j)).integrable]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint : ∫ x, ‖𝓕⁻ (σ j) x‖ ≤ C_L1 * K * ((2 : ℝ) ^ j) ^ (-s) :=
      (hC_L1 (σ j) (by positivity) (hσ_supp j)
        (fun ξ ↦ by simpa [norm_iteratedFDeriv_zero] using hK j 0 (Nat.zero_le _) ξ)
        (fun i ξ ↦ by
          rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
            SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
          exact ((iteratedFDeriv ℝ N (σ j) ξ).le_opNorm _).trans (by
            simpa [e.orthonormal.1 i] using hK j N le_rfl ξ))).trans_eq (by ring)
    exact hint.trans_eq (by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) j, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm (-s)])
  have hsum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, M_L1 * ((2 : ℝ) ^ (-s)) ^ j ≤ C_sum := fun n ↦ by
    rw [← Finset.mul_sum, show C_sum = M_L1 * (1 - (2 : ℝ) ^ (-s))⁻¹ from div_eq_mul_inv _ _]
    exact mul_le_mul_of_nonneg_left (by
      simpa [tsum_geometric_of_lt_one (by positivity) h2neg] using
        (summable_geometric_of_lt_one (by positivity) h2neg).sum_le_tsum (Finset.range n)
          (fun _ _ ↦ by positivity)) hM_L1
  let S_n : ℕ → 𝓢(E, ℂ) := fun n ↦
    ∑ j ∈ Finset.range n, SchwartzMap.fourierMultiplierCLM ℂ (σ j) f
  have hSn_eq : ∀ n, S_n n = ∑ j ∈ Finset.range n,
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
        (SchwartzMap.fourierMultiplierCLM ℂ (m a) f) := fun n ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (F := ℂ)
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) (hm_tg a ha) f,
        show (⇑(σ j) : E → ℂ) = (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) * m a from
          funext fun ξ ↦ by rw [hσ_fun j]; exact Complex.real_smul]
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n ↦ ?_)
    (fun n ↦ (S_n n).continuous.aestronglyMeasurable)
    (SchwartzMap.fourierMultiplierCLM ℂ (m a) f).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦
      ((((BoundedContinuousFunction.evalCLM ℝ x).continuous).comp
        (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E ℂ).continuous).tendsto _).comp (by
          simpa only [← hSn_eq] using
            SchwartzMap.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley φ
              (SchwartzMap.fourierMultiplierCLM ℂ (m a) f)))
  rw [show (⇑(S_n n) : E → ℂ) =
    ∑ j ∈ Finset.range n, ⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ j) f) from by ext x; simp [S_n]]
  calc eLpNorm (∑ j ∈ Finset.range n,
          ⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ j) f)) p volume
      ≤ ∑ j ∈ Finset.range n,
          eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ (σ j) f) p volume := eLpNorm_sum_le hp
    _ ≤ ∑ j ∈ Finset.range n,
          ENNReal.ofReal (M_L1 * ((2 : ℝ) ^ (-s)) ^ j) * eLpNorm f p volume :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [show (⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ j) f) : E → ℂ) =
            ⇑(𝓕⁻ (σ j) : 𝓢(E, ℂ)) ⋆[lsmul ℂ ℂ, volume] ⇑f from funext fun x ↦ by
              rw [SchwartzMap.fourierMultiplierCLM_eq_convolution, SchwartzMap.convolution_apply]]
          refine (MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
            (μ := (volume : Measure E)) (lsmul ℂ ℂ) le_rfl hp (by simp)
            (𝓕⁻ (σ j)).continuous.aestronglyMeasurable f.continuous.aestronglyMeasurable).trans ?_
          calc ‖lsmul ℂ ℂ‖ₑ * eLpNorm (⇑(𝓕⁻ (σ j) : 𝓢(E, ℂ)) : E → ℂ) 1 volume *
                eLpNorm f p volume
              ≤ 1 * ENNReal.ofReal (M_L1 * ((2 : ℝ) ^ (-s)) ^ j) * eLpNorm f p volume := by
                gcongr
                · exact opENorm_lsmul_le
                · exact hL1 j
            _ = _ := by rw [one_mul]
    _ = ENNReal.ofReal (∑ j ∈ Finset.range n, M_L1 * ((2 : ℝ) ^ (-s)) ^ j) *
          eLpNorm f p volume := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    _ ≤ ENNReal.ofReal C_sum * eLpNorm f p volume := by gcongr; exact hsum_le n

/-- Dilation of a complex Schwartz function `x ↦ u (r⁻¹ • x)`. -/
private def dilateSchwartz (u : 𝓢(E, ℂ)) {r : ℝ} (hr : r ≠ 0) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr)) : E ≃L[ℝ] E) u

/-- Unit-scale all-exponent (`1 ≤ p ≤ ∞`) sectorial resolvent bound for a single order `k ≤ 3`
and all `u₀ : ℂ` with `0 ≤ u₀.re` and `‖u₀‖ = 1`. -/
private lemma exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_unit_all_p {k : ℕ} (hk : k ≤ 3) :
    ∃ C : ℝ≥0, ∀ {u₀ : ℂ}, 0 ≤ u₀.re → ‖u₀‖ = 1 → ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ u : 𝓢(E, ℂ),
      eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) p volume ≤
        C * eLpNorm (⇑(Δ (Δ u) + u₀ • u : 𝓢(E, ℂ))) p volume := by
  set b := stdOrthonormalBasis ℝ E
  set S : Set ℂ := {u₀ : ℂ | 0 ≤ u₀.re ∧ ‖u₀‖ = 1}
  have hs : (0 : ℝ) < 4 - (k : ℝ) := by
    have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    linarith
  have hdir : ∀ r : Fin k → Fin (finrank ℝ E), ∃ C : ℝ≥0, ∀ {u₀ : ℂ}, 0 ≤ u₀.re → ‖u₀‖ = 1 →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ u : 𝓢(E, ℂ),
        eLpNorm (⇑(∂^{fun j ↦ b (r j)} u : 𝓢(E, ℂ))) p volume ≤
          C * eLpNorm (⇑(Δ (Δ u) + u₀ • u : 𝓢(E, ℂ))) p volume := fun r ↦ by
    obtain ⟨C, hC⟩ := exists_eLpNorm_fourierMultiplierCLM_param_le_of_bracket_symbol (E := E)
      (S := S) (m := fun u₀ ↦ biharmonicResolventSymbol (fun j ↦ b (r j)) u₀)
      (s := 4 - (k : ℝ)) hs
      (fun u₀ hu₀ ↦ contDiff_biharmonicResolventSymbol _ hu₀.1
        (norm_pos_iff.1 (by linarith [hu₀.2])))
      (fun u₀ hu₀ ↦ hasTemperateGrowth_biharmonicResolventSymbol (by omega) _ hu₀.1
        (norm_pos_iff.1 (by linarith [hu₀.2])))
      (fun m ↦ by
        obtain ⟨C', hC'⟩ := exists_norm_iteratedFDeriv_biharmonicResolventSymbol_unit_bracket_le
          (E := E) (fun j ↦ b (r j)) m
        exact ⟨C', fun u₀ hu₀ ξ ↦ (hC' hu₀.1 hu₀.2 ξ).trans_eq (by ring_nf)⟩)
    refine ⟨C, fun {u₀} hre hu₀ {p} hp u ↦ ?_⟩
    have hne : u₀ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hident : ∂^{fun j ↦ b (r j)} u =
        SchwartzMap.fourierMultiplierCLM ℂ (biharmonicResolventSymbol (fun j ↦ b (r j)) u₀)
          (Δ (Δ u) + u₀ • u) := by
      refine schwartz_eq_of_fourier_eq fun ξ ↦ ?_
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply
          (hasTemperateGrowth_biharmonicResolventSymbol (by omega) _ hre hne)]
      simpa [hu₀] using fourier_smul_iteratedLineDerivOp_eq_biharmonicResolventSymbol
        (fun j ↦ b (r j)) hre hne u ξ
    rw [hident]; exact hC u₀ ⟨hre, hu₀⟩ hp (Δ (Δ u) + u₀ • u)
  choose Cr hCr using hdir
  refine ⟨∑ r, Cr r, fun {u₀} hre hu₀ {p} hp u ↦ ?_⟩
  set D : (Fin k → Fin (finrank ℝ E)) → 𝓢(E, ℂ) := fun r ↦ ∂^{fun j ↦ b (r j)} u
  calc eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) p volume
      ≤ eLpNorm (∑ r, fun x ↦ ‖D r x‖) p volume := by
        refine eLpNorm_mono_real
          ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable fun x ↦ ?_
        rw [Finset.sum_apply]
        refine ((iteratedFDeriv ℝ k (u : E → ℂ) x).opNorm_le_sum_norm_apply_orthonormalBasis
          (fun _ ↦ b)).trans_eq (Finset.sum_congr (by ext; simp) fun r _ ↦ ?_)
        rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    _ ≤ ∑ r, eLpNorm (fun x ↦ ‖D r x‖) p volume := eLpNorm_sum_le hp
    _ ≤ ∑ r, (Cr r : ℝ≥0∞) * eLpNorm (⇑(Δ (Δ u) + u₀ • u : 𝓢(E, ℂ))) p volume :=
        Finset.sum_le_sum fun r _ ↦
          (eLpNorm_norm _ (D r).continuous.aestronglyMeasurable).trans_le (hCr r hre hu₀ hp u)
    _ = ((∑ r, Cr r : ℝ≥0) : ℝ≥0∞) * eLpNorm (⇑(Δ (Δ u) + u₀ • u : 𝓢(E, ℂ))) p volume := by
        rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]

/-- **All-exponent (`1 ≤ p ≤ ∞`) uniform sectorial resolvent bound for `Dᵏ u` (`k ≤ 3`).** -/
theorem exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_all_p {k : ℕ} (hk : k ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℂ}, 0 ≤ lam.re → lam ≠ 0 → ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ u : 𝓢(E, ℂ),
      ENNReal.ofReal (‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4)) *
          eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) p volume ≤
        ENNReal.ofReal C * eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_unit_all_p (E := E) hk
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun {lam} hre hlam {p} hp u ↦ ?_⟩
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  set u₀ : ℂ := ((‖lam‖ : ℝ)⁻¹ : ℝ) • lam
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  have hu₀_re : 0 ≤ u₀.re := by
    simp only [u₀, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 hr.le) hre
  set r : ℝ := ‖lam‖ ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hr _
  have hr4 : r ^ 4 = ‖lam‖ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have hrk : r ^ (-((k : ℝ))) * ‖lam‖ = ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) := by
    calc r ^ (-((k : ℝ))) * ‖lam‖
        = ‖lam‖ ^ ((1 / 4 : ℝ) * -((k : ℝ))) * ‖lam‖ ^ (1 : ℝ) := by
          rw [← Real.rpow_mul hr.le, Real.rpow_one]
      _ = ‖lam‖ ^ ((1 / 4 : ℝ) * -((k : ℝ)) + 1) := (Real.rpow_add hr _ _).symm
      _ = ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) := by congr 1; ring
  have hlam_eq : lam = (r ^ 4 : ℝ) • u₀ := by
    rw [hr4, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  set v : 𝓢(E, ℂ) := dilateSchwartz u hr_pos.ne'
  have hv_coe : (v : E → ℂ) = fun x ↦ u (r⁻¹ • x) := by ext x; simp [v, dilateSchwartz]
  have hstep := hC₀ hu₀_re hu₀_norm hp v
  have hscale_lhs : eLpNorm (iteratedFDeriv ℝ k (v : E → ℂ)) p volume =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - k)) *
        eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) p volume := by
    rw [hv_coe, Measure.eLpNorm_iteratedFDeriv_comp_inv_smul volume (u.smooth k) hr_pos.ne' p,
      abs_of_pos hr_pos]
  have hΔv : ⇑(Δ (Δ v) + u₀ • v : 𝓢(E, ℂ)) =
      (r⁻¹ ^ 4 : ℝ) • fun x ↦ (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) (r⁻¹ • x) := by
    ext x
    have hΔ2 : ⇑(Δ (Δ v) : 𝓢(E, ℂ)) = Δ (Δ (v : E → ℂ)) := funext fun y ↦ by
      rw [SchwartzMap.laplacian_apply, show (⇑(Δ v : 𝓢(E, ℂ)) : E → ℂ) = Δ (v : E → ℂ) from
        funext (SchwartzMap.laplacian_apply v)]
    have hΔ2_scale : Δ (Δ (v : E → ℂ)) x = (r⁻¹ ^ 4 : ℝ) • Δ (Δ (u : E → ℂ)) (r⁻¹ • x) := by
      have hcd : ContDiffAt ℝ 2 (fun y : E ↦ Δ (u : E → ℂ) (r⁻¹ • y)) x :=
        (((u.smooth 4).laplacian (by norm_num)).comp (contDiff_const_smul r⁻¹)).contDiffAt
      rw [hv_coe, TauCeti.laplacian_comp_smul_right r⁻¹ (u : E → ℂ),
        show (fun x ↦ (r⁻¹ ^ 2) • Δ (u : E → ℂ) (r⁻¹ • x)) =
          (r⁻¹ ^ 2) • fun x ↦ Δ (u : E → ℂ) (r⁻¹ • x) from rfl,
        laplacian_smul (r⁻¹ ^ 2) hcd,
        congrFun (TauCeti.laplacian_comp_smul_right r⁻¹ (Δ (u : E → ℂ))) x, smul_smul]
      congr 1; ring
    simp only [add_apply, smul_apply, hΔ2, hv_coe, Pi.smul_apply, Pi.add_apply, smul_add, hlam_eq]
    rw [← hv_coe, hΔ2_scale]; congr 1
    simp only [Complex.real_smul, smul_eq_mul, ← mul_assoc]
    rw [← Complex.ofReal_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 4 hr_pos.ne'),
      Complex.ofReal_one, one_mul]
  have hscale_rhs : eLpNorm (⇑(Δ (Δ v) + u₀ • v : 𝓢(E, ℂ))) p volume =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 4)) *
        eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume := by
    rw [hΔv, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume _ hr_pos.ne' p, ← mul_assoc]
    congr 1
    rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_inv, abs_of_pos hr_pos,
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hr_pos,
      show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, inv_pow, ← div_eq_inv_mul]
  rw [hscale_lhs, hscale_rhs] at hstep
  set J : ℝ := r ^ ((finrank ℝ E : ℝ) / p.toReal)
  have hJ_pos : 0 < J := Real.rpow_pos_of_pos hr_pos _
  have hlhs_fac : ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - k)) =
      ENNReal.ofReal J * ENNReal.ofReal (r ^ (-(k : ℝ))) := by
    rw [← ENNReal.ofReal_mul hJ_pos.le, ← Real.rpow_add hr_pos, sub_eq_add_neg]
  have hrhs_fac : ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 4)) =
      ENNReal.ofReal J * ENNReal.ofReal (‖lam‖⁻¹) := by
    rw [← ENNReal.ofReal_mul hJ_pos.le, show ‖lam‖⁻¹ = r ^ (-4 : ℝ) by
      rw [← hr4, Real.rpow_neg hr_pos.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_add hr_pos, sub_eq_add_neg]
  rw [hlhs_fac, hrhs_fac, mul_assoc, mul_left_comm (C₀ : ℝ≥0∞), mul_assoc] at hstep
  have hcancel := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hJ_pos).ne'
    ENNReal.ofReal_ne_top).1 hstep
  have hmul := mul_le_mul_right hcancel (ENNReal.ofReal ‖lam‖)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_comm ‖lam‖, hrk, ← mul_assoc,
    ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul] at hmul
  refine hmul.trans ?_; rw [← ENNReal.ofReal_coe_nnreal]; gcongr; linarith

/-- **All-exponent (`1 ≤ p ≤ ∞`) uniform sectorial resolvent estimates on `𝓢(E, ℂ)`.** -/
theorem exists_eLpNorm_biharmonic_resolvent_all_p :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℂ}, 0 ≤ lam.re → lam ≠ 0 → ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ u : 𝓢(E, ℂ),
      ENNReal.ofReal ‖lam‖ * eLpNorm (u : E → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume ∧
      eLpNorm (Δ (Δ (u : E → ℂ))) p volume ≤
        ENNReal.ofReal (C + 1) * eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume ∧
      ∀ {k : ℕ}, k ≤ 3 →
        ENNReal.ofReal (‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4)) *
            eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) p volume ≤
          ENNReal.ofReal C * eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume := by
  obtain ⟨C0, hC0pos, hC0⟩ :=
    exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_all_p (E := E) (k := 0) (by omega)
  obtain ⟨C1, _, hC1⟩ :=
    exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_all_p (E := E) (k := 1) (by omega)
  obtain ⟨C2, _, hC2⟩ :=
    exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_all_p (E := E) (k := 2) (by omega)
  obtain ⟨C3, _, hC3⟩ :=
    exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_all_p (E := E) (k := 3) (by omega)
  set C : ℝ := max (max C0 C1) (max C2 C3)
  have hCpos : 0 < C := lt_of_lt_of_le hC0pos ((le_max_left C0 C1).trans (le_max_left _ _))
  have hC0le : C0 ≤ C := (le_max_left C0 C1).trans (le_max_left _ _)
  have hC1le : C1 ≤ C := (le_max_right C0 C1).trans (le_max_left _ _)
  have hC2le : C2 ≤ C := (le_max_left C2 C3).trans (le_max_right _ _)
  have hC3le : C3 ≤ C := (le_max_right C2 C3).trans (le_max_right _ _)
  refine ⟨C, hCpos, fun {lam} hre hlam {p} hp u ↦ ?_⟩
  have h0_eq : eLpNorm (iteratedFDeriv ℝ 0 (u : E → ℂ)) p volume = eLpNorm (u : E → ℂ) p volume :=
    eLpNorm_congr_norm_ae ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      u.continuous.aestronglyMeasurable (ae_of_all _ fun _ ↦ norm_iteratedFDeriv_zero)
  have h0 : ENNReal.ofReal ‖lam‖ * eLpNorm (u : E → ℂ) p volume ≤
      ENNReal.ofReal C * eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume := by
    have h := hC0 hre hlam hp u
    rw [Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, h0_eq] at h
    exact h.trans (by gcongr)
  refine ⟨h0, ?_, fun {k} hk ↦ ?_⟩
  · set F : E → ℂ := Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)
    calc eLpNorm (Δ (Δ (u : E → ℂ))) p volume
        = eLpNorm (F - lam • (u : E → ℂ)) p volume := by rw [show Δ (Δ (u : E → ℂ)) =
            F - lam • (u : E → ℂ) from funext fun x ↦ by simp [F]]
      _ ≤ eLpNorm F p volume + eLpNorm (lam • (u : E → ℂ)) p volume := eLpNorm_sub_le hp
      _ = eLpNorm F p volume + ENNReal.ofReal ‖lam‖ * eLpNorm (u : E → ℂ) p volume := by
          rw [eLpNorm_const_smul, ← ofReal_norm]
      _ ≤ eLpNorm F p volume + ENNReal.ofReal C * eLpNorm F p volume := by gcongr
      _ = ENNReal.ofReal (C + 1) * eLpNorm F p volume := by
          rw [ENNReal.ofReal_add hCpos.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul,
            add_comm]
  · interval_cases k
    · exact (hC0 hre hlam hp u).trans (by gcongr)
    · exact (hC1 hre hlam hp u).trans (by gcongr)
    · exact (hC2 hre hlam hp u).trans (by gcongr)
    · exact (hC3 hre hlam hp u).trans (by gcongr)

end AllExponentResolvent

section AllExponentResolventAPI

/-- Uniform resolvent constant on `E`, extracted from
`exists_eLpNorm_biharmonic_resolvent_all_p`. -/
def biharmonicResolventConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  Classical.choose (exists_eLpNorm_biharmonic_resolvent_all_p (E := E))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem biharmonicResolventConst_pos : 0 < biharmonicResolventConst E :=
  (Classical.choose_spec (exists_eLpNorm_biharmonic_resolvent_all_p (E := E))).1

theorem biharmonicResolventConst_spec {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (u : 𝓢(E, ℂ)) :
    ENNReal.ofReal ‖lam‖ * eLpNorm (u : E → ℂ) p volume ≤
      ENNReal.ofReal (biharmonicResolventConst E) *
        eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume ∧
    eLpNorm (Δ (Δ (u : E → ℂ))) p volume ≤
      ENNReal.ofReal (biharmonicResolventConst E + 1) *
        eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume ∧
    ∀ {k : ℕ}, k ≤ 3 →
      ENNReal.ofReal (‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4)) *
          eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) p volume ≤
        ENNReal.ofReal (biharmonicResolventConst E) *
          eLpNorm (Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ)) p volume :=
  (Classical.choose_spec (exists_eLpNorm_biharmonic_resolvent_all_p (E := E))).2 hre hlam hp u

/-- Real-valued all-exponent (`1 ≤ p ≤ ∞`) biharmonic resolvent estimate with constant
`biharmonicResolventConst E`. -/
theorem biharmonicResolventConst_spec_real {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : 𝓢(E, ℝ)) :
    ENNReal.ofReal lam * eLpNorm (u : E → ℝ) p volume ≤
      ENNReal.ofReal (biharmonicResolventConst E) *
        eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume ∧
    eLpNorm (Δ (Δ (u : E → ℝ))) p volume ≤
      ENNReal.ofReal (biharmonicResolventConst E + 1) *
        eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume ∧
    ∀ {k : ℕ}, k ≤ 3 →
      ENNReal.ofReal (lam ^ ((1 : ℝ) - (k : ℝ) / 4)) *
          eLpNorm (iteratedFDeriv ℝ k (u : E → ℝ)) p volume ≤
        ENNReal.ofReal (biharmonicResolventConst E) *
          eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume := by
  set v : 𝓢(E, ℂ) := u.postcompCLM Complex.ofRealCLM
  have hv_coe : (v : E → ℂ) = Complex.ofRealLI ∘ (u : E → ℝ) := funext fun _ ↦ rfl
  have hnorm_lam : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hΔu : (⇑(Δ u : 𝓢(E, ℝ)) : E → ℝ) = Δ (u : E → ℝ) := funext (SchwartzMap.laplacian_apply u)
  have hΔ2_coe : Δ (Δ (v : E → ℂ)) = fun x ↦ ((Δ (Δ (u : E → ℝ)) x : ℝ) : ℂ) := by
    rw [← funext (SchwartzMap.laplacian_apply v), ← funext (SchwartzMap.laplacian_apply (Δ v)),
      SchwartzMap.laplacian_postcompCLM, SchwartzMap.laplacian_postcompCLM]
    ext x; rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      SchwartzMap.laplacian_apply, hΔu]
  have hΔ2_meas : AEStronglyMeasurable (Δ (Δ (u : E → ℝ))) volume := by
    rw [show Δ (Δ (u : E → ℝ)) = ⇑(Δ (Δ u) : 𝓢(E, ℝ)) from funext fun x ↦ by
      rw [SchwartzMap.laplacian_apply, hΔu]]
    exact (Δ (Δ u) : 𝓢(E, ℝ)).continuous.aestronglyMeasurable
  have h0 : eLpNorm (v : E → ℂ) p volume = eLpNorm (u : E → ℝ) p volume :=
    eLpNorm_congr_norm_ae v.continuous.aestronglyMeasurable u.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [hv_coe])
  have hΔ2_norm : eLpNorm (Δ (Δ (v : E → ℂ))) p volume = eLpNorm (Δ (Δ (u : E → ℝ))) p volume := by
    rw [hΔ2_coe]
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hΔ2_meas)
      hΔ2_meas (ae_of_all _ fun x ↦ by simp)
  have hrhs_norm : eLpNorm (Δ (Δ (v : E → ℂ)) + (lam : ℂ) • (v : E → ℂ)) p volume =
      eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume := by
    have hmeas := hΔ2_meas.add (u.continuous.aestronglyMeasurable.const_smul lam)
    rw [show Δ (Δ (v : E → ℂ)) + (lam : ℂ) • (v : E → ℂ) =
        fun x ↦ (((Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) x : ℝ) : ℂ) from by
      ext x; rw [Pi.add_apply, Pi.smul_apply, hΔ2_coe, hv_coe]; simp [smul_eq_mul]]
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas)
      hmeas (ae_of_all _ fun x ↦ by rw [Complex.norm_real])
  have hDk : ∀ k : ℕ, eLpNorm (iteratedFDeriv ℝ k (v : E → ℂ)) p volume =
      eLpNorm (iteratedFDeriv ℝ k (u : E → ℝ)) p volume := fun k ↦
    eLpNorm_congr_norm_ae ((v.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [hv_coe, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (u.smooth ⊤).contDiffAt (mod_cast le_top)])
  obtain ⟨h1, h2, h3⟩ := biharmonicResolventConst_spec (by simpa using hlam.le)
    (Complex.ofReal_ne_zero.2 hlam.ne') hp v
  rw [hnorm_lam, h0, hrhs_norm] at h1; rw [hΔ2_norm, hrhs_norm] at h2
  refine ⟨h1, h2, fun {k} hk ↦ ?_⟩; have h3k := h3 hk; rwa [hnorm_lam, hDk k, hrhs_norm] at h3k

/-- **Real-valued all-exponent (`1 ≤ p ≤ ∞`) biharmonic resolvent estimate on `𝓢(E, ℝ)`.** -/
theorem exists_eLpNorm_biharmonic_resolvent_all_p_real :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam → ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ u : 𝓢(E, ℝ),
      ENNReal.ofReal lam * eLpNorm (u : E → ℝ) p volume ≤
        ENNReal.ofReal C * eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume ∧
      eLpNorm (Δ (Δ (u : E → ℝ))) p volume ≤
        ENNReal.ofReal (C + 1) * eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume ∧
      ∀ {k : ℕ}, k ≤ 3 →
        ENNReal.ofReal (lam ^ ((1 : ℝ) - (k : ℝ) / 4)) *
            eLpNorm (iteratedFDeriv ℝ k (u : E → ℝ)) p volume ≤
          ENNReal.ofReal C * eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume :=
  ⟨biharmonicResolventConst E, biharmonicResolventConst_pos, fun {_} hlam {_} hp u ↦
    biharmonicResolventConst_spec_real (E := E) hlam hp u⟩

/-- Bound on `eLpNorm (biharmonicResolventSchwartz lam f) p` for all `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_biharmonicResolventSchwartz_le {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : 𝓢(E, ℂ)) :
    eLpNorm (biharmonicResolventSchwartz lam f : E → ℂ) p volume ≤
      ENNReal.ofReal (biharmonicResolventConst E / ‖lam‖) * eLpNorm (f : E → ℂ) p volume := by
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  set u := biharmonicResolventSchwartz lam f
  have hspec := (biharmonicResolventConst_spec hre hlam hp u).1
  have hf_eq : Δ (Δ (u : E → ℂ)) + lam • (u : E → ℂ) = (f : E → ℂ) := by
    have hinv : Δ (Δ u) + lam • u = f :=
      laplacian_laplacian_biharmonicResolventSchwartz_add hre hlam f
    have hΔu : (⇑(Δ u : 𝓢(E, ℂ)) : E → ℂ) = Δ (u : E → ℂ) := funext (SchwartzMap.laplacian_apply u)
    ext x
    have h1 := congrFun (congrArg DFunLike.coe hinv) x
    simpa only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
      SchwartzMap.laplacian_apply, hΔu] using h1
  rw [hf_eq] at hspec
  have hmul := mul_le_mul_right hspec (ENNReal.ofReal ‖lam‖⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
    inv_mul_eq_div] at hmul

end AllExponentResolventAPI

/-! ### Part 3: Bounded `Lᵖ` (`1 ≤ p < ∞`) and `C₀` Extensions of `(Δ² + λ)⁻¹` -/

section LpAndC0Resolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Norm bound for `biharmonicResolventSchwartz lam` in `Lp ℂ p volume` (`1 ≤ p`). -/
private lemma norm_toLp_biharmonicResolventSchwartz_le {lam : ℂ} (hre : 0 ≤ lam.re)
    (hlam : lam ≠ 0) {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : 𝓢(E, ℂ)) :
    ‖(biharmonicResolventSchwartz lam f).toLp p volume‖ ≤
      (biharmonicResolventConst E / ‖lam‖) * ‖f.toLp p volume‖ := by
  have hC : 0 ≤ biharmonicResolventConst E / ‖lam‖ :=
    div_nonneg biharmonicResolventConst_pos.le (norm_nonneg lam)
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  have hfin : eLpNorm (f : E → ℂ) p volume ≠ ⊤ := (f.eLpNorm_lt_top p volume).ne
  calc (eLpNorm (biharmonicResolventSchwartz lam f : E → ℂ) p volume).toReal
      ≤ (ENNReal.ofReal (biharmonicResolventConst E / ‖lam‖) *
          eLpNorm (f : E → ℂ) p volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
          (eLpNorm_biharmonicResolventSchwartz_le hre hlam (Fact.out : 1 ≤ p) f)
    _ = (biharmonicResolventConst E / ‖lam‖) * (eLpNorm (f : E → ℂ) p volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- The **bounded `Lᵖ` biharmonic resolvent** `(Δ² + λ)⁻¹ : Lp ℂ p volume →L[ℂ] Lp ℂ p volume`
for `1 ≤ p < ∞` and `0 ≤ λ.re`, `λ ≠ 0`. -/
def biharmonicResolventLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℂ) :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ p (volume : Measure E) :=
  ((SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure E)).comp
    (biharmonicResolventSchwartz (E := E) lam)).toLinearMap.extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure E)).toLinearMap

/-- On Schwartz functions, `biharmonicResolventLp p lam` agrees with
`biharmonicResolventSchwartz`. -/
theorem biharmonicResolventLp_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {lam : ℂ}
    (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) (f : 𝓢(E, ℂ)) :
    biharmonicResolventLp p lam (f.toLp p volume) =
      (biharmonicResolventSchwartz lam f).toLp p volume := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure E)).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) hp
  exact LinearMap.extendOfNorm_eq hd
    ⟨biharmonicResolventConst E / ‖lam‖, norm_toLp_biharmonicResolventSchwartz_le hre hlam⟩ f

/-- Operator-norm bound `‖biharmonicResolventLp p lam‖ ≤ C(E) / ‖lam‖` for `1 ≤ p < ∞`. -/
theorem opNorm_biharmonicResolventLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {lam : ℂ}
    (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) :
    ‖biharmonicResolventLp (E := E) p lam‖ ≤ biharmonicResolventConst E / ‖lam‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg biharmonicResolventConst_pos.le (norm_nonneg lam)) fun f ↦ ?_
  have hcl : IsClosed {g : Lp ℂ p (volume : Measure E) |
      ‖biharmonicResolventLp p lam g‖ ≤ (biharmonicResolventConst E / ‖lam‖) * ‖g‖} :=
    isClosed_le (biharmonicResolventLp p lam).continuous.norm
      (continuous_const.mul continuous_norm)
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) hp).induction_on f hcl
    fun g ↦ ?_
  change ‖biharmonicResolventLp p lam (g.toLp p volume)‖ ≤
    (biharmonicResolventConst E / ‖lam‖) * ‖g.toLp p volume‖
  rw [biharmonicResolventLp_toLp hp hre hlam g]
  exact norm_toLp_biharmonicResolventSchwartz_le hre hlam g

/-- Scaled operator-norm bound `‖lam • biharmonicResolventLp p lam‖ ≤ C(E)`. -/
theorem opNorm_smul_biharmonicResolventLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {lam : ℂ}
    (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) :
    ‖lam • biharmonicResolventLp (E := E) p lam‖ ≤ biharmonicResolventConst E := by
  rw [norm_smul]
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  calc ‖lam‖ * ‖biharmonicResolventLp (E := E) p lam‖
      ≤ ‖lam‖ * (biharmonicResolventConst E / ‖lam‖) :=
        mul_le_mul_of_nonneg_left (opNorm_biharmonicResolventLp_le hp hre hlam) hr.le
    _ = biharmonicResolventConst E := mul_div_cancel₀ _ hr.ne'

/-- Symmetry of the iterated Laplacian against a compactly supported test function. -/
private lemma integral_laplacian_laplacian_smul_eq_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} (hu : ContDiff ℝ 4 u) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • u x = ∫ x, (φ : E → ℝ) x • Δ (Δ u) x := by
  let Δφ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨Δ (φ : E → ℝ), φ.contDiff.laplacian (by simp), φ.hasCompactSupport.laplacian,
      fun _ _ ↦ trivial⟩
  exact ((hu.of_le (by norm_num)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := (volume : Measure E)) Δφ).trans
    ((hu.laplacian (by norm_num)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := (volume : Measure E)) φ)

/-- Helper: `Δ² φ` as a test function on `⊤`. -/
private def laplacianLaplacianTest (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨Δ (Δ (φ : E → ℝ)), (φ.contDiff.laplacian (m := (∞ : ℕ∞ω)) (by simp)).laplacian (by simp),
    φ.hasCompactSupport.laplacian.laplacian, fun _ _ ↦ trivial⟩

/-- Distributional identity for `biharmonicResolventLp p lam` (`1 ≤ p < ∞`). -/
theorem integral_laplacian_laplacian_smul_biharmonicResolventLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0)
    (f : Lp ℂ p (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • biharmonicResolventLp p lam f x) +
      lam • ∫ x, (φ : E → ℝ) x • biharmonicResolventLp p lam f x =
    ∫ x, (φ : E → ℝ) x • f x := by
  classical
  let q : ℝ≥0∞ := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hφ_mem : MemLp (fun x : E ↦ ((φ : E → ℝ) x : ℂ)) q volume :=
    (Complex.continuous_ofReal.comp φ.contDiff.continuous).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hΔ2φ_mem : MemLp (fun x : E ↦ ((Δ (Δ (φ : E → ℝ)) x : ℝ) : ℂ)) q volume :=
    (Complex.continuous_ofReal.comp (laplacianLaplacianTest φ).contDiff.continuous
      ).memLp_of_hasCompactSupport
      ((laplacianLaplacianTest φ).hasCompactSupport.comp_left Complex.ofReal_zero)
  let L₁ : Lp ℂ p (volume : Measure E) →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p (hΔ2φ_mem.toLp _)
  let L₂ : Lp ℂ p (volume : Measure E) →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p (hφ_mem.toLp _)
  have hL₁_eq : ∀ g : Lp ℂ p (volume : Measure E),
      L₁ g = ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • g x := fun g ↦
    (ContinuousLinearMap.lpPairing_eq_integral _ _ _).trans
      (integral_congr_ae (hΔ2φ_mem.coeFn_toLp.mono fun x hx ↦ by simp [hx, Complex.real_smul]))
  have hL₂_eq : ∀ g : Lp ℂ p (volume : Measure E),
      L₂ g = ∫ x, (φ : E → ℝ) x • g x := fun g ↦
    (ContinuousLinearMap.lpPairing_eq_integral _ _ _).trans
      (integral_congr_ae (hφ_mem.coeFn_toLp.mono fun x hx ↦ by simp [hx, Complex.real_smul]))
  rw [← hL₁_eq, ← hL₂_eq, ← hL₂_eq]
  have hcont : Continuous (fun g : Lp ℂ p (volume : Measure E) ↦
      L₁ (biharmonicResolventLp p lam g) + lam • L₂ (biharmonicResolventLp p lam g)) :=
    (L₁.comp (biharmonicResolventLp p lam) +
      lam • L₂.comp (biharmonicResolventLp p lam)).continuous
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) hp).induction_on f
    (isClosed_eq hcont L₂.continuous) fun g ↦ ?_
  rw [SchwartzMap.toLpCLM_apply, biharmonicResolventLp_toLp hp hre hlam g,
    hL₁_eq, hL₂_eq, hL₂_eq]
  set u : 𝓢(E, ℂ) := biharmonicResolventSchwartz lam g
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have h1 : ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • (u.toLp p volume) x =
      ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • u x :=
    integral_congr_ae ((u.coeFn_toLp hp0 volume).mono fun x hx ↦ congrArg _ hx)
  have h2 : ∫ x, (φ : E → ℝ) x • (u.toLp p volume) x = ∫ x, (φ : E → ℝ) x • u x :=
    integral_congr_ae ((u.coeFn_toLp hp0 volume).mono fun x hx ↦ congrArg _ hx)
  have h3 : ∫ x, (φ : E → ℝ) x • (g.toLp p volume) x = ∫ x, (φ : E → ℝ) x • g x :=
    integral_congr_ae ((g.coeFn_toLp hp0 volume).mono fun x hx ↦ congrArg _ hx)
  have hint1 : Integrable (fun x : E ↦ (φ : E → ℝ) x • Δ (Δ (u : E → ℂ)) x) volume :=
    φ.integrable_smul ((((u.smooth 4).laplacian (m := 2) (by norm_num)).laplacian
      (m := 0) (by norm_num)).continuous.locallyIntegrable.locallyIntegrableOn _)
  have hint2 : Integrable (fun x : E ↦ lam • ((φ : E → ℝ) x • u x)) volume :=
    (φ.integrable_smul (u.continuous.locallyIntegrable.locallyIntegrableOn _)).smul lam
  rw [h1, h2, h3, integral_laplacian_laplacian_smul_eq_of_contDiff (u.smooth 4) φ,
    ← integral_smul, ← integral_add hint1 hint2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hinv := congrFun (congrArg DFunLike.coe
    (laplacian_laplacian_biharmonicResolventSchwartz_add hre hlam g)) x
  have hinv' : Δ (Δ (u : E → ℂ)) x + lam • (u : E → ℂ) x = (g : E → ℂ) x := by
    simpa [u, SchwartzMap.laplacian_apply,
      show (⇑(Δ u : 𝓢(E, ℂ)) : E → ℂ) = Δ (u : E → ℂ) from
        funext (SchwartzMap.laplacian_apply u)] using hinv
  rw [smul_comm lam ((φ : E → ℝ) x), ← smul_add, hinv']

/-- Uniqueness of distributional solutions in `Lp ℂ p volume` (`1 ≤ p < ∞`). -/
theorem eq_biharmonicResolventLp_of_forall_integral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) {u f : Lp ℂ p (volume : Measure E)}
    (heq : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • u x) + lam • ∫ x, (φ : E → ℝ) x • u x =
        ∫ x, (φ : E → ℝ) x • f x) :
    u = biharmonicResolventLp p lam f := by
  classical
  set w : Lp ℂ p (volume : Measure E) := u - biharmonicResolventLp p lam f
  suffices hw : w = 0 by exact sub_eq_zero.1 hw
  have hw_zero : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • w x) + lam • ∫ x, (φ : E → ℝ) x • w x = 0 := fun φ ↦ by
    have hloc_u := ((Lp.memLp u).locallyIntegrable (Fact.out : 1 ≤ p)).locallyIntegrableOn
      ((⊤ : Opens E) : Set E)
    have hloc_v := ((Lp.memLp (biharmonicResolventLp p lam f)).locallyIntegrable
      (Fact.out : 1 ≤ p)).locallyIntegrableOn ((⊤ : Opens E) : Set E)
    have hsub : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (ψ : E → ℝ) x • w x =
        (∫ x, (ψ : E → ℝ) x • u x) -
          ∫ x, (ψ : E → ℝ) x • biharmonicResolventLp p lam f x := fun ψ ↦ by
      rw [← integral_sub (ψ.integrable_smul hloc_u) (ψ.integrable_smul hloc_v)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u (biharmonicResolventLp p lam f)] with x hx
      rw [show w x = u x - biharmonicResolventLp p lam f x from hx, smul_sub]
    have h1 := hsub (laplacianLaplacianTest φ)
    change ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • w x =
      (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • u x) -
        ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • biharmonicResolventLp p lam f x at h1
    rw [h1, hsub φ, smul_sub]
    linear_combination heq φ -
      integral_laplacian_laplacian_smul_biharmonicResolventLp hp hre hlam f φ
  let q : ℝ≥0∞ := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let pair : 𝓢(E, ℂ) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p).flip w ∘L
      (SchwartzMap.toLpCLM ℂ ℂ q volume)
  have hpair_eq : ∀ ψ : 𝓢(E, ℂ), pair ψ = ∫ x, ψ x * w x := fun ψ ↦
    (ContinuousLinearMap.lpPairing_eq_integral _ _ _).trans
      (integral_congr_ae
        ((ψ.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' volume).mono
          fun x hx ↦ by simp [hx]))
  have hpair_schwartz : ∀ ψ : 𝓢(E, ℂ), pair (Δ (Δ ψ) + lam • ψ) = 0 := by
    let T : 𝓢(E, ℂ) →L[ℂ] ℂ :=
      pair.comp (SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ : E ↦ (((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam))
    have hT_eq : ∀ ψ : 𝓢(E, ℂ), T ψ = pair (Δ (Δ ψ) + lam • ψ) := fun ψ ↦ by
      change pair (SchwartzMap.fourierMultiplierCLM ℂ _ ψ) = _
      congr 1; refine schwartz_eq_of_fourier_eq fun ξ ↦ ?_
      have h4 : (fun ξ : E ↦ (((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ)).HasTemperateGrowth := by
        rw [show (fun ξ : E ↦ (((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ)) =
            fun ξ ↦ (((2 * π) ^ 4 * (‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) from funext fun _ ↦ by congr 1; ring]
        exact Complex.hasTemperateGrowth_ofReal.comp
          ((Function.HasTemperateGrowth.const _).mul (by fun_prop))
      have hmul_tg : (fun ξ : E ↦ (((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam).HasTemperateGrowth :=
        h4.add (Function.HasTemperateGrowth.const _)
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply hmul_tg,
        FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply, smul_apply,
        fourier_laplacian_laplacian_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp only [smul_eq_mul]
      rw [show (2 * π) ^ 4 * ‖ξ‖ ^ 4 = (2 * π * ‖ξ‖) ^ 4 by ring, add_mul]; rfl
    intro ψ; rw [← hT_eq]
    refine (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℂ)).induction
      (fun χ hχ ↦ ?_) (isClosed_eq T.continuous continuous_const) ψ
    rw [hT_eq, hpair_eq]
    let χre : 𝓓((⊤ : Opens E), ℝ) :=
      ⟨fun x ↦ (χ x).re, Complex.reCLM.contDiff.comp (χ.smooth ⊤),
        hχ.comp_left Complex.zero_re, fun _ _ ↦ trivial⟩
    let χim : 𝓓((⊤ : Opens E), ℝ) :=
      ⟨fun x ↦ (χ x).im, Complex.imCLM.contDiff.comp (χ.smooth ⊤),
        hχ.comp_left Complex.zero_im, fun _ _ ↦ trivial⟩
    have hΔ2_split : ∀ x, Δ (Δ (χ : E → ℂ)) x =
        (Δ (Δ (χre : E → ℝ)) x : ℂ) + Complex.I * (Δ (Δ (χim : E → ℝ)) x : ℂ) := fun x ↦ by
      have hre_Δ2 : Δ (Δ (χre : E → ℝ)) x = (Δ (Δ (χ : E → ℂ)) x).re := by
        rw [show Δ (χre : E → ℝ) = fun y ↦ (Δ (χ : E → ℂ) y).re from funext fun y ↦
          ((χ.smooth 4).of_le (by norm_num)).contDiffAt.laplacian_CLM_comp_left
            (l := Complex.reCLM)]
        exact ((χ.smooth 4).laplacian (by norm_num)).contDiffAt.laplacian_CLM_comp_left
          (l := Complex.reCLM)
      have him_Δ2 : Δ (Δ (χim : E → ℝ)) x = (Δ (Δ (χ : E → ℂ)) x).im := by
        rw [show Δ (χim : E → ℝ) = fun y ↦ (Δ (χ : E → ℂ) y).im from funext fun y ↦
          ((χ.smooth 4).of_le (by norm_num)).contDiffAt.laplacian_CLM_comp_left
            (l := Complex.imCLM)]
        exact ((χ.smooth 4).laplacian (by norm_num)).contDiffAt.laplacian_CLM_comp_left
          (l := Complex.imCLM)
      rw [hre_Δ2, him_Δ2, mul_comm Complex.I, Complex.re_add_im]
    have hloc_w := ((Lp.memLp w).locallyIntegrable (Fact.out : 1 ≤ p)).locallyIntegrableOn
      ((⊤ : Opens E) : Set E)
    have hre1 : Integrable (fun x ↦ (χre : E → ℝ) x • w x) volume := χre.integrable_smul hloc_w
    have hre2 : Integrable (fun x ↦ (Δ (Δ (χre : E → ℝ)) x : ℝ) • w x) volume :=
      (laplacianLaplacianTest χre).integrable_smul hloc_w
    have him1 : Integrable (fun x ↦ (χim : E → ℝ) x • w x) volume := χim.integrable_smul hloc_w
    have him2 : Integrable (fun x ↦ (Δ (Δ (χim : E → ℝ)) x : ℝ) • w x) volume :=
      (laplacianLaplacianTest χim).integrable_smul hloc_w
    have hintegrand : (fun x ↦ (Δ (Δ χ) + lam • χ) x * w x) = fun x ↦
        ((Δ (Δ (χre : E → ℝ)) x : ℝ) • w x + lam • ((χre : E → ℝ) x • w x)) +
        Complex.I • ((Δ (Δ (χim : E → ℝ)) x : ℝ) • w x + lam • ((χim : E → ℝ) x • w x)) := by
      ext x
      have hΔ2x : (Δ (Δ χ) : 𝓢(E, ℂ)) x = Δ (Δ (χ : E → ℂ)) x := by
        rw [SchwartzMap.laplacian_apply, show (⇑(Δ χ : 𝓢(E, ℂ)) : E → ℂ) = Δ (χ : E → ℂ) from
          funext (SchwartzMap.laplacian_apply χ)]
      rw [add_apply, smul_apply, hΔ2x, hΔ2_split x,
        show χ x = (χre x : ℂ) + Complex.I * (χim x : ℂ) by
          change χ x = ((χ x).re : ℂ) + Complex.I * ((χ x).im : ℂ)
          rw [mul_comm Complex.I, Complex.re_add_im]]
      simp only [Complex.real_smul, smul_eq_mul]; ring
    have hre_int : Integrable
        (fun x ↦ (Δ (Δ (χre : E → ℝ)) x : ℝ) • w x + lam • ((χre : E → ℝ) x • w x)) volume :=
      hre2.add (hre1.smul lam)
    have him_int : Integrable
        (fun x ↦ Complex.I • ((Δ (Δ (χim : E → ℝ)) x : ℝ) • w x +
          lam • ((χim : E → ℝ) x • w x))) volume := (him2.add (him1.smul lam)).smul Complex.I
    have hre_s : Integrable (fun x ↦ lam • ((χre : E → ℝ) x • w x)) volume := hre1.smul lam
    have him_s : Integrable (fun x ↦ lam • ((χim : E → ℝ) x • w x)) volume := him1.smul lam
    rw [hintegrand, integral_add hre_int him_int, integral_smul, integral_add hre2 hre_s,
      integral_smul, integral_add him2 him_s, integral_smul,
      hw_zero χre, hw_zero χim, smul_zero, add_zero]
  have hzero := (⊤ : Opens E).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp w).locallyIntegrable (Fact.out : 1 ≤ p)).locallyIntegrableOn _)
    fun g hg hgc _ ↦ by
      set ψ : 𝓢(E, ℂ) := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hg)
      have h := hpair_schwartz (biharmonicResolventSchwartz lam ψ)
      rw [laplacian_laplacian_biharmonicResolventSchwartz_add hre hlam, hpair_eq] at h
      exact (integral_congr_ae (ae_of_all _ fun x ↦ by
        rw [show ψ x = (g x : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ x,
          Complex.real_smul])).symm.trans h
  have hw_ae : (w : E → ℂ) =ᵐ[volume] 0 := hzero.mono fun _ hx ↦ hx trivial
  exact Lp.ext (hw_ae.trans (Lp.coeFn_zero ℂ p volume).symm)

/-- Smooth compactly supported functions (hence Schwartz functions) are dense in `C₀(E, ℂ)`. -/
theorem denseRange_toZeroAtInftyCLM :
    DenseRange (SchwartzMap.toZeroAtInftyCLM ℂ E ℂ) := by
  rw [Metric.denseRange_iff]; intro f ε hε
  obtain ⟨K, hKcomp, hKsmall⟩ : ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ‖f x‖ < ε / 3 := by
    have hmem : {y : ℂ | ‖y‖ < ε / 3} ∈ 𝓝 (0 : ℂ) := by
      simpa [Metric.ball, dist_zero_right] using
        Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ε / 3)
    obtain ⟨K, hKcomp, hKsub⟩ :=
      Filter.mem_cocompact.1 (ZeroAtInftyContinuousMapClass.zero_at_infty f hmem)
    exact ⟨K, hKcomp, fun x hx ↦ hKsub hx⟩
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : E)
  let χ : ContDiffBump (0 : E) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let g : E → ℂ := fun x ↦ χ x • f x
  have hg_cont : Continuous g := χ.continuous.smul f.continuous
  have hg_cs : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hg_close : ∀ x : E, ‖g x - f x‖ ≤ ε / 3 := fun x ↦ by
    by_cases hx : x ∈ closedBall (0 : E) (max R 1)
    · rw [show g x - f x = 0 by simp [g, χ.one_of_mem_closedBall hx], norm_zero]; positivity
    · have hxK : x ∉ K := fun h ↦ hx (closedBall_subset_closedBall (le_max_left R 1) (hR h))
      rw [show g x - f x = (χ x - 1) • f x by simp [g, sub_smul], norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [χ.le_one (x := x)])]
      have := χ.nonneg (x := x); nlinarith [(hKsmall x hxK).le, norm_nonneg (f x)]
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (c := (0 : E)) one_pos
  have hunif : TendstoUniformly (fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] g) g atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (hg_cs.uniformContinuous_of_continuous hg_cont)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity)).exists
  set ψfun : E → ℂ := (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hcs := ((ρ n).hasCompactSupport_normed (μ := volume)).convolution (μ := volume)
    (lsmul ℝ ℝ) hg_cs
  have hcd : ContDiff ℝ ∞ ψfun :=
    ((ρ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (μ := volume)
      (lsmul ℝ ℝ) ((ρ n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞)))
      (hg_cont.locallyIntegrable (μ := volume))
  refine ⟨hcs.toSchwartzMap hcd, ?_⟩
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_)
    (show (2 / 3 : ℝ) * ε < ε by linarith)
  change ‖f x - ψfun x‖ ≤ (2 / 3 : ℝ) * ε
  have h1 : ‖g x - ψfun x‖ < ε / 3 := by simpa [dist_eq_norm] using hn x
  calc ‖f x - ψfun x‖ ≤ ‖f x - g x‖ + ‖g x - ψfun x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖g x - f x‖ + ‖g x - ψfun x‖ := by rw [norm_sub_rev]
    _ ≤ (2 / 3 : ℝ) * ε := by linarith [hg_close x]

/-- Relating the `C₀` sup norm of a Schwartz function to its `L^∞` seminorm. -/
private lemma norm_toZeroAtInfty_eq_eLpNorm_top (f : 𝓢(E, ℂ)) :
    ‖f.toZeroAtInfty‖ = (eLpNorm (f : E → ℂ) ⊤ volume).toReal := by
  have hfin : eLpNorm (f : E → ℂ) ⊤ volume ≠ ⊤ := (f.eLpNorm_lt_top ⊤ volume).ne
  apply le_antisymm
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).2 fun x ↦ ?_
    change ‖f x‖ ≤ (eLpNorm (f : E → ℂ) ⊤ volume).toReal
    by_contra hlt; push Not at hlt
    set δ : ℝ := (‖f x‖ - (eLpNorm (f : E → ℂ) ⊤ volume).toReal) / 2
    have hδ : 0 < δ := half_pos (sub_pos.2 hlt)
    have hpos : 0 < volume {y : E | (eLpNorm (f : E → ℂ) ⊤ volume).toReal + δ < ‖f y‖} :=
      (isOpen_lt continuous_const f.continuous.norm).measure_pos volume ⟨x, by
        change _ + δ < ‖f x‖; dsimp only [δ]; linarith⟩
    have hae : ∀ᵐ y ∂(volume : Measure E), ‖f y‖ₑ ≤ eLpNorm (f : E → ℂ) ⊤ volume := by
      simpa [eLpNorm_exponent_top f.continuous.aestronglyMeasurable] using
        ae_le_eLpNormEssSup (f := (f : E → ℂ)) (μ := (volume : Measure E))
    refine hpos.ne' (measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae))
    change ¬ ‖f y‖ₑ ≤ eLpNorm (f : E → ℂ) ⊤ volume
    rw [not_le, ← ofReal_norm, ← ENNReal.ofReal_toReal hfin]
    have hnn : 0 ≤ (eLpNorm (f : E → ℂ) ⊤ volume).toReal := ENNReal.toReal_nonneg
    have hfy : (eLpNorm (f : E → ℂ) ⊤ volume).toReal + δ < ‖f y‖ := hy
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ENNReal.ofReal_toReal hfin,
      eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm f.toZeroAtInfty.toBCF x

/-- Norm bound for `biharmonicResolventSchwartz lam` in `C₀(E, ℂ)`. -/
private lemma norm_toZeroAtInfty_biharmonicResolventSchwartz_le {lam : ℂ} (hre : 0 ≤ lam.re)
    (hlam : lam ≠ 0) (f : 𝓢(E, ℂ)) :
    ‖(biharmonicResolventSchwartz lam f).toZeroAtInfty‖ ≤
      (biharmonicResolventConst E / ‖lam‖) * ‖f.toZeroAtInfty‖ := by
  have hC : 0 ≤ biharmonicResolventConst E / ‖lam‖ :=
    div_nonneg biharmonicResolventConst_pos.le (norm_nonneg lam)
  rw [norm_toZeroAtInfty_eq_eLpNorm_top, norm_toZeroAtInfty_eq_eLpNorm_top]
  have hfin : eLpNorm (f : E → ℂ) ⊤ volume ≠ ⊤ := (f.eLpNorm_lt_top ⊤ volume).ne
  calc (eLpNorm (biharmonicResolventSchwartz lam f : E → ℂ) ⊤ volume).toReal
      ≤ (ENNReal.ofReal (biharmonicResolventConst E / ‖lam‖) *
          eLpNorm (f : E → ℂ) ⊤ volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
          (eLpNorm_biharmonicResolventSchwartz_le hre hlam (p := ⊤) le_top f)
    _ = (biharmonicResolventConst E / ‖lam‖) * (eLpNorm (f : E → ℂ) ⊤ volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- The **bounded `C₀` biharmonic resolvent** `(Δ² + λ)⁻¹ : C₀(E, ℂ) →L[ℂ] C₀(E, ℂ)` for
`0 ≤ λ.re`, `λ ≠ 0`. -/
def biharmonicResolventZeroAtInfty (lam : ℂ) :
    ZeroAtInftyContinuousMap E ℂ →L[ℂ] ZeroAtInftyContinuousMap E ℂ :=
  ((SchwartzMap.toZeroAtInftyCLM ℂ E ℂ).comp
    (biharmonicResolventSchwartz (E := E) lam)).toLinearMap.extendOfNorm
    (SchwartzMap.toZeroAtInftyCLM ℂ E ℂ).toLinearMap

/-- On Schwartz functions, `biharmonicResolventZeroAtInfty lam` agrees with
`biharmonicResolventSchwartz lam`. -/
theorem biharmonicResolventZeroAtInfty_toZeroAtInfty {lam : ℂ} (hre : 0 ≤ lam.re)
    (hlam : lam ≠ 0) (f : 𝓢(E, ℂ)) :
    biharmonicResolventZeroAtInfty lam f.toZeroAtInfty =
      (biharmonicResolventSchwartz lam f).toZeroAtInfty :=
  LinearMap.extendOfNorm_eq (denseRange_toZeroAtInftyCLM (E := E))
    ⟨biharmonicResolventConst E / ‖lam‖,
      norm_toZeroAtInfty_biharmonicResolventSchwartz_le hre hlam⟩ f

/-- Operator-norm bound `‖biharmonicResolventZeroAtInfty lam‖ ≤ C(E) / ‖lam‖`. -/
theorem opNorm_biharmonicResolventZeroAtInfty_le {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) :
    ‖biharmonicResolventZeroAtInfty (E := E) lam‖ ≤ biharmonicResolventConst E / ‖lam‖ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_toZeroAtInftyCLM (E := E))
    (div_nonneg biharmonicResolventConst_pos.le (norm_nonneg lam))
    (norm_toZeroAtInfty_biharmonicResolventSchwartz_le hre hlam)

end LpAndC0Resolvent

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: on `ℝ` (`[Nontrivial ℝ]`), the standard Gaussian `g(x) = e^{-x²}`
is a nonzero Schwartz function whose resolvent `biharmonicResolventSchwartz 1 g` is nonzero. -/
theorem biharmonicResolventSchwartz_gaussian_ne_zero :
    ∃ f : 𝓢(ℝ, ℂ), f ≠ 0 ∧ biharmonicResolventSchwartz (1 : ℂ) f ≠ 0 := by
  have hb : (0 : ℝ) < (1 : ℂ).re := by norm_num
  refine ⟨SchwartzMap.gaussian hb, ?_, ?_⟩
  · intro h0
    have h := congrFun (congrArg DFunLike.coe h0) (0 : ℝ)
    rw [SchwartzMap.gaussian_apply] at h; simp at h
  · intro h0
    have hinv := laplacian_laplacian_biharmonicResolventSchwartz_add
      (E := ℝ) (lam := (1 : ℂ)) (by norm_num) one_ne_zero (SchwartzMap.gaussian hb)
    have hΔ2_0 : Δ (Δ (0 : 𝓢(ℝ, ℂ))) = 0 := by
      refine schwartz_eq_of_fourier_eq fun ξ ↦ ?_
      rw [fourier_laplacian_laplacian_apply]
      change (((2 * π) ^ 4 * ‖ξ‖ ^ 4 : ℝ) • 𝓕 (0 : 𝓢(ℝ, ℂ)) ξ) = 𝓕 (0 : 𝓢(ℝ, ℂ)) ξ
      have hf0 : 𝓕 (0 : 𝓢(ℝ, ℂ)) = 0 := map_zero (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ))
      rw [hf0]; simp
    have hzero_left : Δ (Δ (biharmonicResolventSchwartz (E := ℝ) (1 : ℂ)
          (SchwartzMap.gaussian hb))) +
        (1 : ℂ) • biharmonicResolventSchwartz (E := ℝ) (1 : ℂ) (SchwartzMap.gaussian hb) = 0 := by
      rw [h0, hΔ2_0, smul_zero, add_zero]
    have h := congrFun (congrArg DFunLike.coe (hzero_left.symm.trans hinv)) (0 : ℝ)
    rw [SchwartzMap.gaussian_apply] at h; simp at h

/-- **Sharpness witness**: the sectorial assumption `0 ≤ lam.re` cannot be dropped — at `lam = -1`
on `ℝ`, the biharmonic resolvent denominator `(2π ‖ξ‖)⁴ + lam` vanishes at `ξ = (2π)⁻¹`. -/
theorem biharmonic_symbol_neg_one_vanishes :
    ∃ ξ : ℝ, ξ ≠ 0 ∧ ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + (-1 : ℂ)) = 0 := by
  refine ⟨(2 * π)⁻¹, inv_ne_zero (by positivity), ?_⟩
  rw [Real.norm_of_nonneg (by positivity), mul_inv_cancel₀ (by positivity), one_pow,
    Complex.ofReal_one, add_neg_cancel]

end Witnesses

end TauCeti.PDE
