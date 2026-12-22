/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.PoissonKernel
public import Mathlib.Analysis.Distribution.TemperateGrowth

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Half-Space Poisson Trace Multipliers and Uniform Mihlin Bounds

This module defines the trace-to-interior Poisson multiplier `poissonTraceMultiplier` associated
with a constant-coefficient strongly elliptic operator of order `2m`, proves that it has temperate
growth in the tangential frequency variable `ξ'`, and establishes the uniform `C / (t + s)`
Mihlin multiplier derivative estimates. Everything is proved unconditionally under standard Lean
axioms.

## Main declarations

* `HigherOrderElliptic.poissonTraceMultiplier`,
  `HigherOrderElliptic.hasTemperateGrowth_poissonTraceMultiplier`,
  `HigherOrderElliptic.exists_mihlin_bound_poissonTraceMultiplier`:
  the Poisson trace multiplier, temperate growth, and uniform `C / (t + s)` Mihlin bounds.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal Real

section PoissonTraceMultiplier

private lemma contDiff_circleMap_real (cc : ℂ) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (circleMap cc R) := by
  have heq : circleMap cc R = fun θ : ℝ ↦ cc + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    funext fun θ ↦ by simp [circleMap]
  rw [heq]
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    ((contDiff_id : ContDiff ℂ (⊤ : ℕ∞) id).cexp).restrict_scalars ℝ
  have hof : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) :=
    Complex.ofRealCLM.contDiff.of_le le_top
  exact contDiff_const.add <| contDiff_const.mul <| hexp.comp <| hof.mul contDiff_const

/-- Trace-to-interior Poisson multiplier `M_{μ,α,j,t,s}(ξ')` combining the elliptic tangential
symbol, the normal derivative `∂_t^{α_d} P_j`, and the Bessel-potential trace damping factor
`ρ^{-(2m - j - 1)} e^{-s ρ}`. -/
noncomputable def poissonTraceMultiplier {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (μ : ℝ) (α : MultiIndex (d + 1)) (j : Fin m) (t s : ℝ)
    (ξ' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
    (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
    (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
    iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t *
    (((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j : ℕ) - 1)) *
      Real.exp (-s * freqScale ξ' μ) : ℝ) : ℂ)

theorem poissonTraceMultiplier_def {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (μ : ℝ) (α : MultiIndex (d + 1)) (j : Fin m) (t s : ℝ)
    (ξ' : EuclideanSpace ℝ (Fin d)) :
    poissonTraceMultiplier hm c hc μ α j t s ξ' =
      (μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
        (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
        (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
        iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t *
        (((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j : ℕ) - 1)) *
          Real.exp (-s * freqScale ξ' μ) : ℝ) : ℂ) := by rfl

private lemma iteratedFDeriv_comp_affine_inl {E H F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E × H → F} {s : Set (E × H)} (hs : IsOpen s)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) {x₀ : E} {y₀ : H} (hxy : (x₀, y₀) ∈ s) (k : ℕ) :
    iteratedFDeriv ℝ k (fun x ↦ g (x, y₀)) x₀ =
      (iteratedFDeriv ℝ k g (x₀, y₀)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ E H) := by
  let ι : E →ᴬ[ℝ] E × H :=
    { toFun := fun x ↦ (x, y₀)
      linear := LinearMap.inl ℝ E H
      map_vadd' := fun p v ↦ by simp
      cont := continuous_id.prodMk continuous_const }
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hs (x₀, y₀) hxy
  have hmaps : Set.MapsTo ι (Metric.ball x₀ r) s := fun x hx ↦
    hball (by simpa [ι, Metric.mem_ball, Prod.dist_eq, hr] using hx)
  have hts : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) g (ftaylorSeriesWithin ℝ g s) s :=
    hg.ftaylorSeriesWithin hs.uniqueDiffOn
  have hcomp := (hts.comp_continuousAffineMap ι).mono hmaps
  have h1 := hcomp.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
    Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self hr)
  rw [iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (Metric.mem_ball_self hr)] at h1
  have h2 : ftaylorSeriesWithin ℝ g s (x₀, y₀) k = iteratedFDeriv ℝ k g (x₀, y₀) := by
    simp only [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen k hs hxy]
  have hlin : ι.contLinear = ContinuousLinearMap.inl ℝ E H := rfl
  rw [hlin] at h1
  simpa [ι, h2, Function.comp_def] using h1.symm

private lemma iteratedFDeriv_intervalIntegral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → ℝ → ℂ} {s : Set E} (hs : IsOpen s)
    {a b : ℝ} (hab : a ≤ b) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f.uncurry (s ×ˢ Set.univ))
    {x₀ : E} (hx₀ : x₀ ∈ s) (k : ℕ) :
    iteratedFDeriv ℝ k (fun x ↦ ∫ θ in a..b, f x θ) x₀ =
      ∫ θ in a..b, iteratedFDeriv ℝ k (f · θ) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs x₀ hx₀
  let r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  have hcb_sub : Metric.closedBall x₀ r ⊆ s := fun x hx ↦
    hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (by dsimp only [r]; linarith))
  have hsU : IsOpen (s ×ˢ (Set.univ : Set ℝ)) := hs.prod isOpen_univ
  have hts_all : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f.uncurry
      (ftaylorSeriesWithin ℝ f.uncurry (s ×ˢ Set.univ)) (s ×ˢ Set.univ) :=
    hf.ftaylorSeriesWithin hsU.uniqueDiffOn
  have hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ q ∈ Metric.closedBall x₀ r ×ˢ Set.Icc a b,
      ‖ftaylorSeriesWithin ℝ f.uncurry (s ×ˢ Set.univ) q i‖ ≤ C := fun i ↦ by
    have hcont : ContinuousOn (fun q ↦ ftaylorSeriesWithin ℝ f.uncurry (s ×ˢ Set.univ) q i)
        (Metric.closedBall x₀ r ×ˢ Set.Icc a b) :=
      (hts_all.cont i (by simp)).mono (Set.prod_mono hcb_sub (Set.subset_univ _))
    exact ((isCompact_closedBall x₀ r).prod isCompact_Icc).exists_bound_of_continuousOn hcont
  choose C hC using hbound
  have hts_int := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (n := (⊤ : ℕ∞)) (C := C)
    (μ := MeasureTheory.volume) Metric.isOpen_ball
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.Ioc a b)) measurableSet_Ioc
    (by simp [Real.volume_Ioc])
    (hts_all.mono (Set.prod_mono (Metric.ball_subset_closedBall.trans hcb_sub) (Set.subset_univ _)))
    (fun x hx θ hθ i _ ↦ hC i (x, θ) ⟨Metric.ball_subset_closedBall hx, Set.Ioc_subset_Icc_self hθ⟩)
  have heq_f : (fun x ↦ ∫ θ in a..b, f x θ) = fun x ↦ ∫ θ in Set.Ioc a b, f x θ :=
    funext fun x ↦ intervalIntegral.integral_of_le hab
  rw [heq_f, intervalIntegral.integral_of_le hab]
  have h1 := hts_int.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
    Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self hr)
  rw [iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (Metric.mem_ball_self hr)] at h1
  rw [← h1]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  have hmem : (x₀, θ) ∈ s ×ˢ (Set.univ : Set ℝ) := ⟨hx₀, Set.mem_univ θ⟩
  have h2 : ftaylorSeriesWithin ℝ f.uncurry (s ×ˢ Set.univ) (x₀, θ) k =
      iteratedFDeriv ℝ k f.uncurry (x₀, θ) := by
    simp only [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen k hsU hmem]
  rw [h2, ← iteratedFDeriv_comp_affine_inl hsU hf hmem k]
  rfl

private lemma norm_iteratedFDeriv_cexp_mul_ofReal (w : ℂ) (j : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ j (fun x : ℝ ↦ Complex.exp (w * (x : ℂ))) u‖ =
      ‖w‖ ^ j * Real.exp (w.re * u) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hval : ∀ n : ℕ, iteratedDeriv n (fun x : ℝ ↦ Complex.exp (w * (x : ℂ))) =
      fun x : ℝ ↦ w ^ n * Complex.exp (w * (x : ℂ)) := by
    intro n
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x; rw [iteratedDeriv_succ, ih]
      have h1 : HasDerivAt (fun x : ℝ ↦ w * (x : ℂ)) w x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul w
      have h2 := h1.cexp.const_mul (w ^ n)
      convert h2.deriv using 1; ring
  rw [hval j, norm_mul, norm_pow, Complex.norm_exp]
  congr 2; simp [Complex.mul_re]

private lemma pow_mul_exp_neg_le_factorial_div {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * Real.exp (-c * x) ≤ (n.factorial : ℝ) / c ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (x := c * x) (mul_nonneg hc.le hx) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hexp : 0 < Real.exp (c * x) := Real.exp_pos _
  rw [mul_pow, div_le_iff₀ hfac] at h1
  rw [show -c * x = -(c * x) by ring, Real.exp_neg, le_div_iff₀ (pow_pos hc n)]
  calc x ^ n * (Real.exp (c * x))⁻¹ * c ^ n
      = (c ^ n * x ^ n) * (Real.exp (c * x))⁻¹ := by ring
    _ ≤ (Real.exp (c * x) * (n.factorial : ℝ)) * (Real.exp (c * x))⁻¹ := by gcongr
    _ = (n.factorial : ℝ) := by field_simp [hexp.ne']

private noncomputable def traceKernelFactor {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (α : MultiIndex (d + 1)) (j : Fin m)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (θ : ℝ) : ℂ :=
  let cc := poissonContourCenter hm c hc
  let R := poissonContourRadius hm c hc
  (circleMap 0 R θ * Complex.I) *
    (p.2 : ℂ) ^ (2 * m - MultiIndex.degree α) *
    Complex.I ^ (∑ i : Fin d, α i.castSucc) *
    (∏ i : Fin d, (p.1 i : ℂ) ^ (α i.castSucc)) *
    (Complex.I * circleMap cc R θ) ^ (α (Fin.last d)) *
    (dualPoly m c p.1 p.2 j).eval (circleMap cc R θ) /
    (plusFactorPoly m c p.1 p.2).eval (circleMap cc R θ)

private lemma poissonTraceMultiplier_eq_integral {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {α : MultiIndex (d + 1)} (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m)
    {μ t s : ℝ} (hμ : 0 < μ) (ξ' : EuclideanSpace ℝ (Fin d)) :
    poissonTraceMultiplier hm c hc μ α j t s ξ' =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (traceKernelFactor hm c hc α j (scaledFreqDir ξ' μ, scaledMuDir ξ' μ) θ *
          (freqScale ξ' μ : ℂ)) *
          Complex.exp ((Complex.I * (t : ℂ) *
            circleMap (poissonContourCenter hm c hc) (poissonContourRadius hm c hc) θ - (s : ℂ)) *
            (freqScale ξ' μ : ℂ)) := by
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  set ρ := freqScale ξ' μ
  have hρ : 0 < ρ := freqScale_pos_of_pos ξ' hμ
  have hρc : (freqScale ξ' μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqScale_pos_of_pos ξ' hμ).ne'
  set η := scaledFreqDir ξ' μ
  set μh := scaledMuDir ξ' μ
  rw [poissonTraceMultiplier_def,
    iteratedDeriv_poissonKernelSymbol hm hc ξ' hμ j (α (Fin.last d)) t]
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul, cc, R, ρ, η, μh]
  set I_val := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    circleMap 0 R θ * Complex.I *
      ((Complex.I * (ρ : ℂ) * circleMap cc R θ) ^ (α (Fin.last d)) *
        Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * circleMap cc R θ) *
        (dualPoly m c η μh j).eval (circleMap cc R θ) /
        ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval (circleMap cc R θ)))
  have hrearr : (μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
        (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
        (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ * I_val) *
        (((ρ ^ (-(2 * (m : ℝ) - (j : ℕ) - 1)) * Real.exp (-s * ρ) : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (((μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
          (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
          (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
          (((ρ ^ (-(2 * (m : ℝ) - (j : ℕ) - 1)) * Real.exp (-s * ρ) : ℝ) : ℂ))) * I_val) := by
    ring
  rw [hrearr]; congr 1
  dsimp only [I_val]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hdeg : (2 * m - MultiIndex.degree α) + (∑ i : Fin d, α i.castSucc) + α (Fin.last d) =
    2 * m := by
    have hd : MultiIndex.degree α = (∑ i : Fin d, α i.castSucc) + α (Fin.last d) := by
      simp only [MultiIndex.degree_def, Fin.sum_univ_castSucc]
    omega
  have hprod_eq : (2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
      (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) =
      (ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_pow, ← mul_pow]; congr 1
    simp only [η, scaledFreqDir_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, ρ]
    field_simp [hρc]
  have hμ_eq : (μ : ℂ) = (ρ : ℂ) * (μh : ℂ) := by
    simp only [μh, scaledMuDir_def, Complex.ofReal_mul, Complex.ofReal_inv, ρ]
    field_simp [hρc]
  have hrpow : (ρ ^ (-(2 * (m : ℝ) - (j : ℕ) - 1)) : ℝ) = ρ ^ ((j : ℕ) + 1) / ρ ^ (2 * m) := by
    rw [show -(2 * (m : ℝ) - (j : ℕ) - 1) = (((j : ℕ) + 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) by
          push_cast; ring,
      Real.rpow_sub hρ, Real.rpow_natCast, Real.rpow_natCast]
  have hexp_eq : Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * circleMap cc R θ) *
      (Real.exp (-s * ρ) : ℂ) =
      Complex.exp ((Complex.I * (t : ℂ) * circleMap cc R θ - (s : ℂ)) * (ρ : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hpow_comb : (ρ : ℂ) ^ (2 * m - MultiIndex.degree α) *
      (ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) * (ρ : ℂ) ^ (α (Fin.last d)) = (ρ : ℂ) ^ (2 * m) := by
    rw [← pow_add, ← pow_add, hdeg]
  have hp0 : ((ρ : ℂ) * (μh : ℂ)) ^ (2 * m - MultiIndex.degree α) =
      (ρ : ℂ) ^ (2 * m - MultiIndex.degree α) * (μh : ℂ) ^ (2 * m - MultiIndex.degree α) :=
    mul_pow _ _ _
  have hp1 : (2 * Real.pi * Complex.I : ℂ) ^ (∑ i : Fin d, α i.castSucc) =
      (2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
        Complex.I ^ (∑ i : Fin d, α i.castSucc) := mul_pow _ _ _
  have hp2 : (Complex.I * (ρ : ℂ) * circleMap cc R θ) ^ (α (Fin.last d)) =
      (ρ : ℂ) ^ (α (Fin.last d)) * (Complex.I * circleMap cc R θ) ^ (α (Fin.last d)) := by
    rw [show Complex.I * (ρ : ℂ) * circleMap cc R θ =
      (ρ : ℂ) * (Complex.I * circleMap cc R θ) by ring,
      mul_pow]
  dsimp only [traceKernelFactor]
  rw [Complex.ofReal_mul, hrpow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
    pow_succ, hμ_eq, hp0, hp1, hp2]
  calc (ρ : ℂ) ^ (2 * m - MultiIndex.degree α) * (μh : ℂ) ^ (2 * m - MultiIndex.degree α) *
        ((2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) * Complex.I ^ (∑ i : Fin d,
          α i.castSucc)) *
        (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
        ((ρ : ℂ) ^ (j : ℕ) * (ρ : ℂ) / (ρ : ℂ) ^ (2 * m) * (Real.exp (-s * ρ) : ℂ)) *
        (circleMap 0 R θ * Complex.I *
          ((ρ : ℂ) ^ (α (Fin.last d)) * (Complex.I * circleMap cc R θ) ^ (α (Fin.last d)) *
            Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * circleMap cc R θ) *
            (dualPoly m c η μh j).eval (circleMap cc R θ) /
            ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval (circleMap cc R θ))))
      = (((ρ : ℂ) ^ (2 * m - MultiIndex.degree α) *
            ((2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) * (∏ i : Fin d,
              (ξ' i : ℂ) ^ (α i.castSucc))) *
            (ρ : ℂ) ^ (α (Fin.last d))) *
            ((ρ : ℂ) ^ (j : ℕ) / ((ρ : ℂ) ^ (2 * m) * (ρ : ℂ) ^ (j : ℕ)))) *
        ((circleMap 0 R θ * Complex.I * (μh : ℂ) ^ (2 * m - MultiIndex.degree α) *
            Complex.I ^ (∑ i : Fin d, α i.castSucc) *
            (Complex.I * circleMap cc R θ) ^ (α (Fin.last d)) *
            (dualPoly m c η μh j).eval (circleMap cc R θ) /
            (plusFactorPoly m c η μh).eval (circleMap cc R θ)) * (ρ : ℂ) *
          (Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * circleMap cc R θ) *
            (Real.exp (-s * ρ) : ℂ))) := by
          ring
    _ = _ := by
        rw [hprod_eq, hexp_eq]
        have hcancel : (ρ : ℂ) ^ (2 * m - MultiIndex.degree α) *
            ((ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc))) *
            (ρ : ℂ) ^ (α (Fin.last d)) *
            ((ρ : ℂ) ^ (j : ℕ) / ((ρ : ℂ) ^ (2 * m) * (ρ : ℂ) ^ (j : ℕ))) =
            ∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc) := by
          calc _ = ((ρ : ℂ) ^ (2 * m -
            MultiIndex.degree α) * (ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
                  (ρ : ℂ) ^ (α (Fin.last d))) *
                  ((ρ : ℂ) ^ (j : ℕ) / ((ρ : ℂ) ^ (2 * m) * (ρ : ℂ) ^ (j : ℕ))) *
                  (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) := by ring
            _ = (ρ : ℂ) ^ (2 * m) * ((ρ : ℂ) ^ (j : ℕ) / ((ρ : ℂ) ^ (2 * m) * (ρ : ℂ) ^ (j : ℕ))) *
                  (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) := by rw [hpow_comb]
            _ = _ := by field_simp [pow_ne_zero _ hρ_ne]
        rw [hcancel]; ring

private lemma contDiffOn_traceKernelFactor {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (α : MultiIndex (d + 1)) (j : Fin m)
    {U : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hU_ne : ∀ p ∈ U, ∀ z ∈ Metric.sphere (poissonContourCenter hm c hc)
      (poissonContourRadius hm c hc),
      (halfSpaceSymbolPoly m c p.1 p.2).eval z ≠ 0 ∧ (plusFactorPoly m c p.1 p.2).eval z ≠ 0)
    (hU_deg : ∀ p ∈ U, (plusFactorPoly m c p.1 p.2).natDegree = m)
    (hU_cd : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (plusFactorPoly m c p.1 p.2).coeff k) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (traceKernelFactor hm c hc α j)) (U ×ˢ Set.univ) := by
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  have hR : 0 < R := poissonContourRadius_pos hm hc
  have hcm : ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      circleMap cc R q.2) := (contDiff_circleMap_real cc R).comp contDiff_snd
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z⁻¹) ({(0 : ℂ)}ᶜ : Set ℂ) :=
    ((contDiffOn_id : ContDiffOn ℂ (⊤ : ℕ∞) id ({(0 : ℂ)}ᶜ : Set ℂ)).inv
      fun _ hz ↦ Set.mem_compl_singleton_iff.1 hz).restrict_scalars ℝ
  have hcoeff_cd : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦ (plusFactorPoly m c q.1.1 q.1.2).coeff k)
      (U ×ˢ Set.univ) := fun k ↦
    (hU_cd k).comp (contDiffOn_fst (s := U ×ˢ Set.univ)) fun _ h ↦ h.1
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (plusFactorPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2)) (U ×ˢ Set.univ) := by
    have heq : Set.EqOn (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        (plusFactorPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2))
        (fun q ↦ ∑ r ∈ Finset.range (m + 1),
          (plusFactorPoly m c q.1.1 q.1.2).coeff r * (circleMap cc R q.2) ^ r)
        (U ×ˢ Set.univ) := fun q hq ↦ by
      dsimp only; rw [Polynomial.eval_eq_sum_range, hU_deg q.1 hq.1]
    exact (ContDiffOn.sum fun r _ ↦ (hcoeff_cd r).mul (hcm.pow r).contDiffOn).congr heq
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (dualPoly m c q.1.1 q.1.2 j).eval (circleMap cc R q.2)) (U ×ˢ Set.univ) := by
    have heq : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        (dualPoly m c q.1.1 q.1.2 j).eval (circleMap cc R q.2)) =
        fun q ↦ (-Complex.I) ^ (j : ℕ) * ∑ s ∈ Finset.range (m - (j : ℕ)),
          (plusFactorPoly m c q.1.1 q.1.2).coeff ((j : ℕ) + 1 + s) * (circleMap cc R q.2) ^ s :=
      funext fun q ↦ by
        rw [dualPoly_def, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
          map_sum]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ by simp
    rw [heq]
    exact contDiffOn_const.mul (ContDiffOn.sum fun s _ ↦ (hcoeff_cd _).mul (hcm.pow s).contDiffOn)
  have hηc : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (q.1.1 i : ℂ)) := fun i ↦
    (Complex.ofRealCLM.contDiff.of_le le_top).comp
      (((EuclideanSpace.proj (𝕜 :=
        ℝ) i).contDiff.of_le le_top).comp (contDiff_fst.comp contDiff_fst))
  have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      ∏ i : Fin d, (q.1.1 i : ℂ) ^ (α i.castSucc)) := by
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction with
    | empty => simpa using contDiff_const
    | insert a s ha ih => simp only [Finset.prod_insert ha]; exact ((hηc a).pow _).mul ih
  have hP_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      ((plusFactorPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2))⁻¹) (U ×ˢ Set.univ) :=
    hinv_cd.comp hP_cd fun q hq ↦ Set.mem_compl_singleton_iff.2
      (hU_ne q.1 hq.1 (circleMap cc R q.2) (circleMap_mem_sphere cc hR.le q.2)).2
  have hμc : ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦ (q.1.2 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp (contDiff_snd.comp contDiff_fst)
  have hpre : ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (circleMap 0 R q.2 * Complex.I) *
        (q.1.2 : ℂ) ^ (2 * m - MultiIndex.degree α) *
        Complex.I ^ (∑ i : Fin d, α i.castSucc) *
        (∏ i : Fin d, (q.1.1 i : ℂ) ^ (α i.castSucc)) *
        (Complex.I * circleMap cc R q.2) ^ (α (Fin.last d))) :=
    (((((contDiff_circleMap_real 0 R).comp contDiff_snd).mul contDiff_const).mul
      (hμc.pow (2 * m - MultiIndex.degree α))).mul contDiff_const).mul hprod_cd |>.mul
      ((contDiff_const.mul hcm).pow (α (Fin.last d)))
  have heqA : Function.uncurry (traceKernelFactor hm c hc α j) =
      fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        ((circleMap 0 R q.2 * Complex.I) *
          (q.1.2 : ℂ) ^ (2 * m - MultiIndex.degree α) *
          Complex.I ^ (∑ i : Fin d, α i.castSucc) *
          (∏ i : Fin d, (q.1.1 i : ℂ) ^ (α i.castSucc)) *
          (Complex.I * circleMap cc R q.2) ^ (α (Fin.last d)) *
          (dualPoly m c q.1.1 q.1.2 j).eval (circleMap cc R q.2)) *
        ((plusFactorPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2))⁻¹ :=
    funext fun q ↦ by simp only [Function.uncurry, traceKernelFactor, div_eq_mul_inv, cc, R]
  rw [heqA]
  exact (hpre.contDiffOn.mul hQ_cd).mul hP_inv

private lemma norm_two_pi_smul_sq {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) :
    ‖(2 * Real.pi) • ξ'‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ'‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]

private lemma isOpen_freqScalePos (d : ℕ) :
    IsOpen {q : EuclideanSpace ℝ (Fin d) × ℝ | 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2} :=
  isOpen_lt continuous_const
    ((continuous_const.mul (continuous_fst.norm.pow 2)).add (continuous_snd.pow 2))

private lemma contDiffOn_freqScale_open (d : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ freqScale q.1 q.2)
      {q | 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2} := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ freqScale q.1 q.2) =
      fun q ↦ ((2 * Real.pi) ^ 2 * (∑ i : Fin d, (q.1 i) ^ 2) + q.2 ^ 2) ^ ((1 : ℝ) / 2) :=
    funext fun q ↦ by
      rw [freqScale_def, norm_two_pi_smul_sq, Real.sqrt_eq_rpow, EuclideanSpace.norm_sq_eq]
      congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (q.1 i) ^ 2) := fun i ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le le_top).comp contDiff_fst).pow 2
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (2 * Real.pi) ^ 2 * (∑ i : Fin d, (q.1 i) ^ 2) + q.2 ^ 2) :=
    (contDiff_const.mul (ContDiff.sum fun i _ ↦ hcoord i)).add (contDiff_snd.pow 2)
  rw [heq]
  intro q hq
  have hne : (2 * Real.pi) ^ 2 * (∑ i : Fin d, (q.1 i) ^ 2) + q.2 ^ 2 ≠ 0 := by
    have hnorm_sq : (∑ i : Fin d, (q.1 i) ^ 2) = ‖q.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]; exact ne_of_gt hq
  exact (hsq.contDiffAt.rpow_const_of_ne (p := (1 : ℝ) / 2) hne).contDiffWithinAt

private lemma contDiffOn_scaledDir_open (d : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (scaledFreqDir q.1 q.2, scaledMuDir q.1 q.2))
      {q | 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2} := by
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (freqScale q.1 q.2)⁻¹)
      {q | 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2} :=
    (contDiffOn_freqScale_open d).inv fun q hq ↦ by
      rw [freqScale_def, norm_two_pi_smul_sq]; exact (Real.sqrt_pos.2 hq).ne'
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (2 * Real.pi) • q.1) :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).contDiff.of_le le_top
  exact ((hinv.smul hlin.contDiffOn).prodMk (hinv.mul contDiffOn_snd)).congr fun q _ ↦ by
    simp only [scaledFreqDir_def, scaledMuDir_def]; rfl

private lemma isCompact_scaledHemisphere (d : ℕ) :
    IsCompact {q : EuclideanSpace ℝ (Fin d) × ℝ |
      (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2} := by
  have hbd : Bornology.IsBounded {q : EuclideanSpace ℝ (Fin d) × ℝ |
      (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2} :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) (r := 1)).subset
      fun q hq ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
        have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
        have h1 : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2, sq_nonneg ‖q.1‖, hq.1]
        have h2 : ‖q.1‖ ≤ 1 := by nlinarith [norm_nonneg q.1]
        have h3 : |q.2| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖q.1‖, hq.1]
        exact ⟨h2, by simpa [Real.norm_eq_abs] using h3⟩
  have hcl : IsClosed {q : EuclideanSpace ℝ (Fin d) × ℝ |
      (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2} :=
    (isClosed_eq ((continuous_const.mul (continuous_fst.norm.pow 2)).add (continuous_snd.pow 2))
      continuous_const).inter (isClosed_le continuous_const continuous_snd)
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

private lemma contDiffOn_traceKernelFactor_mul_freqScale {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (α : MultiIndex (d + 1)) (j : Fin m) :
    ∃ WU : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsOpen WU ∧
      (∀ q ∈ WU, 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2) ∧
      {q : EuclideanSpace ℝ (Fin d) × ℝ | (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧
        0 ≤ q.2} ⊆ WU ∧
      (∀ {μ : ℝ}, 0 < μ → ∀ v : EuclideanSpace ℝ (Fin d), (v, μ) ∈ WU) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
          traceKernelFactor hm c hc α j (scaledFreqDir q.1.1 q.1.2, scaledMuDir q.1.1 q.1.2) q.2 *
            (freqScale q.1.1 q.1.2 : ℂ)) (WU ×ˢ Set.univ) := by
  have hc₀ : 0 < poissonContourC₀ hm c hc := poissonContourC₀_pos hm hc
  obtain ⟨U, hU_open, hSU, hU_ne, hU_deg, hU_cd⟩ :=
    exists_open_nhds_hemisphere_contDiffOn_plusFactorPoly_coeff hm hc hc₀
      (poissonContour_root_bounds hm hc)
  rw [← poissonContourCenter_def hm c hc, ← poissonContourRadius_def hm c hc] at hU_ne
  have hA_cd := contDiffOn_traceKernelFactor hm hc α j hU_ne hU_deg hU_cd
  let W : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {q | 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2}
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ (scaledFreqDir q.1 q.2, scaledMuDir q.1 q.2)
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ W := contDiffOn_scaledDir_open d
  let WU : Set (EuclideanSpace ℝ (Fin d) × ℝ) := W ∩ Φ ⁻¹' U
  refine ⟨WU, hΦ_cd.continuousOn.isOpen_inter_preimage (isOpen_freqScalePos d) hU_open,
    fun _ h ↦ h.1, ?_, ?_, ?_⟩
  · intro q hq
    have hW : q ∈ W := by change 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2; linarith [hq.1]
    have hρ : 0 < freqScale q.1 q.2 := by
      rw [freqScale_def, norm_two_pi_smul_sq]; exact Real.sqrt_pos.2 hW
    exact ⟨hW, hSU ⟨norm_sq_scaledFreqDir_add_scaledMuDir_sq hρ, scaledMuDir_nonneg q.1 hq.2⟩⟩
  · intro μ hμ v
    have hW : (v, μ) ∈ W := by change 0 < (2 * Real.pi) ^ 2 * ‖v‖ ^ 2 + μ ^ 2; positivity
    have hρ : 0 < freqScale v μ := freqScale_pos_of_pos v hμ
    exact ⟨hW, hSU ⟨norm_sq_scaledFreqDir_add_scaledMuDir_sq hρ, scaledMuDir_nonneg v hμ.le⟩⟩
  · have hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        (freqScale q.1.1 q.1.2 : ℂ)) (WU ×ˢ Set.univ) :=
      (Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn
        (((contDiffOn_freqScale_open d).mono Set.inter_subset_left).comp
          (contDiffOn_fst (s := WU ×ˢ Set.univ)) fun _ h ↦ h.1)
    exact (hA_cd.comp ((hΦ_cd.mono Set.inter_subset_left).prodMap contDiffOn_id)
      fun q hq ↦ ⟨hq.1.2, Set.mem_univ _⟩).mul hρ_cd

private lemma contDiff_mul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ f x * g x) :=
  (((ContinuousLinearMap.mul ℝ ℂ).contDiff.of_le le_top).comp hf).clm_apply hg

private lemma contDiff_exp_contour_factor {d : ℕ} (cc : ℂ) (R : ℝ) {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Complex.exp ((Complex.I * (t : ℂ) * circleMap cc R q.2 -
        (s : ℂ)) * (freqScale q.1 μ : ℂ))) := by
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    ((contDiff_id : ContDiff ℂ (⊤ : ℕ∞) id).cexp).restrict_scalars ℝ
  have hρ_gl : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ freqScale q.1 μ) :=
    (contDiffOn_freqScale_open d).comp_contDiff (contDiff_fst.prodMk contDiff_const)
      fun q ↦ by change 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + μ ^ 2; positivity
  have hρc : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (freqScale q.1 μ : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp hρ_gl
  have hcm : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ circleMap cc R q.2) :=
    (contDiff_circleMap_real cc R).comp contDiff_snd
  have hfac : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Complex.I * (t : ℂ) * circleMap cc R q.2 - (s : ℂ)) :=
    (contDiff_mul_complex contDiff_const hcm).sub contDiff_const
  exact hexp.comp (contDiff_mul_complex hfac hρc)

private lemma contDiff_slice_param {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (E × ℝ) × ℝ → F} {WU : Set (E × ℝ)} {μ : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (WU ×ˢ Set.univ))
    (hslice : ∀ v : E, (v, μ) ∈ WU) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × ℝ ↦ g ((q.1, μ), q.2)) :=
  hg.comp_contDiff ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    fun q ↦ ⟨hslice q.1, Set.mem_univ _⟩

private lemma contDiff_slice_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (E × ℝ) × ℝ → F} {WU : Set (E × ℝ)} {μ θ : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (WU ×ˢ Set.univ))
    (hslice : ∀ v : E, (v, μ) ∈ WU) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : E ↦ g ((v, μ), θ)) :=
  hg.comp_contDiff ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    fun v ↦ ⟨hslice v, Set.mem_univ _⟩

private lemma contDiff_intervalIntegral_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ ∫ θ in a..b, F (x, θ)) :=
  ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞)) hF

private lemma contDiff_poissonTraceMultiplier {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {α : MultiIndex (d + 1)} (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m)
    {μ t s : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ (⊤ : ℕ∞) (poissonTraceMultiplier hm c hc μ α j t s) := by
  obtain ⟨WU, _, _, _, hslice, hg₁_cd⟩ :=
    contDiffOn_traceKernelFactor_mul_freqScale hm hc α j
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  let g₁ : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → ℂ := fun q ↦
    traceKernelFactor hm c hc α j (scaledFreqDir q.1.1 q.1.2, scaledMuDir q.1.1 q.1.2) q.2 *
      (freqScale q.1.1 q.1.2 : ℂ)
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun q ↦
    g₁ ((q.1, μ), q.2) *
      Complex.exp ((Complex.I * (t : ℂ) * circleMap cc R q.2 - (s : ℂ)) * (freqScale q.1 μ : ℂ))
  have hrepr : poissonTraceMultiplier hm c hc μ α j t s =
      fun ξ' ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (ξ', θ) :=
    funext fun ξ' ↦ poissonTraceMultiplier_eq_integral hm hc hα j hμ ξ'
  rw [hrepr]
  have hg₁_gl : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ g₁ ((q.1, μ), q.2)) :=
    contDiff_slice_param hg₁_cd (hslice hμ)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_mul_complex hg₁_gl (contDiff_exp_contour_factor cc R hμ t s)
  exact contDiff_mul_complex contDiff_const
    (contDiff_intervalIntegral_complex hF_cd 0 (2 * Real.pi))

private lemma norm_iteratedFDeriv_slice_inl_le {E H F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (E × H)} (hU : IsOpen U) {g : E × H → F}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : E} {y : H} (hxy : (x, y) ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun v ↦ g (v, y)) x‖ ≤ ‖iteratedFDeriv ℝ k g (x, y)‖ := by
  rw [iteratedFDeriv_comp_affine_inl hU hg hxy k]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ k g (x, y)‖ * ∏ _ : Fin k, ‖ContinuousLinearMap.inl ℝ E H‖
      ≤ ‖iteratedFDeriv ℝ k g (x, y)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E H)
    _ = ‖iteratedFDeriv ℝ k g (x, y)‖ := mul_one _

private lemma norm_iteratedFDeriv_normalized_trace_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {WU W : Set (E × ℝ)} (hWU_open : IsOpen WU)
    (hW_open : IsOpen W)
    {g₁ : (E × ℝ) × ℝ → ℂ} {ρfn : E × ℝ → ℝ}
    (hg₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) g₁ (WU ×ˢ Set.univ))
    (hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρfn W)
    {cc : ℂ} {R Y c₀ : ℝ} (hY : 0 ≤ Y)
    (hzn : ∀ θ, ‖circleMap cc R θ‖ ≤ 2 * Y)
    (hzim : ∀ θ, c₀ / 2 ≤ (circleMap cc R θ).im)
    {k : ℕ} {B₁ Dρ : ℝ} (hB₁_pos : 0 < B₁) (hDρ_ge1 : 1 ≤ Dρ)
    {v₀ : E} {μ₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hslice_WU : ∀ v : E, (v, μ₀) ∈ WU) (hslice_W : ∀ v : E, (v, μ₀) ∈ W)
    (hρ_v₀ : ρfn (v₀, μ₀) = 1)
    (hg₁_b : ∀ i ≤ k, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖iteratedFDeriv ℝ i g₁ ((v₀, μ₀), θ)‖ ≤ B₁)
    (hρ_b : ∀ i ≤ k, ‖iteratedFDeriv ℝ i ρfn (v₀, μ₀)‖ ≤ Dρ) :
    let L_w := max 1 (2 * Y + 1)
    let cmin := min (c₀ / 2) 1
    let S_bin := ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * B₁ * ((k - i).factorial : ℝ) * L_w ^ (k - i) * Dρ ^ (k - i)
    ‖iteratedFDeriv ℝ k (fun v : E ↦
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g₁ ((v, μ₀), θ) *
            Complex.exp ((Complex.I * (a : ℂ) * circleMap cc R θ - (b : ℂ)) *
              (ρfn (v, μ₀) : ℂ))) v₀‖ ≤
      S_bin * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) := by
  intro L_w cmin S_bin
  have hLw_ge1 : 1 ≤ L_w := le_max_left _ _
  let F_int : E → ℝ → ℂ := fun v θ ↦
    g₁ ((v, μ₀), θ) *
      Complex.exp ((Complex.I * (a : ℂ) * circleMap cc R θ - (b : ℂ)) * (ρfn (v, μ₀) : ℂ))
  have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    ((contDiff_id : ContDiff ℂ (⊤ : ℕ∞) id).cexp).restrict_scalars ℝ
  have hρv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : E ↦ ρfn (v, μ₀)) :=
    hρ_cd.comp_contDiff (contDiff_id.prodMk contDiff_const) hslice_W
  have hcmap_cd : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ circleMap cc R θ) :=
    contDiff_const.add (contDiff_const.mul
      (hexp_cd.comp
        (contDiff_mul_complex (Complex.ofRealCLM.contDiff.of_le le_top) contDiff_const)))
  have hexp_F_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦
      Complex.exp ((Complex.I * (a : ℂ) * circleMap cc R p.2 - (b : ℂ)) * (ρfn (p.1, μ₀) : ℂ))) :=
    hexp_cd.comp (contDiff_mul_complex
      ((contDiff_mul_complex contDiff_const (hcmap_cd.comp contDiff_snd)).sub contDiff_const)
      ((Complex.ofRealCLM.contDiff.of_le le_top).comp (hρv_cd.comp contDiff_fst)))
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F_int.uncurry :=
    contDiff_mul_complex (contDiff_slice_param hg₁_cd hslice_WU) hexp_F_cd
  let M_c : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hMc_norm : ‖M_c‖ ≤ (2 * Real.pi)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
      simp only [M_c, ContinuousLinearMap.mul_apply', norm_mul, norm_inv, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          le_rfl]
  have hint_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int v θ) :=
    contDiff_intervalIntegral_complex hF_cd 0 (2 * Real.pi)
  have h1 := M_c.norm_iteratedFDeriv_comp_left (x := v₀) hint_cd.contDiffAt (n := k) (by simp)
  rw [iteratedFDeriv_intervalIntegral_eq isOpen_univ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hF_cd.contDiffOn (Set.mem_univ v₀) k] at h1
  have hpt_F : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ‖iteratedFDeriv ℝ k (F_int · θ) v₀‖ ≤
        S_bin * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) := by
    intro θ hθ
    have hθI : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hθ
    let f1 : E → ℂ := fun v ↦ g₁ ((v, μ₀), θ)
    let w : ℂ := Complex.I * (a : ℂ) * circleMap cc R θ - (b : ℂ)
    let f2 : E → ℂ := fun v ↦ Complex.exp (w * (ρfn (v, μ₀) : ℂ))
    have hf1_cd : ContDiff ℝ (⊤ : ℕ∞) f1 := contDiff_slice_const hg₁_cd hslice_WU
    have hexp_w : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ Complex.exp (w * (u : ℂ))) :=
      hexp_cd.comp (contDiff_mul_complex contDiff_const (Complex.ofRealCLM.contDiff.of_le le_top))
    have hf2_cd : ContDiff ℝ (⊤ : ℕ∞) f2 := hexp_w.comp hρv_cd
    have hle_mul := norm_iteratedFDeriv_mul_le hf1_cd hf2_cd v₀ (n := k) (by simp)
    have hf1_b : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f1 v₀‖ ≤ B₁ := fun i hi ↦ by
      have hslice_g : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ g₁ (p, θ)) WU :=
        hg₁_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun p hp ↦ ⟨hp, Set.mem_univ _⟩
      exact (norm_iteratedFDeriv_slice_inl_le hWU_open hslice_g (hslice_WU v₀) i).trans
        ((norm_iteratedFDeriv_slice_inl_le (hWU_open.prod isOpen_univ) hg₁_cd
          ⟨hslice_WU v₀, Set.mem_univ θ⟩ i).trans (hg₁_b i hi θ hθI))
    have hρ_b' : ∀ r, 1 ≤ r → r ≤ k → ‖iteratedFDeriv ℝ r (fun v ↦ ρfn (v, μ₀)) v₀‖ ≤ Dρ ^ r :=
      fun r hr1 hrk ↦
        (norm_iteratedFDeriv_slice_inl_le hW_open hρ_cd (hslice_W v₀) r).trans
          ((hρ_b r hrk).trans (by simpa [pow_one] using pow_le_pow_right₀ hDρ_ge1 hr1))
    have hw_norm : ‖w‖ ≤ L_w * (a + b) := by
      have h1 := hzn θ
      calc ‖w‖ ≤ ‖Complex.I * (a : ℂ) * circleMap cc R θ‖ + ‖(b : ℂ)‖ := norm_sub_le _ _
        _ = a * ‖circleMap cc R θ‖ + b := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
        _ ≤ a * (2 * Y) + b := by gcongr
        _ ≤ (2 * Y + 1) * (a + b) := by nlinarith
        _ ≤ L_w * (a + b) := by gcongr; exact le_max_right _ _
    have hw_re : w.re ≤ -cmin * (a + b) := by
      have h1 := hzim θ
      have hre : w.re = -(a * (circleMap cc R θ).im) - b := by
        simp [w, Complex.sub_re, Complex.mul_re, Complex.mul_im]
      have hc1 : cmin ≤ c₀ / 2 := min_le_left _ _
      have hc2 : cmin ≤ 1 := min_le_right _ _
      nlinarith
    have hf2_b : ∀ r ≤ k, ‖iteratedFDeriv ℝ r f2 v₀‖ ≤
        (r.factorial : ℝ) * (L_w ^ r * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b))) * Dρ ^ r :=
      fun r hrk ↦ by
        refine norm_iteratedFDeriv_comp_le hexp_w hρv_cd (by simp) v₀
          (C := L_w ^ r * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b))) (D := Dρ)
          (fun l hl ↦ ?_) (fun l hl1 hlr ↦ hρ_b' l hl1 (hlr.trans hrk))
        rw [norm_iteratedFDeriv_cexp_mul_ofReal, hρ_v₀, mul_one]
        have hwl : ‖w‖ ^ l ≤ L_w ^ r * (1 + (a + b) ^ k) := by
          have h1 : ‖w‖ ^ l ≤ (L_w * (a + b)) ^ l := pow_le_pow_left₀ (norm_nonneg _) hw_norm l
          rw [mul_pow] at h1
          have h2 : L_w ^ l ≤ L_w ^ r := pow_le_pow_right₀ hLw_ge1 hl
          have h3 : (a + b) ^ l ≤ 1 + (a + b) ^ k := by
            by_cases hab1 : a + b ≤ 1
            · linarith [pow_le_one₀ (by positivity : 0 ≤ a + b) hab1 (n := l),
                show (0 : ℝ) ≤ (a + b) ^ k by positivity]
            · push Not at hab1
              linarith [pow_le_pow_right₀ hab1.le (hl.trans hrk)]
          exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
        exact mul_le_mul hwl (Real.exp_le_exp.2 hw_re) (Real.exp_pos _).le (by positivity)
    calc ‖iteratedFDeriv ℝ k (F_int · θ) v₀‖
        ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f1 v₀‖ * ‖iteratedFDeriv ℝ (k - i) f2 v₀‖ :=
              hle_mul
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * B₁ * (((k - i).factorial : ℝ) *
              (L_w ^ (k - i) * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b))) * Dρ ^ (k - i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
          gcongr
          · exact hf1_b i hik
          · exact hf2_b (k - i) (Nat.sub_le k i)
      _ = S_bin * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) := by
          dsimp only [S_bin]; rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦
    hpt_F θ (Set.uIoc_subset_uIcc hθ)
  have hfn_eq : (fun v : E ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int v θ) =
        M_c ∘ fun v ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int v θ :=
    funext fun v ↦ by simp [M_c]
  rw [hfn_eq]
  calc ‖iteratedFDeriv ℝ k (M_c ∘ fun v ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int v θ) v₀‖
      ≤ ‖M_c‖ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedFDeriv ℝ k (F_int · θ) v₀‖ := h1
    _ ≤ (2 * Real.pi)⁻¹ * (S_bin * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) *
          |2 * Real.pi - 0|) :=
        mul_le_mul hMc_norm hint_le (norm_nonneg _) (by positivity)
    _ = S_bin * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) := by
        rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        field_simp [Real.pi_ne_zero]

private lemma exists_norm_iteratedFDeriv_poissonTraceMultiplier_le_freqScale {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {α : MultiIndex (d + 1)} (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ t s : ℝ}, 0 < μ → 0 < t → 0 < s → ∀ ξ' : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ k (poissonTraceMultiplier hm c hc μ α j t s) ξ'‖ ≤
          (C / (t + s)) / (freqScale ξ' μ) ^ k := by
  obtain ⟨WU, hWU_open, hWU_W, hH_sub, hslice, hg₁_cd⟩ :=
    contDiffOn_traceKernelFactor_mul_freqScale hm hc α j
  let H : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2}
  have hH_comp : IsCompact H := isCompact_scaledHemisphere d
  have hW_open : IsOpen {q : EuclideanSpace ℝ (Fin d) × ℝ | 0 < (2 * Real.pi) ^ 2 * ‖q.1‖ ^ 2 +
    q.2 ^ 2} :=
    isOpen_freqScalePos d
  let g₁ : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → ℂ := fun q ↦
    traceKernelFactor hm c hc α j (scaledFreqDir q.1.1 q.1.2, scaledMuDir q.1.1 q.1.2) q.2 *
      (freqScale q.1.1 q.1.2 : ℂ)
  have hWU_prod_open : IsOpen (WU ×ˢ (Set.univ : Set ℝ)) := hWU_open.prod isOpen_univ
  have hMg₁_ex : ∀ i : ℕ, ∃ M : ℝ, ∀ q ∈ H ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖iteratedFDeriv ℝ i g₁ q‖ ≤ M := fun i ↦
    (hH_comp.prod isCompact_Icc).exists_bound_of_continuousOn
      ((hg₁_cd.continuousOn_iteratedFDerivWithin (by simp) hWU_prod_open.uniqueDiffOn).mono
        (Set.prod_mono hH_sub (Set.subset_univ _)) |>.congr fun q hq ↦
          (iteratedFDerivWithin_of_isOpen i hWU_prod_open ⟨hH_sub hq.1, Set.mem_univ _⟩).symm)
  choose Mg₁ hMg₁ using hMg₁_ex
  have hMρ_ex : ∀ i : ℕ, ∃ M : ℝ, ∀ q ∈ H,
      ‖iteratedFDeriv ℝ i (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ freqScale p.1 p.2) q‖ ≤ M :=
    fun i ↦ hH_comp.exists_bound_of_continuousOn
      (((contDiffOn_freqScale_open d).continuousOn_iteratedFDerivWithin (by simp)
        hW_open.uniqueDiffOn).mono (fun q hq ↦ hWU_W q (hH_sub hq)) |>.congr fun q hq ↦
          (iteratedFDerivWithin_of_isOpen i hW_open (hWU_W q (hH_sub hq))).symm)
  choose Mρ hMρ using hMρ_ex
  let B₁ : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), max (Mg₁ i) 0
  let Dρ : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), max (Mρ i) 0
  have hB₁_pos : 0 < B₁ := by positivity
  have hDρ_ge1 : 1 ≤ Dρ := by
    have : (0 : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), max (Mρ i) 0 :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  have hc₀ : 0 < poissonContourC₀ hm c hc := poissonContourC₀_pos hm hc
  let Y : ℝ := (poissonContourR₀ hm c hc ^ 2 +
    poissonContourC₀ hm c hc ^ 2) / poissonContourC₀ hm c hc
  let L_w : ℝ := max 1 (2 * Y + 1)
  let cmin : ℝ := min (poissonContourC₀ hm c hc / 2) 1
  have hcmin : 0 < cmin := lt_min (by linarith) one_pos
  let S_bin : ℝ := ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * B₁ * ((k - i).factorial : ℝ) * L_w ^ (k - i) * Dρ ^ (k - i)
  have hLw_ge1 : 1 ≤ L_w := le_max_left _ _
  have hS_bin_pos : 0 < S_bin := by
    have h0 : (0 : ℝ) < (k.choose k : ℝ) * B₁ * ((k - k).factorial : ℝ) * L_w ^ (k - k) * Dρ ^ (k -
      k) := by
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.factorial_zero,
        pow_zero, mul_one]; exact hB₁_pos
    dsimp only [S_bin]
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (f := fun i : ℕ ↦ (k.choose i : ℝ) * B₁ * ((k - i).factorial : ℝ) * L_w ^ (k - i) * Dρ ^ (k -
        i))
      (fun i _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self k)))
  let F_exp : ℝ := ((1 : ℕ).factorial : ℝ) / cmin ^ 1 + ((k + 1).factorial : ℝ) / cmin ^ (k + 1)
  have hF_exp_pos : 0 < F_exp := by positivity
  refine ⟨S_bin * F_exp, by positivity, fun {μ t s} hμ ht hs ξ₀' ↦ ?_⟩
  set ρ₀ := freqScale ξ₀' μ
  have hρ₀ : 0 < ρ₀ := freqScale_pos_of_pos ξ₀' hμ
  set v₀ : EuclideanSpace ℝ (Fin d) := ρ₀⁻¹ • ξ₀'
  set μ₀ : ℝ := ρ₀⁻¹ * μ
  have hμ₀ : 0 < μ₀ := mul_pos (inv_pos.2 hρ₀) hμ
  set a : ℝ := t * ρ₀
  set b : ℝ := s * ρ₀
  have ha : 0 < a := mul_pos ht hρ₀
  have hb : 0 < b := mul_pos hs hρ₀
  have hv₀H : (v₀, μ₀) ∈ H := by
    refine ⟨?_, hμ₀.le⟩
    rw [← norm_two_pi_smul_sq, smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ₀),
      mul_pow, mul_pow, ← mul_add, ← freqScale_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hρ₀.ne')]
  have hρ_v₀ : freqScale v₀ μ₀ = 1 := by
    rw [freqScale_def, norm_two_pi_smul_sq, hv₀H.1, Real.sqrt_one]
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  have hR_pos : 0 < R := poissonContourRadius_pos hm hc
  let N : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g₁ ((v, μ₀), θ) *
        Complex.exp ((Complex.I * (a : ℂ) * circleMap cc R θ - (b : ℂ)) * (freqScale v μ₀ : ℂ))
  have hN_eq_M : N = poissonTraceMultiplier hm c hc μ₀ α j a b :=
    funext fun v ↦ (poissonTraceMultiplier_eq_integral hm hc hα j hμ₀ v).symm
  have hN_cd : ContDiff ℝ (⊤ : ℕ∞) N := hN_eq_M ▸ contDiff_poissonTraceMultiplier hm hc hα j hμ₀
  have hscale : poissonTraceMultiplier hm c hc μ α j t s = fun ξ' ↦ (ρ₀ : ℂ) * N (ρ₀⁻¹ • ξ') := by
    funext ξ'
    rw [poissonTraceMultiplier_eq_integral hm hc hα j hμ ξ']
    have hξ : ξ' = ρ₀ • (ρ₀⁻¹ • ξ') := by rw [smul_smul, mul_inv_cancel₀ hρ₀.ne', one_smul]
    have hμe : μ = ρ₀ * μ₀ := by simp only [μ₀]; field_simp [hρ₀.ne']
    have hf1 : freqScale ξ' μ = ρ₀ * freqScale (ρ₀⁻¹ • ξ') μ₀ := by
      conv_lhs => rw [hξ, hμe]; exact freqScale_smul hρ₀ _ _
    have hf2 : scaledFreqDir ξ' μ = scaledFreqDir (ρ₀⁻¹ • ξ') μ₀ := by
      conv_lhs => rw [hξ, hμe]; exact scaledFreqDir_smul hρ₀ _ _
    have hf3 : scaledMuDir ξ' μ = scaledMuDir (ρ₀⁻¹ • ξ') μ₀ := by
      conv_lhs => rw [hξ, hμe]; exact scaledMuDir_smul hρ₀ _ _
    dsimp only [N]
    rw [mul_left_comm (ρ₀ : ℂ), ← intervalIntegral.integral_const_mul (ρ₀ : ℂ)]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g₁]
    rw [hf1, hf2, hf3, Complex.ofReal_mul]
    have hexp_s : (Complex.I * (t : ℂ) * circleMap cc R θ - (s : ℂ)) *
          ((ρ₀ : ℂ) * (freqScale (ρ₀⁻¹ • ξ') μ₀ : ℂ)) =
        (Complex.I * (a : ℂ) * circleMap cc R θ - (b : ℂ)) * (freqScale (ρ₀⁻¹ • ξ') μ₀ : ℂ) := by
      simp only [a, b, Complex.ofReal_mul]; ring
    rw [hexp_s]; ring
  have hL_bound : ‖iteratedFDeriv ℝ k (poissonTraceMultiplier hm c hc μ α j t s) ξ₀'‖ ≤
      ρ₀ * (ρ₀⁻¹ ^ k * ‖iteratedFDeriv ℝ k N v₀‖) := by
    let L_sc : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ρ₀⁻¹ • ContinuousLinearMap.id ℝ _
    let M_ρ : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (ρ₀ : ℂ)
    have hcomp_eq : poissonTraceMultiplier hm c hc μ α j t s = M_ρ ∘ (N ∘ L_sc) := by
      funext ξ'; rw [hscale]; simp [M_ρ, L_sc]
    rw [hcomp_eq]
    have h1 := M_ρ.norm_iteratedFDeriv_comp_left (x := ξ₀')
      ((hN_cd.comp L_sc.contDiff).contDiffAt) (n := k) (by simp)
    have hMρ_norm : ‖M_ρ‖ ≤ ρ₀ := ContinuousLinearMap.opNorm_le_bound _ hρ₀.le fun z ↦ by
      simp only [M_ρ, ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρ₀, le_rfl]
    have h2 : ‖iteratedFDeriv ℝ k (N ∘ L_sc) ξ₀'‖ ≤ ρ₀⁻¹ ^ k * ‖iteratedFDeriv ℝ k N v₀‖ := by
      rw [L_sc.iteratedFDeriv_comp_right hN_cd ξ₀' (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hLnorm : ‖L_sc‖ ≤ ρ₀⁻¹ :=
        ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hρ₀).le fun v ↦ by
        simp only [L_sc, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ₀), le_rfl]
      have hprod_le : (∏ _ : Fin k, ‖L_sc‖) ≤ ρ₀⁻¹ ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hLnorm k
      calc ‖iteratedFDeriv ℝ k N (L_sc ξ₀')‖ * ∏ _ : Fin k, ‖L_sc‖
          ≤ ‖iteratedFDeriv ℝ k N v₀‖ * ρ₀⁻¹ ^ k :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ = ρ₀⁻¹ ^ k * ‖iteratedFDeriv ℝ k N v₀‖ := mul_comm _ _
    exact h1.trans (mul_le_mul hMρ_norm h2 (norm_nonneg _) hρ₀.le)
  have hN_bound : ‖iteratedFDeriv ℝ k N v₀‖ ≤
      S_bin * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) :=
    norm_iteratedFDeriv_normalized_trace_le hWU_open hW_open hg₁_cd (contDiffOn_freqScale_open d)
      (by positivity : 0 ≤ Y)
      (fun θ ↦ by
        have hmem := circleMap_mem_sphere cc hR_pos.le θ
        have hcc : cc = upperHalfPlaneCircleCenter (poissonContourR₀ hm c hc)
            (poissonContourC₀ hm c hc) := poissonContourCenter_def hm c hc
        have hR : R = upperHalfPlaneCircleRadius (poissonContourR₀ hm c hc)
            (poissonContourC₀ hm c hc) := poissonContourRadius_def hm c hc
        rw [hcc, hR] at hmem ⊢
        exact norm_le_of_mem_upperHalfPlaneSphere hc₀ hmem)
      (fun θ ↦ by
        have hmem := circleMap_mem_sphere cc hR_pos.le θ
        have hcc : cc = upperHalfPlaneCircleCenter (poissonContourR₀ hm c hc)
            (poissonContourC₀ hm c hc) := poissonContourCenter_def hm c hc
        have hR : R = upperHalfPlaneCircleRadius (poissonContourR₀ hm c hc)
            (poissonContourC₀ hm c hc) := poissonContourRadius_def hm c hc
        rw [hcc, hR] at hmem ⊢
        exact im_ge_of_mem_upperHalfPlaneClosedBall (Metric.sphere_subset_closedBall hmem))
      hB₁_pos hDρ_ge1 ha hb (hslice hμ₀) (fun v ↦ hWU_W _ (hslice hμ₀ v)) hρ_v₀
      (fun i hi θ hθ ↦ by
        have h1 : ‖iteratedFDeriv ℝ i g₁ ((v₀, μ₀), θ)‖ ≤ Mg₁ i := hMg₁ i ((v₀, μ₀), θ) ⟨hv₀H, hθ⟩
        have h2 : max (Mg₁ i) 0 ≤ ∑ r ∈ Finset.range (k + 1), max (Mg₁ r) 0 :=
          Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (by omega))
        exact h1.trans ((le_max_left _ _).trans (by dsimp only [B₁]; linarith)))
      (fun i hi ↦ by
        have h1 : ‖iteratedFDeriv ℝ i (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ freqScale p.1 p.2)
            (v₀, μ₀)‖ ≤ Mρ i := hMρ i (v₀, μ₀) hv₀H
        have h2 : max (Mρ i) 0 ≤ ∑ r ∈ Finset.range (k + 1), max (Mρ r) 0 :=
          Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (by omega))
        exact h1.trans ((le_max_left _ _).trans (by dsimp only [Dρ]; linarith)))
  have hab_eq : a + b = (t + s) * ρ₀ := by dsimp only [a, b]; ring
  have hts_pos : 0 < t + s := by linarith
  have hab_pos : 0 < a + b := by positivity
  have hts_abs : ρ₀ * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) ≤ F_exp / (t + s) := by
    have h1 := pow_mul_exp_neg_le_factorial_div hcmin hab_pos.le 1
    have h2 := pow_mul_exp_neg_le_factorial_div hcmin hab_pos.le (k + 1)
    rw [le_div_iff₀ hts_pos]
    calc ρ₀ * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)) * (t + s)
        = (a + b) ^ 1 * Real.exp (-cmin * (a + b)) +
            (a + b) ^ (k + 1) * Real.exp (-cmin * (a + b)) := by
          rw [pow_one, pow_succ', hab_eq]; ring
      _ ≤ F_exp := add_le_add h1 h2
  calc ‖iteratedFDeriv ℝ k (poissonTraceMultiplier hm c hc μ α j t s) ξ₀'‖
      ≤ ρ₀ * (ρ₀⁻¹ ^ k * (S_bin * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b)))) :=
        hL_bound.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hN_bound (by positivity)) hρ₀.le)
    _ = S_bin * (ρ₀ * (1 + (a + b) ^ k) * Real.exp (-cmin * (a + b))) / ρ₀ ^ k := by
        rw [inv_pow]; ring
    _ ≤ S_bin * (F_exp / (t + s)) / ρ₀ ^ k := by gcongr
    _ = (S_bin * F_exp / (t + s)) / ρ₀ ^ k := by ring

/-- For every `μ > 0`, `t > 0`, `s > 0`, the Poisson trace multiplier has temperate growth on
`ℝ^d`. -/
theorem hasTemperateGrowth_poissonTraceMultiplier {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {α : MultiIndex (d + 1)} (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m)
    {μ t s : ℝ} (hμ : 0 < μ) (ht : 0 < t) (hs : 0 < s) :
    Function.HasTemperateGrowth (poissonTraceMultiplier hm c hc μ α j t s) := by
  refine ⟨contDiff_poissonTraceMultiplier hm hc hα j hμ, fun k ↦ ?_⟩
  obtain ⟨C, hC, hk⟩ := exists_norm_iteratedFDeriv_poissonTraceMultiplier_le_freqScale hm hc hα j k
  refine ⟨0, (C / (t + s)) / μ ^ k, fun ξ' ↦ ?_⟩
  simp only [pow_zero, mul_one]
  exact (hk hμ ht hs ξ').trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hμ k)
    (pow_le_pow_left₀ hμ.le (le_freqScale_of_nonneg ξ' hμ.le) k))

/-- Uniform `C / (t + s)` Mihlin multiplier estimate for `poissonTraceMultiplier`: for every order
`K : ℕ`, there exists `C : ℝ≥0` (independent of `μ, t, s > 0`) such that
`‖D^k M_{μ,α,j,t,s}(ξ')‖ ≤ (C / (t + s)) / ‖ξ'‖^k` for all `k ≤ K` and `ξ' ≠ 0`. -/
theorem exists_mihlin_bound_poissonTraceMultiplier {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (K : ℕ) {α : MultiIndex (d + 1)} (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m) :
    ∃ C : ℝ≥0, ∀ {μ t s : ℝ}, 0 < μ → 0 < t → 0 < s → ∀ k ≤ K,
      ∀ ξ' : EuclideanSpace ℝ (Fin d), ξ' ≠ 0 →
        ‖iteratedFDeriv ℝ k (poissonTraceMultiplier hm c hc μ α j t s) ξ'‖ ≤
          ((C : ℝ) / (t + s)) / ‖ξ'‖ ^ k := by
  choose Ck hCk_pos hCk using
    fun k ↦ exists_norm_iteratedFDeriv_poissonTraceMultiplier_le_freqScale hm hc hα j k
  let C_real : ℝ := ∑ k ∈ Finset.range (K + 1), Ck k
  have hC_nn : 0 ≤ C_real := Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le
  refine ⟨⟨C_real, hC_nn⟩, fun {μ t s} hμ ht hs k hk ξ' hξ' ↦ ?_⟩
  have hnorm_pos : 0 < ‖ξ'‖ := norm_pos_iff.2 hξ'
  have hle_C : Ck k ≤ C_real :=
    Finset.single_le_sum (fun r _ ↦ (hCk_pos r).le) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have h1 := hCk k hμ ht hs ξ'
  have h2 : (Ck k / (t + s)) / (freqScale ξ' μ) ^ k ≤ (C_real / (t + s)) / ‖ξ'‖ ^ k := by
    have hts : 0 < t + s := by linarith
    exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hle_C hts.le)
      (pow_pos hnorm_pos k) (pow_le_pow_left₀ hnorm_pos.le (norm_le_freqScale ξ' μ) k)
  exact h1.trans h2

end PoissonTraceMultiplier

end HigherOrderElliptic

end
