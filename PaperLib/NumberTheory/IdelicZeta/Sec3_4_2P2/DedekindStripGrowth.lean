module

public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import TauCeti.Analysis.Complex.VerticalStrip.Growth
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Pole-Cleared Dedekind Zeta Function, Residues, and Vertical-Strip Growth

This module develops the entire pole-cleared Dedekind zeta function `dedekindZetaCleared K`, exact
simple-pole residue formulas for the completed and uncompleted Dedekind zeta functions, vertical
strip exponential and Gamma-quotient bounds from Stirling's formula, and unconditional uniform
polynomial growth (`TauCeti.HasVerticalStripGrowth`) on vertical strips for every number field `K`.

## Main declarations

* `NumberField.IdelicZeta.dedekindZetaCleared`, `NumberField.IdelicZeta.dedekindZetaCleared_def`:
  the entire pole-cleared Dedekind zeta function
  $|d_K|^{-s/2} \Gamma_\mathbb{R}(s)^{-r_1} \Gamma_\mathbb{C}(s)^{-r_2} \cdot 2\xi_K(s)$.
* `NumberField.IdelicZeta.differentiable_dedekindZetaCleared`,
  `NumberField.IdelicZeta.dedekindZetaCleared_eq_mul_dedekindZetaCont`,
  `NumberField.IdelicZeta.dedekindZetaCleared_one`: entireness, factorization
  $s(s - 1)\zeta_K^{\mathrm{cont}}(s)$ off $\{0, 1\}$, and special value at $s = 1$.
* `NumberField.IdelicZeta.residue_completedDedekindZeta_one`,
  `NumberField.IdelicZeta.residue_completedDedekindZeta_zero`,
  `NumberField.IdelicZeta.residue_dedekindZetaCont_one`,
  `NumberField.IdelicZeta.residue_dedekindZetaC_one`: exact simple-pole residues of $\Lambda_K$,
  $\zeta_K^{\mathrm{cont}}$, and $\zeta_K^{\mathrm{C}}$.
* `NumberField.IdelicZeta.dedekindZetaC_eq_dedekindZetaCont_of_im_ne_zero`: agreement of
  `TauCeti.LFunctions.dedekindZetaC K` with `NumberField.Hecke.dedekindZetaCont K` everywhere off
  the real axis.
* `NumberField.IdelicZeta.exists_norm_inv_Gamma_le_exp_strip`,
  `NumberField.IdelicZeta.exists_norm_Gamma_div_Gamma_le_poly`,
  `NumberField.IdelicZeta.exists_norm_Gamma_half_div_Gamma_half_le_poly`: vertical-strip bounds
  for $\Gamma(s)^{-1}$, $\Gamma(1 - s)/\Gamma(s)$, and $\Gamma((1 - s)/2)/\Gamma(s/2)$.
* `NumberField.IdelicZeta.exists_norm_dedekindXi_le_strip`,
  `NumberField.IdelicZeta.hasVerticalStripGrowth_completedDedekindZeta`,
  `NumberField.IdelicZeta.hasVerticalStripGrowth_dedekindZetaCleared`,
  `NumberField.IdelicZeta.hasVerticalStripGrowth_dedekindZetaCont`,
  `NumberField.IdelicZeta.hasVerticalStripGrowth_dedekindZetaC`: uniform vertical-strip bounds and
  Phragmén–Lindelöf polynomial growth on vertical strips.
* `NumberField.IdelicZeta.dedekindZetaCleared_rat_one`,
  `NumberField.IdelicZeta.dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one`,
  `NumberField.IdelicZeta.hasVerticalStripGrowth_riemannZeta_via_dedekind`: specialization to
  $K = \mathbb{Q}$ recovering the value $1$ at $s = 1$ and vertical-strip growth of `riemannZeta`.

## Source correspondence

* Unconditional vertical-strip growth and residue infrastructure for Dedekind zeta functions
  (Hecke–Tate functional equation and Phragmén–Lindelöf convexity on vertical strips).
-/

public section

noncomputable section

open Complex Filter NumberField NumberField.Hecke NumberField.InfinitePlace Set TauCeti
  TauCeti.LFunctions
open scoped NumberField Real Topology

namespace NumberField.IdelicZeta

/-! ### Part 1: Entire Pole-Cleared Dedekind Zeta Function and Residues -/

/-- The **entire pole-cleared Dedekind zeta function** of a number field `K`, equal to
`s * (s - 1) * dedekindZetaCont K s` away from `s = 0, 1` and taking the value
`NumberField.dedekindZeta_residue K` at `s = 1`. -/
def dedekindZetaCleared (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
    (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
    (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
    (2 * NumberField.dedekindXi K s)

/-- Definitional expansion of `dedekindZetaCleared K s`. -/
theorem dedekindZetaCleared_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    dedekindZetaCleared K s =
      (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
        (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
        (2 * NumberField.dedekindXi K s) := by
  rfl

private lemma inv_Gammaℝ_eq (s : ℂ) :
    (Complex.Gammaℝ s)⁻¹ = (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := by
  rw [Complex.Gammaℝ_def, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg]

private lemma inv_Gammaℂ_eq (s : ℂ) :
    (Complex.Gammaℂ s)⁻¹ = (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ s * (Complex.Gamma s)⁻¹ := by
  rw [Complex.Gammaℂ_def, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg]

private lemma differentiable_inv_Gammaℝ : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfun : (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) =
      fun s ↦ (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := funext inv_Gammaℝ_eq
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ (s / 2)) :=
    fun s ↦ (differentiableAt_id.div_const 2).const_cpow (Or.inl hpi)
  rw [hfun]
  exact h1.mul (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2))

private lemma differentiable_inv_Gammaℂ : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfun : (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) =
      fun s ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ s * (Complex.Gamma s)⁻¹ := funext inv_Gammaℂ_eq
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ s) :=
    fun s ↦ (differentiableAt_id.const_cpow (Or.inl h2pi)).const_mul (2 : ℂ)⁻¹
  rw [hfun]
  exact h1.mul Complex.differentiable_one_div_Gamma

/-- The pole-cleared Dedekind zeta function `dedekindZetaCleared K` is entire. -/
@[fun_prop]
theorem differentiable_dedekindZetaCleared (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (dedekindZetaCleared K) := by
  have hD0 : (((NumberField.discr K).natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))).ne'
  have hD : Differentiable ℂ (fun s : ℂ ↦ (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)) :=
    fun s ↦ (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hD0)
  have hfun : dedekindZetaCleared K = fun s ↦
      (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
        (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
        (2 * NumberField.dedekindXi K s) := funext (dedekindZetaCleared_def K)
  rw [hfun]
  exact ((hD.mul (differentiable_inv_Gammaℝ.pow _)).mul
    (differentiable_inv_Gammaℂ.pow _)).mul
      ((NumberField.differentiable_dedekindXi (K := K)).const_mul 2)

/-- Away from `s = 0` and `s = 1`,
`dedekindZetaCleared K s = s * (s - 1) * dedekindZetaCont K s`. -/
theorem dedekindZetaCleared_eq_mul_dedekindZetaCont (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dedekindZetaCleared K s = s * (s - 1) * NumberField.Hecke.dedekindZetaCont K s := by
  rw [dedekindZetaCleared_def, NumberField.Hecke.dedekindZetaCont_def,
    NumberField.dedekindXi_eq_mul_completedDedekindZeta hs0 hs1]
  ring

/-- Special value at `s = 1`: `dedekindZetaCleared K 1 = NumberField.dedekindZeta_residue K`. -/
@[simp]
theorem dedekindZetaCleared_one (K : Type*) [Field K] [NumberField K] :
    dedekindZetaCleared K 1 = (NumberField.dedekindZeta_residue K : ℂ) := by
  rw [← NumberField.Hecke.dedekindZetaMulSubOne_one (K := K), dedekindZetaCleared_def,
    NumberField.Hecke.dedekindZetaMulSubOne_def, NumberField.dedekindXi_one]
  simp

/-- Simple-pole residue of `completedDedekindZeta K` at `s = 1`. -/
theorem residue_completedDedekindZeta_one (K : Type*) [Field K] [NumberField K] :
    TauCeti.Contour.residue (NumberField.Hecke.completedDedekindZeta K) 1 =
      (2 * NumberField.Hecke.zetaKernelConst K : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ 2 * NumberField.dedekindXi K z / z
  have hg : AnalyticAt ℂ g 1 :=
    (analyticAt_const.mul (NumberField.analyticOnNhd_dedekindXi (K := K) 1 (mem_univ 1))).div
      analyticAt_id one_ne_zero
  have hfg : NumberField.Hecke.completedDedekindZeta K =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z ↦ g z / (z - 1) ^ (0 + 1) := by
    have h0 : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with z hz0 hz1
    have hxi := NumberField.dedekindXi_eq_mul_completedDedekindZeta (K := K) hz0 hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    dsimp only [g]
    rw [zero_add, pow_one, hxi]
    field_simp [hz0, hz1']
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg 0]
  simp [g]

/-- Simple-pole residue of `completedDedekindZeta K` at `s = 0`. -/
theorem residue_completedDedekindZeta_zero (K : Type*) [Field K] [NumberField K] :
    TauCeti.Contour.residue (NumberField.Hecke.completedDedekindZeta K) 0 =
      -(2 * NumberField.Hecke.zetaKernelConst K : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ 2 * NumberField.dedekindXi K z / (z - 1)
  have hg : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul (NumberField.analyticOnNhd_dedekindXi (K := K) 0 (mem_univ 0))).div
      (analyticAt_id.sub analyticAt_const) (by norm_num)
  have hfg : NumberField.Hecke.completedDedekindZeta K =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z ↦ g z / (z - 0) ^ (0 + 1) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 1 := isOpen_ne.mem_nhds zero_ne_one
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz1 hz0
    have hz0' : z ≠ 0 := hz0
    have hxi := NumberField.dedekindXi_eq_mul_completedDedekindZeta (K := K) hz0' hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    dsimp only [g]
    rw [zero_add, pow_one, sub_zero, hxi]
    field_simp [hz0', hz1']
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg 0]
  simp [g]
  ring

/-- Simple-pole residue of `dedekindZetaCont K` at `s = 1`. -/
theorem residue_dedekindZetaCont_one (K : Type*) [Field K] [NumberField K] :
    TauCeti.Contour.residue (NumberField.Hecke.dedekindZetaCont K) 1 =
      (NumberField.dedekindZeta_residue K : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ dedekindZetaCleared K z / z
  have hg : AnalyticAt ℂ g 1 :=
    (((differentiable_dedekindZetaCleared K).differentiableOn.analyticOnNhd isOpen_univ) 1
      (mem_univ 1)).div analyticAt_id one_ne_zero
  have hfg : NumberField.Hecke.dedekindZetaCont K =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z ↦ g z / (z - 1) ^ (0 + 1) := by
    have h0 : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with z hz0 hz1
    have hcl := dedekindZetaCleared_eq_mul_dedekindZetaCont K hz0 hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    dsimp only [g]
    rw [zero_add, pow_one, hcl]
    field_simp [hz0, hz1']
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg 0]
  simp [g]

/-- Away from the real axis (`s.im ≠ 0`), `TauCeti.LFunctions.dedekindZetaC K` agrees with Hecke's
meromorphic continuation `NumberField.Hecke.dedekindZetaCont K`. -/
theorem dedekindZetaC_eq_dedekindZetaCont_of_im_ne_zero (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : s.im ≠ 0) :
    TauCeti.LFunctions.dedekindZetaC K s = NumberField.Hecke.dedekindZetaCont K s := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hdiff : DifferentiableOn ℂ (NumberField.Hecke.dedekindZetaCont K) {z : ℂ | z.im ≠ 0} := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
    have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
    have hrat : DifferentiableAt ℂ (fun w ↦ dedekindZetaCleared K w / (w * (w - 1))) z :=
      (differentiable_dedekindZetaCleared K z).div
        (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1)))
        (mul_ne_zero hz0 (sub_ne_zero.mpr hz1))
    refine (hrat.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
    have hw1 : w ≠ 1 := fun h ↦ hw (by simp [h])
    rw [dedekindZetaCleared_eq_mul_dedekindZetaCont K hw0 hw1,
      mul_div_cancel_left₀ _ (mul_ne_zero hw0 (sub_ne_zero.mpr hw1))]
  have han_s : AnalyticAt ℂ (NumberField.Hecke.dedekindZetaCont K) s :=
    hdiff.analyticOnNhd hopen s hs
  rw [TauCeti.LFunctions.dedekindZetaC_def]
  exact TauCeti.meromorphicContinuation_apply NumberField.Hecke.meromorphic_dedekindZetaCont
    (NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one.mono fun z hz ↦
      ⟨zero_lt_one.trans hz, fun h ↦ by simp [h] at hz⟩)
    (fun z hz ↦ NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz) han_s

/-- Simple-pole residue of `TauCeti.LFunctions.dedekindZetaC K` at `s = 1`. -/
theorem residue_dedekindZetaC_one (K : Type*) [Field K] [NumberField K] :
    TauCeti.Contour.residue (TauCeti.LFunctions.dedekindZetaC K) 1 =
      (NumberField.dedekindZeta_residue K : ℂ) := by
  have heq : TauCeti.LFunctions.dedekindZetaC K =ᶠ[𝓝[≠] (1 : ℂ)]
      NumberField.Hecke.dedekindZetaCont K := by
    have hpos : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with z hz0 hz1
    exact NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hz0 hz1
  rw [TauCeti.Contour.residue_congr_nhdsNE heq, residue_dedekindZetaCont_one]

/-! ### Part 2: Stirling Vertical-Strip Bounds and Gamma Reflection Ratios -/

private lemma rpow_le_const_mul_exp_half_pi {A t : ℝ} (ht : 1 ≤ t) :
    t ^ A ≤ ((⌈A⌉₊.factorial : ℝ) / (Real.pi / 2) ^ ⌈A⌉₊) * Real.exp (Real.pi * t / 2) := by
  set n : ℕ := ⌈A⌉₊
  have hn : A ≤ (n : ℝ) := Nat.le_ceil A
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hpow : t ^ A ≤ t ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht hn
  have hser := Real.pow_div_factorial_le_exp (Real.pi * t / 2) (by positivity) n
  have hmul : (Real.pi * t / 2) ^ n = (Real.pi / 2) ^ n * t ^ n := by
    rw [show Real.pi * t / 2 = (Real.pi / 2) * t by ring, mul_pow]
  rw [hmul] at hser
  have htn : t ^ n ≤ ((n.factorial : ℝ) / (Real.pi / 2) ^ n) * Real.exp (Real.pi * t / 2) := by
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 := (div_le_iff₀ hfac).mp hser
    have h2 : (Real.pi / 2) ^ n * t ^ n ≤
        (Real.pi / 2) ^ n * (((n.factorial : ℝ) / (Real.pi / 2) ^ n) *
          Real.exp (Real.pi * t / 2)) := by
      have hcancel : (Real.pi / 2) ^ n * ((n.factorial : ℝ) / (Real.pi / 2) ^ n) =
          (n.factorial : ℝ) := mul_div_cancel₀ _ (pow_pos hpi2 n).ne'
      calc (Real.pi / 2) ^ n * t ^ n
          ≤ Real.exp (Real.pi * t / 2) * (n.factorial : ℝ) := h1
        _ = (n.factorial : ℝ) * Real.exp (Real.pi * t / 2) := mul_comm _ _
        _ = (Real.pi / 2) ^ n * (((n.factorial : ℝ) / (Real.pi / 2) ^ n) *
              Real.exp (Real.pi * t / 2)) := by rw [← mul_assoc, hcancel]
    exact le_of_mul_le_mul_left h2 (pow_pos hpi2 n)
  exact hpow.trans htn

/-- **Vertical-strip exponential bound for `1 / Γ`**: on every closed vertical strip
`a ≤ Re s ≤ b`, `‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|)` for a strip constant
`C > 0`. -/
theorem exists_norm_inv_Gamma_le_exp_strip (a b : ℝ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  obtain ⟨c₁, _, hc₁, _, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds a b
  set A : ℝ := max (1 / 2 - a) 0
  set C_tail : ℝ := c₁⁻¹ * ((⌈A⌉₊.factorial : ℝ) / (Real.pi / 2) ^ ⌈A⌉₊)
  have hC_tail : 0 < C_tail := by
    have hfac : (0 : ℝ) < ⌈A⌉₊.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
    dsimp [C_tail]; positivity
  let rect : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (-1) 1
  have hcont : Continuous fun p : ℝ × ℝ ↦ ‖(Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I))⁻¹‖ :=
    (Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcont.continuousOn
  refine ⟨max M 0 + C_tail, by linarith [le_max_right M 0], fun s hs ↦ ?_⟩
  have hseq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
  by_cases him : 1 ≤ |s.im|
  · have hlo := (hG s.re hs s.im him).1
    rw [← hseq] at hlo
    have hlhs_pos : 0 < c₁ * |s.im| ^ (s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2) :=
      mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
    have hinv : ‖(Complex.Gamma s)⁻¹‖ ≤
        c₁⁻¹ * |s.im| ^ (1 / 2 - s.re) * Real.exp (Real.pi * |s.im| / 2) := by
      rw [norm_inv]
      refine (inv_anti₀ hlhs_pos hlo).trans_eq ?_
      rw [mul_inv, mul_inv, ← Real.rpow_neg (abs_nonneg _), ← Real.exp_neg]
      congr 1
      · congr 1; congr 1; ring
      · congr 1; ring
    have hrpow_le : |s.im| ^ (1 / 2 - s.re) ≤ |s.im| ^ A :=
      Real.rpow_le_rpow_of_exponent_le him ((by linarith [hs.1] : 1 / 2 - s.re ≤ 1 / 2 - a).trans
        (le_max_left _ _))
    have hexp_le := rpow_le_const_mul_exp_half_pi (A := A) him
    have hbound : ‖(Complex.Gamma s)⁻¹‖ ≤ C_tail * Real.exp (Real.pi * |s.im|) := by
      calc ‖(Complex.Gamma s)⁻¹‖
          ≤ c₁⁻¹ * |s.im| ^ (1 / 2 - s.re) * Real.exp (Real.pi * |s.im| / 2) := hinv
        _ ≤ c₁⁻¹ * |s.im| ^ A * Real.exp (Real.pi * |s.im| / 2) := by gcongr
        _ ≤ c₁⁻¹ * (((⌈A⌉₊.factorial : ℝ) / (Real.pi / 2) ^ ⌈A⌉₊) *
              Real.exp (Real.pi * |s.im| / 2)) * Real.exp (Real.pi * |s.im| / 2) := by gcongr
        _ = C_tail * (Real.exp (Real.pi * |s.im| / 2) * Real.exp (Real.pi * |s.im| / 2)) := by
            dsimp [C_tail]; ring
        _ = C_tail * Real.exp (Real.pi * |s.im|) := by
            rw [← Real.exp_add]; congr 2; ring
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right M 0])
      (Real.exp_pos _).le)
  · push Not at him
    have hmem : (s.re, s.im) ∈ rect := ⟨hs, abs_le.mp him.le⟩
    have hleM : ‖(Complex.Gamma s)⁻¹‖ ≤ M := by
      rw [hseq]
      exact hM ⟨(s.re, s.im), hmem, rfl⟩
    have hexp1 : 1 ≤ Real.exp (Real.pi * |s.im|) := Real.one_le_exp (by positivity)
    calc ‖(Complex.Gamma s)⁻¹‖ ≤ max M 0 := hleM.trans (le_max_left _ _)
      _ ≤ (max M 0 + C_tail) * 1 := by linarith
      _ ≤ (max M 0 + C_tail) * Real.exp (Real.pi * |s.im|) := by gcongr

/-- **Polynomial growth of `Γ(1 - s) / Γ(s)` on vertical strips**: for any `a, b : ℝ`, there exist
`C > 0` and `A ≥ 0` such that `‖Γ(1 - s) / Γ(s)‖ ≤ C * (1 + |s.im|) ^ A` whenever
`s.re ∈ [a, b]` and `1 ≤ |s.im|`. -/
theorem exists_norm_Gamma_div_Gamma_le_poly (a b : ℝ) :
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → 1 ≤ |s.im| →
      ‖Complex.Gamma (1 - s) / Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ A := by
  set a₀ : ℝ := min a (1 - b)
  set a₁ : ℝ := max b (1 - a)
  obtain ⟨c₁, c₂, hc₁, hc₂, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  set A : ℝ := max (1 - 2 * a) 0
  refine ⟨c₂ / c₁, div_pos hc₂ hc₁, A, le_max_right _ _, fun s hs him ↦ ?_⟩
  have hseq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
  have h1seq : 1 - s = ((1 - s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hs_mem : s.re ∈ Set.Icc a₀ a₁ :=
    ⟨(min_le_left _ _).trans hs.1, hs.2.trans (le_max_left _ _)⟩
  have h1s_mem : 1 - s.re ∈ Set.Icc a₀ a₁ :=
    ⟨(min_le_right _ _).trans (by linarith [hs.2] : 1 - b ≤ 1 - s.re),
     (by linarith [hs.1] : 1 - s.re ≤ 1 - a).trans (le_max_right _ _)⟩
  have hlo := (hG s.re hs_mem s.im him).1
  rw [← hseq] at hlo
  have hhi := (hG (1 - s.re) h1s_mem (-s.im) (by rwa [abs_neg])).2
  rw [← h1seq, abs_neg] at hhi
  have ht_pos : 0 < |s.im| := by linarith
  have hden_pos : 0 < c₁ * |s.im| ^ (s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2) :=
    mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos ht_pos _)) (Real.exp_pos _)
  have hquot : ‖Complex.Gamma (1 - s) / Complex.Gamma s‖ ≤ (c₂ / c₁) * |s.im| ^ (1 - 2 * s.re) := by
    rw [norm_div]
    refine (div_le_div₀ (by positivity) hhi hden_pos hlo).trans_eq ?_
    have hexp : Real.exp (-Real.pi * |s.im| / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hrpow : |s.im| ^ (1 - s.re - 1 / 2) / |s.im| ^ (s.re - 1 / 2) =
        |s.im| ^ (1 - 2 * s.re) := by
      rw [← Real.rpow_sub ht_pos]; congr 1; ring
    calc (c₂ * |s.im| ^ (1 - s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2)) /
            (c₁ * |s.im| ^ (s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2))
        = (c₂ / c₁) * (|s.im| ^ (1 - s.re - 1 / 2) / |s.im| ^ (s.re - 1 / 2)) := by
          field_simp [hc₁.ne', hexp]
      _ = (c₂ / c₁) * |s.im| ^ (1 - 2 * s.re) := by rw [hrpow]
  have hpow_le : |s.im| ^ (1 - 2 * s.re) ≤ (1 + |s.im|) ^ A := by
    have h1 : |s.im| ^ (1 - 2 * s.re) ≤ |s.im| ^ A :=
      Real.rpow_le_rpow_of_exponent_le him
        ((by linarith [hs.1] : 1 - 2 * s.re ≤ 1 - 2 * a).trans (le_max_left _ _))
    exact h1.trans (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (le_max_right _ _))
  exact hquot.trans (mul_le_mul_of_nonneg_left hpow_le (div_pos hc₂ hc₁).le)

/-- **Polynomial growth of `Γ((1 - s) / 2) / Γ(s / 2)` on vertical strips**: for any `a, b : ℝ`,
there exist `C > 0` and `A ≥ 0` such that `‖Γ((1 - s) / 2) / Γ(s / 2)‖ ≤ C * (1 + |s.im|) ^ A`
whenever `s.re ∈ [a, b]` and `1 ≤ |s.im|`. -/
theorem exists_norm_Gamma_half_div_Gamma_half_le_poly (a b : ℝ) :
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → 1 ≤ |s.im| →
      ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ ≤ C * (1 + |s.im|) ^ A := by
  set a₀ : ℝ := min (a / 2) ((1 - b) / 2)
  set a₁ : ℝ := max (b / 2) ((1 - a) / 2)
  obtain ⟨c₁, c₂, hc₁, hc₂, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  set A : ℝ := max (1 / 2 - a) 0
  have hA : 0 ≤ A := le_max_right _ _
  -- Compact box `Icc a b ×ˢ Icc 1 2` handles `1 ≤ |s.im| ≤ 2` via conjugation symmetry.
  let box : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 1 2
  let q : ℝ × ℝ → ℝ := fun p ↦
    ‖Complex.Gamma (((1 - p.1) / 2 : ℝ) + ((-p.2 / 2 : ℝ) : ℂ) * I) /
      Complex.Gamma ((p.1 / 2 : ℝ) + ((p.2 / 2 : ℝ) : ℂ) * I)‖
  have hq_cont : ContinuousOn q box := by
    refine ContinuousOn.norm (ContinuousOn.div ?_ ?_ fun p hp ↦ ?_)
    · intro p hp
      have hp2 : -p.2 / 2 ≠ 0 := by linarith [hp.2.1]
      have hd : DifferentiableAt ℂ Complex.Gamma
          (((1 - p.1) / 2 : ℝ) + ((-p.2 / 2 : ℝ) : ℂ) * I) :=
        Complex.differentiableAt_Gamma _ fun _ hm ↦ hp2 (by simpa using congrArg Complex.im hm)
      have hc : Continuous fun r : ℝ × ℝ ↦
          (((1 - r.1) / 2 : ℝ) : ℂ) + ((-r.2 / 2 : ℝ) : ℂ) * I := by fun_prop
      exact (hd.continuousAt.comp (f := fun r : ℝ × ℝ ↦
        (((1 - r.1) / 2 : ℝ) : ℂ) + ((-r.2 / 2 : ℝ) : ℂ) * I) hc.continuousAt).continuousWithinAt
    · intro p hp
      have hp2 : p.2 / 2 ≠ 0 := by linarith [hp.2.1]
      have hd : DifferentiableAt ℂ Complex.Gamma ((p.1 / 2 : ℝ) + ((p.2 / 2 : ℝ) : ℂ) * I) :=
        Complex.differentiableAt_Gamma _ fun _ hm ↦ hp2 (by simpa using congrArg Complex.im hm)
      have hc : Continuous fun r : ℝ × ℝ ↦
          ((r.1 / 2 : ℝ) : ℂ) + ((r.2 / 2 : ℝ) : ℂ) * I := by fun_prop
      exact (hd.continuousAt.comp (f := fun r : ℝ × ℝ ↦
        ((r.1 / 2 : ℝ) : ℂ) + ((r.2 / 2 : ℝ) : ℂ) * I) hc.continuousAt).continuousWithinAt
    · exact Complex.Gamma_add_mul_I_ne_zero (by linarith [hp.2.1])
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hq_cont
  refine ⟨max M 0 + c₂ / c₁, add_pos_of_nonneg_of_pos (le_max_right _ _) (div_pos hc₂ hc₁),
    A, hA, fun s hs him ↦ ?_⟩
  have hs2_eq : s / 2 = ((s.re / 2 : ℝ) : ℂ) + ((s.im / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
  have h1s2_eq : (1 - s) / 2 = (((1 - s.re) / 2 : ℝ) : ℂ) + ((-s.im / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
  by_cases him2 : 2 ≤ |s.im|
  · have hhalf_ge : 1 ≤ |s.im / 2| := by
      rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; linarith
    have hs_mem : s.re / 2 ∈ Set.Icc a₀ a₁ :=
      ⟨(min_le_left _ _).trans (by linarith [hs.1] : a / 2 ≤ s.re / 2),
       (by linarith [hs.2] : s.re / 2 ≤ b / 2).trans (le_max_left _ _)⟩
    have h1s_mem : (1 - s.re) / 2 ∈ Set.Icc a₀ a₁ :=
      ⟨(min_le_right _ _).trans (by linarith [hs.2] : (1 - b) / 2 ≤ (1 - s.re) / 2),
       (by linarith [hs.1] : (1 - s.re) / 2 ≤ (1 - a) / 2).trans (le_max_right _ _)⟩
    have hlo := (hG (s.re / 2) hs_mem (s.im / 2) hhalf_ge).1
    rw [← hs2_eq] at hlo
    have hhi := (hG ((1 - s.re) / 2) h1s_mem (-s.im / 2)
      (by rwa [neg_div, abs_neg])).2
    rw [← h1s2_eq, neg_div, abs_neg] at hhi
    have ht_pos : 0 < |s.im / 2| := by linarith
    have hden_pos : 0 < c₁ * |s.im / 2| ^ (s.re / 2 - 1 / 2) *
        Real.exp (-Real.pi * |s.im / 2| / 2) :=
      mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos ht_pos _)) (Real.exp_pos _)
    have hquot : ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ ≤
        (c₂ / c₁) * |s.im / 2| ^ (1 / 2 - s.re) := by
      rw [norm_div]
      refine (div_le_div₀ (by positivity) hhi hden_pos hlo).trans_eq ?_
      have hexp : Real.exp (-Real.pi * |s.im / 2| / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hrpow : |s.im / 2| ^ ((1 - s.re) / 2 - 1 / 2) / |s.im / 2| ^ (s.re / 2 - 1 / 2) =
          |s.im / 2| ^ (1 / 2 - s.re) := by
        rw [← Real.rpow_sub ht_pos]; congr 1; ring
      calc (c₂ * |s.im / 2| ^ ((1 - s.re) / 2 - 1 / 2) * Real.exp (-Real.pi * |s.im / 2| / 2)) /
              (c₁ * |s.im / 2| ^ (s.re / 2 - 1 / 2) * Real.exp (-Real.pi * |s.im / 2| / 2))
          = (c₂ / c₁) *
              (|s.im / 2| ^ ((1 - s.re) / 2 - 1 / 2) / |s.im / 2| ^ (s.re / 2 - 1 / 2)) := by
            field_simp [hc₁.ne', hexp]
        _ = (c₂ / c₁) * |s.im / 2| ^ (1 / 2 - s.re) := by rw [hrpow]
    have hpow_le : |s.im / 2| ^ (1 / 2 - s.re) ≤ (1 + |s.im|) ^ A := by
      have h1 : |s.im / 2| ^ (1 / 2 - s.re) ≤ |s.im / 2| ^ A :=
        Real.rpow_le_rpow_of_exponent_le hhalf_ge
          ((by linarith [hs.1] : 1 / 2 - s.re ≤ 1 / 2 - a).trans (le_max_left _ _))
      have h2 : |s.im / 2| ≤ 1 + |s.im| := by
        rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; linarith [abs_nonneg s.im]
      exact h1.trans (Real.rpow_le_rpow (abs_nonneg _) h2 hA)
    calc ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖
        ≤ (c₂ / c₁) * (1 + |s.im|) ^ A :=
          hquot.trans (mul_le_mul_of_nonneg_left hpow_le (div_pos hc₂ hc₁).le)
      _ ≤ (max M 0 + c₂ / c₁) * (1 + |s.im|) ^ A := by
          gcongr; linarith [le_max_right M 0]
  · push Not at him2
    have hmem : (s.re, |s.im|) ∈ box := ⟨hs, him, him2.le⟩
    have hsym : ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ = q (s.re, |s.im|) := by
      dsimp only [q]
      rw [hs2_eq, h1s2_eq, norm_div, norm_div]
      have hnum : ‖Complex.Gamma (((1 - s.re) / 2 : ℝ) + ((-s.im / 2 : ℝ) : ℂ) * I)‖ =
          ‖Complex.Gamma (((1 - s.re) / 2 : ℝ) + ((-|s.im| / 2 : ℝ) : ℂ) * I)‖ := by
        rw [← Complex.norm_Gamma_add_abs_mul_I ((1 - s.re) / 2) (-s.im / 2),
          ← Complex.norm_Gamma_add_abs_mul_I ((1 - s.re) / 2) (-|s.im| / 2)]
        congr 3; simp [abs_div]
      have hden : ‖Complex.Gamma ((s.re / 2 : ℝ) + ((s.im / 2 : ℝ) : ℂ) * I)‖ =
          ‖Complex.Gamma ((s.re / 2 : ℝ) + ((|s.im| / 2 : ℝ) : ℂ) * I)‖ := by
        rw [← Complex.norm_Gamma_add_abs_mul_I (s.re / 2) (s.im / 2),
          ← Complex.norm_Gamma_add_abs_mul_I (s.re / 2) (|s.im| / 2)]
        congr 3; simp [abs_div]
      rw [hnum, hden]
    have hleM : ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ ≤ M := by
      rw [hsym]; exact hM ⟨(s.re, |s.im|), hmem, rfl⟩
    have hpow1 : (1 : ℝ) ≤ (1 + |s.im|) ^ A :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) hA
    calc ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖
        ≤ max M 0 := hleM.trans (le_max_left _ _)
      _ ≤ (max M 0 + c₂ / c₁) * 1 := by linarith [div_pos hc₂ hc₁]
      _ ≤ (max M 0 + c₂ / c₁) * (1 + |s.im|) ^ A := by gcongr

/-! ### Part 3: Uniform Vertical-Strip Bounds and Polynomial Growth -/

private lemma norm_dedekindZeta_le_of_two_le_re (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖NumberField.dedekindZeta K s‖ ≤
      ∑' n, ‖LSeries.term (fun k ↦ (TauCeti.dedekindZetaCoeff K k : ℂ)) (2 : ℂ) n‖ := by
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
  have hs_sum : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by linarith)
  have hsum2 : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) (2 : ℂ) :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by norm_num)
  refine (norm_tsum_le_tsum_norm hs_sum.norm).trans
    (Summable.tsum_le_tsum (fun n ↦ ?_) hs_sum.norm hsum2.norm)
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos hn_pos, Complex.norm_natCast_cpow_of_pos hn_pos,
      Complex.re_ofNat]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn_pos) hs)

private lemma exists_norm_dedekindXi_le_line (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 2 ≤ σ) :
    ∃ M > 0, ∀ w : ℂ, w.re = σ → ‖NumberField.dedekindXi K w‖ ≤ M := by
  have hσ_pos : 0 < σ := by linarith
  have hσ2_pos : 0 < σ / 2 := by linarith
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hr_pos : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    have : Nonempty (InfinitePlace K) := inferInstance
    have hcard : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    classical
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at hcard
    omega
  obtain ⟨C_R, hCR⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
    (σ := σ / 2) (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) 1
  obtain ⟨C_C, hCC⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
    (σ := σ) (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) 1
  set B_R : ℝ := Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2)
  set B_C : ℝ := 2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ
  have hBR : 0 < B_R :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hσ2_pos)
  have hBC : 0 < B_C :=
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _))
      (Real.Gamma_pos_of_pos hσ_pos)
  set D_R : ℝ := 4 * Real.pi ^ (-σ / 2) * max C_R 0
  set D_C : ℝ := 2 * (2 * Real.pi) ^ (-σ) * max C_C 0
  have hDR : 0 ≤ D_R := by
    have := Real.rpow_pos_of_pos Real.pi_pos (-σ / 2)
    have := le_max_right C_R 0
    dsimp [D_R]; positivity
  have hDC : 0 ≤ D_C := by
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (-σ)
    have := le_max_right C_C 0
    dsimp [D_C]; positivity
  set B_G : ℝ :=
    B_R ^ (nrRealPlaces K - 1) * D_R * B_C ^ nrComplexPlaces K +
      B_R ^ nrRealPlaces K * (B_C ^ (nrComplexPlaces K - 1) * D_C)
  have hBG : 0 ≤ B_G := by dsimp [B_G]; positivity
  set M_ζ : ℝ := ∑' n, ‖LSeries.term (fun k ↦ (TauCeti.dedekindZetaCoeff K k : ℂ)) (2 : ℂ) n‖
  have hMζ : 0 ≤ M_ζ := tsum_nonneg fun _ ↦ norm_nonneg _
  set M : ℝ := (σ + 1) ^ 2 * ((NumberField.discr K).natAbs : ℝ) ^ (σ / 2) * B_G * M_ζ + 1
  refine ⟨M, by dsimp [M]; positivity, fun w hw ↦ ?_⟩
  rw [NumberField.dedekindXi_eq_mul_dedekindZeta (by linarith : 1 < w.re)]
  simp only [norm_mul, norm_pow]
  set t : ℝ := w.im
  have hweq : w = (σ : ℂ) + (t : ℂ) * I := by rw [← hw]; exact (Complex.re_add_im w).symm
  have hpoly : ‖(1 / 2 : ℂ)‖ * ‖w‖ * ‖w - 1‖ ≤ (σ + 1) ^ 2 * (1 + t ^ 2) := by
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hw_le : ‖w‖ ≤ σ + 1 + |t| := by
      have := Complex.norm_le_abs_re_add_abs_im w
      rw [hw, abs_of_pos hσ_pos] at this; linarith
    have hw1_le : ‖w - 1‖ ≤ σ + 1 + |t| := by
      have := Complex.norm_le_abs_re_add_abs_im (w - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, hw] at this
      have habs : |σ - 1| ≤ σ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hsq : (σ + 1 + |t|) ^ 2 ≤ 2 * (σ + 1) ^ 2 * (1 + t ^ 2) := by
      have h1 : (σ + 1 + |t|) ^ 2 ≤ 2 * ((σ + 1) ^ 2 + |t| ^ 2) := by
        nlinarith [sq_nonneg (σ + 1 - |t|)]
      rw [sq_abs] at h1
      have h2 : (1 : ℝ) ≤ (σ + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg t]
    rw [hhalf]
    have hmul : ‖w‖ * ‖w - 1‖ ≤ (σ + 1 + |t|) ^ 2 := by
      rw [sq]
      exact mul_le_mul hw_le hw1_le (norm_nonneg _) (by positivity)
    linarith
  have hD_eq : ‖(((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (w / 2)‖ =
      ((NumberField.discr K).natAbs : ℝ) ^ (σ / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos, Complex.div_ofNat_re, hw]
  have hGR_bd : ‖Complex.Gammaℝ w‖ ≤ B_R := by
    rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show (-w / 2).re = -σ / 2 by simp [hw]]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hw] using Complex.norm_Gamma_le_Gamma_re (s := w / 2) (by simp [hw]; linarith))
      (Real.rpow_pos_of_pos Real.pi_pos _).le
  have hGC_bd : ‖Complex.Gammaℂ w‖ ≤ B_C := by
    rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re, hw]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hw] using Complex.norm_Gamma_le_Gamma_re (s := w) (by linarith))
      (by positivity)
  have hGR_dec : ‖Complex.Gammaℝ w‖ ≤ D_R * (1 + t ^ 2)⁻¹ := by
    rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show (-w / 2).re = -σ / 2 by simp [hw]]
    have hw2 : w / 2 = ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hw, t, Complex.div_ofNat_re, Complex.div_ofNat_im]
    have hG2 := hCR (t / 2)
    rw [← hw2, pow_one] at hG2
    have hinv : (1 + (t / 2) ^ 2)⁻¹ ≤ 4 * (1 + t ^ 2)⁻¹ := by
      have h1 : 1 + t ^ 2 ≤ 4 * (1 + (t / 2) ^ 2) := by nlinarith
      have hp1 : 0 < 1 + (t / 2) ^ 2 := by positivity
      have hp2 : 0 < 1 + t ^ 2 := by positivity
      rw [show 4 * (1 + t ^ 2)⁻¹ = 4 / (1 + t ^ 2) by ring, inv_eq_one_div,
        div_le_div_iff₀ hp1 hp2]
      linarith
    calc Real.pi ^ (-σ / 2) * ‖Complex.Gamma (w / 2)‖
        ≤ Real.pi ^ (-σ / 2) * (max C_R 0 * (1 + (t / 2) ^ 2)⁻¹) := by
          gcongr
          exact hG2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ ≤ Real.pi ^ (-σ / 2) * (max C_R 0 * (4 * (1 + t ^ 2)⁻¹)) := by gcongr
      _ = D_R * (1 + t ^ 2)⁻¹ := by dsimp [D_R]; ring
  have hGC_dec : ‖Complex.Gammaℂ w‖ ≤ D_C * (1 + t ^ 2)⁻¹ := by
    rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re, hw]
    have hG1 := hCC t
    rw [← hweq, pow_one] at hG1
    calc 2 * (2 * Real.pi) ^ (-σ) * ‖Complex.Gamma w‖
        ≤ 2 * (2 * Real.pi) ^ (-σ) * (max C_C 0 * (1 + t ^ 2)⁻¹) := by
          gcongr
          exact hG1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ = D_C * (1 + t ^ 2)⁻¹ := by dsimp [D_C]; ring
  have hG_prod : ‖Complex.Gammaℝ w‖ ^ nrRealPlaces K * ‖Complex.Gammaℂ w‖ ^ nrComplexPlaces K ≤
      B_G * (1 + t ^ 2)⁻¹ := by
    by_cases hr1 : 1 ≤ nrRealPlaces K
    · have hpow : ‖Complex.Gammaℝ w‖ ^ nrRealPlaces K =
          ‖Complex.Gammaℝ w‖ ^ (nrRealPlaces K - 1) * ‖Complex.Gammaℝ w‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hr1]
      rw [hpow]
      calc ‖Complex.Gammaℝ w‖ ^ (nrRealPlaces K - 1) * ‖Complex.Gammaℝ w‖ *
              ‖Complex.Gammaℂ w‖ ^ nrComplexPlaces K
          ≤ B_R ^ (nrRealPlaces K - 1) * (D_R * (1 + t ^ 2)⁻¹) * B_C ^ nrComplexPlaces K := by
            gcongr
        _ = (B_R ^ (nrRealPlaces K - 1) * D_R * B_C ^ nrComplexPlaces K) * (1 + t ^ 2)⁻¹ := by
            ring
        _ ≤ B_G * (1 + t ^ 2)⁻¹ := by
            gcongr; dsimp [B_G]; linarith [show 0 ≤ B_R ^ nrRealPlaces K *
              (B_C ^ (nrComplexPlaces K - 1) * D_C) by positivity]
    · have hr2 : 1 ≤ nrComplexPlaces K := by omega
      have hpow : ‖Complex.Gammaℂ w‖ ^ nrComplexPlaces K =
          ‖Complex.Gammaℂ w‖ ^ (nrComplexPlaces K - 1) * ‖Complex.Gammaℂ w‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hr2]
      rw [hpow]
      calc ‖Complex.Gammaℝ w‖ ^ nrRealPlaces K *
              (‖Complex.Gammaℂ w‖ ^ (nrComplexPlaces K - 1) * ‖Complex.Gammaℂ w‖)
          ≤ B_R ^ nrRealPlaces K * (B_C ^ (nrComplexPlaces K - 1) * (D_C * (1 + t ^ 2)⁻¹)) := by
            gcongr
        _ = (B_R ^ nrRealPlaces K * (B_C ^ (nrComplexPlaces K - 1) * D_C)) * (1 + t ^ 2)⁻¹ := by
            ring
        _ ≤ B_G * (1 + t ^ 2)⁻¹ := by
            gcongr; dsimp [B_G]; linarith [show 0 ≤ B_R ^ (nrRealPlaces K - 1) * D_R *
              B_C ^ nrComplexPlaces K by positivity]
  have hζ : ‖NumberField.dedekindZeta K w‖ ≤ M_ζ :=
    norm_dedekindZeta_le_of_two_le_re K (by linarith)
  have ht1 : (1 + t ^ 2) * (1 + t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  calc ‖(1 / 2 : ℂ)‖ * ‖w‖ * ‖w - 1‖ * ‖(((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (w / 2)‖ *
          ‖Complex.Gammaℝ w‖ ^ nrRealPlaces K * ‖Complex.Gammaℂ w‖ ^ nrComplexPlaces K *
          ‖NumberField.dedekindZeta K w‖
      = (‖(1 / 2 : ℂ)‖ * ‖w‖ * ‖w - 1‖) * (((NumberField.discr K).natAbs : ℝ) ^ (σ / 2)) *
          (‖Complex.Gammaℝ w‖ ^ nrRealPlaces K * ‖Complex.Gammaℂ w‖ ^ nrComplexPlaces K) *
          ‖NumberField.dedekindZeta K w‖ := by rw [hD_eq]; ring
    _ ≤ ((σ + 1) ^ 2 * (1 + t ^ 2)) * (((NumberField.discr K).natAbs : ℝ) ^ (σ / 2)) *
          (B_G * (1 + t ^ 2)⁻¹) * M_ζ := by gcongr
    _ = (σ + 1) ^ 2 * ((NumberField.discr K).natAbs : ℝ) ^ (σ / 2) * B_G * M_ζ *
          ((1 + t ^ 2) * (1 + t ^ 2)⁻¹) := by ring
    _ = (σ + 1) ^ 2 * ((NumberField.discr K).natAbs : ℝ) ^ (σ / 2) * B_G * M_ζ := by
          rw [ht1, mul_one]
    _ ≤ M := by dsimp [M]; linarith

/-- **Uniform vertical-strip boundedness of `NumberField.dedekindXi K`**: on every closed vertical
strip `a ≤ Re s ≤ b`, `dedekindXi K` is uniformly bounded. -/
theorem exists_norm_dedekindXi_le_strip (K : Type*) [Field K] [NumberField K] (a b : ℝ) :
    ∃ M > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖NumberField.dedekindXi K s‖ ≤ M := by
  set σ₂ : ℝ := max (max b (1 - a)) 2 + 1
  have hσ₂ : 2 ≤ σ₂ := by dsimp [σ₂]; linarith [le_max_right (max b (1 - a)) 2]
  have h1σ₂ : 1 - σ₂ < σ₂ := by linarith
  obtain ⟨M, hM, hline⟩ := exists_norm_dedekindXi_le_line K hσ₂
  refine ⟨M, hM, fun s hs ↦ ?_⟩
  have hmem : s.re ∈ Set.Icc (1 - σ₂) σ₂ :=
    ⟨by dsimp [σ₂]; linarith [le_max_left (max b (1 - a)) 2, le_max_right b (1 - a), hs.1],
     by dsimp [σ₂]; linarith [le_max_left (max b (1 - a)) 2, le_max_left b (1 - a), hs.2]⟩
  exact TauCeti.PhragmenLindelof.vertical_strip_of_isFiniteOrder h1σ₂
    (NumberField.differentiable_dedekindXi (K := K)).differentiableOn.diffContOnCl
    (NumberField.orderLE_dedekindXi_one K).isFiniteOrder
    (fun w hw ↦ by
      rw [← NumberField.dedekindXi_one_sub]
      exact hline (1 - w) (by simp [hw]))
    hline hmem

/-- **Uniform vertical-strip growth of `completedDedekindZeta K`**: for every number field `K`,
`NumberField.Hecke.completedDedekindZeta K` satisfies `TauCeti.HasVerticalStripGrowth` (in fact it
is uniformly bounded for `|Im s| ≥ 1` on every vertical strip). -/
theorem hasVerticalStripGrowth_completedDedekindZeta (K : Type*) [Field K] [NumberField K] :
    TauCeti.HasVerticalStripGrowth (NumberField.Hecke.completedDedekindZeta K) := by
  rw [TauCeti.hasVerticalStripGrowth_iff]
  intro a b _
  obtain ⟨M, hM, hxi⟩ := exists_norm_dedekindXi_le_strip K a b
  refine ⟨2 * M, by positivity, 0, le_rfl, 1, zero_le_one, fun s hs ht ↦ ?_⟩
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at ht; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at ht; linarith
  have h1s : 1 ≤ ‖s‖ := ht.trans (Complex.abs_im_le_norm s)
  have h1s1 : 1 ≤ ‖s - 1‖ := ht.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hmul := NumberField.dedekindXi_eq_mul_completedDedekindZeta (K := K) hs0 hs1
  have hnorm :
      ‖NumberField.Hecke.completedDedekindZeta K s‖ ≤ 2 * ‖NumberField.dedekindXi K s‖ := by
    have hEq : ‖NumberField.dedekindXi K s‖ =
        (1 / 2 : ℝ) * ‖s‖ * ‖s - 1‖ * ‖NumberField.Hecke.completedDedekindZeta K s‖ := by
      rw [hmul]; simp only [norm_mul]; norm_num
    have hprod : 1 ≤ ‖s‖ * ‖s - 1‖ := one_le_mul_of_one_le_of_one_le h1s h1s1
    nlinarith [norm_nonneg (NumberField.Hecke.completedDedekindZeta K s)]
  rw [Real.rpow_zero, mul_one]
  exact hnorm.trans (by linarith [hxi s hs])

private lemma exists_norm_dedekindZetaCleared_le_exp_strip (K : Type*) [Field K] [NumberField K]
    (a b : ℝ) :
    ∃ C > 0, ∃ B ≥ 0, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖dedekindZetaCleared K s‖ ≤ C * Real.exp (B * ‖s‖ ^ (1 : ℝ)) := by
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  obtain ⟨C_R, hCR, hGR⟩ := exists_norm_inv_Gamma_le_exp_strip (a / 2) (b / 2)
  obtain ⟨C_C, hCC, hGC⟩ := exists_norm_inv_Gamma_le_exp_strip a b
  obtain ⟨M_xi, hMxi, hxi⟩ := exists_norm_dedekindXi_le_strip K a b
  set C_D : ℝ := max (((NumberField.discr K).natAbs : ℝ) ^ (-a / 2))
    (((NumberField.discr K).natAbs : ℝ) ^ (-b / 2))
  set C_piR : ℝ := max (Real.pi ^ (a / 2)) (Real.pi ^ (b / 2))
  set C_piC : ℝ := (1 / 2 : ℝ) * max ((2 * Real.pi) ^ a) ((2 * Real.pi) ^ b)
  have hCD : 0 < C_D := lt_max_of_lt_left (Real.rpow_pos_of_pos hD_pos _)
  have hCpiR : 0 < C_piR := lt_max_of_lt_left (Real.rpow_pos_of_pos Real.pi_pos _)
  have hCpiC : 0 < C_piC :=
    mul_pos (by norm_num) (lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _))
  set C : ℝ := C_D * (C_piR * C_R) ^ nrRealPlaces K * (C_piC * C_C) ^ nrComplexPlaces K * (2 * M_xi)
  set B : ℝ := Real.pi * ((nrRealPlaces K : ℝ) + (nrComplexPlaces K : ℝ))
  refine ⟨C, by dsimp [C]; positivity, B, by dsimp [B]; positivity, fun s hs ↦ ?_⟩
  rw [dedekindZetaCleared_def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul,
    Complex.norm_two]
  have hD_le : ‖(((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ ≤ C_D := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos, show (-s / 2).re = -s.re / 2 by simp]
    rcases le_total 1 ((NumberField.discr K).natAbs : ℝ) with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hD_pos h1 (by linarith [hs.2])).trans
        (le_max_right _ _)
  have hR_le : ‖(Complex.Gammaℝ s)⁻¹‖ ≤ (C_piR * C_R) * Real.exp (Real.pi * ‖s‖) := by
    rw [inv_Gammaℝ_eq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.div_ofNat_re]
    have hpi_le : Real.pi ^ (s.re / 2) ≤ C_piR :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
        (by linarith [hs.2])).trans (le_max_right _ _)
    have hG_le := hGR (s / 2) ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
    have him_le : |(s / 2).im| ≤ ‖s‖ := by
      rw [Complex.div_ofNat_im, abs_div, abs_of_pos (zero_lt_two' ℝ)]
      linarith [Complex.abs_im_le_norm s, abs_nonneg s.im]
    calc Real.pi ^ (s.re / 2) * ‖(Complex.Gamma (s / 2))⁻¹‖
        ≤ C_piR * (C_R * Real.exp (Real.pi * |(s / 2).im|)) := by gcongr
      _ ≤ C_piR * (C_R * Real.exp (Real.pi * ‖s‖)) := by gcongr
      _ = (C_piR * C_R) * Real.exp (Real.pi * ‖s‖) := by ring
  have hC_le : ‖(Complex.Gammaℂ s)⁻¹‖ ≤ (C_piC * C_C) * Real.exp (Real.pi * ‖s‖) := by
    rw [inv_Gammaℂ_eq, norm_mul, norm_mul, norm_inv, Complex.norm_two,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have h2pi_le : (2 : ℝ)⁻¹ * (2 * Real.pi) ^ s.re ≤ C_piC := by
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      dsimp [C_piC]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hs.2).trans
        (le_max_right _ _)
    have hG_le := hGC s hs
    calc (2 : ℝ)⁻¹ * (2 * Real.pi) ^ s.re * ‖(Complex.Gamma s)⁻¹‖
        ≤ C_piC * (C_C * Real.exp (Real.pi * |s.im|)) := by gcongr
      _ ≤ C_piC * (C_C * Real.exp (Real.pi * ‖s‖)) := by
          gcongr; exact Complex.abs_im_le_norm s
      _ = (C_piC * C_C) * Real.exp (Real.pi * ‖s‖) := by ring
  have hR_pow : ‖(Complex.Gammaℝ s)⁻¹‖ ^ nrRealPlaces K ≤
      (C_piR * C_R) ^ nrRealPlaces K * Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * ‖s‖)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hR_le _).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
  have hC_pow : ‖(Complex.Gammaℂ s)⁻¹‖ ^ nrComplexPlaces K ≤
      (C_piC * C_C) ^ nrComplexPlaces K * Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * ‖s‖)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hC_le _).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
  have hxi_le : 2 * ‖NumberField.dedekindXi K s‖ ≤ 2 * M_xi := by linarith [hxi s hs]
  rw [Real.rpow_one]
  calc ‖(((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ *
          ‖(Complex.Gammaℝ s)⁻¹‖ ^ nrRealPlaces K *
          ‖(Complex.Gammaℂ s)⁻¹‖ ^ nrComplexPlaces K *
          (2 * ‖NumberField.dedekindXi K s‖)
      ≤ C_D * ((C_piR * C_R) ^ nrRealPlaces K *
            Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * ‖s‖))) *
          ((C_piC * C_C) ^ nrComplexPlaces K *
            Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * ‖s‖))) *
          (2 * M_xi) := by gcongr
    _ = C * (Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * ‖s‖)) *
          Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * ‖s‖))) := by dsimp [C]; ring
    _ = C * Real.exp (B * ‖s‖) := by
          rw [← Real.exp_add]; congr 2; dsimp [B]; ring

private lemma exists_norm_dedekindZetaCleared_le_left_line (K : Type*) [Field K] [NumberField K]
    {σ₁ : ℝ} (hσ₁ : 2 ≤ 1 - σ₁) :
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, w.re = σ₁ →
      ‖dedekindZetaCleared K w‖ ≤ C * (1 + |w.im|) ^ A := by
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  obtain ⟨C₁, hC₁, A₁, hA₁, hG₁⟩ := exists_norm_Gamma_half_div_Gamma_half_le_poly σ₁ σ₁
  obtain ⟨C₂, hC₂, A₂, hA₂, hG₂⟩ := exists_norm_Gamma_div_Gamma_le_poly σ₁ σ₁
  -- Compact vertical segment `|w.im| ≤ 1` bounded by continuity.
  have hcont : Continuous fun t : ℝ ↦ ‖dedekindZetaCleared K ((σ₁ : ℂ) + (t : ℂ) * I)‖ :=
    ((differentiable_dedekindZetaCleared K).continuous.comp (by fun_prop)).norm
  obtain ⟨M_cpt, hMcpt⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hcont.continuousOn
  set M_ζ : ℝ := ∑' n, ‖LSeries.term (fun k ↦ (TauCeti.dedekindZetaCoeff K k : ℂ)) (2 : ℂ) n‖
  have hMζ : 0 ≤ M_ζ := tsum_nonneg fun _ ↦ norm_nonneg _
  set K_R : ℝ := Real.pi ^ ((2 * σ₁ - 1) / 2) * C₁
  set K_C : ℝ := (2 * Real.pi) ^ (2 * σ₁ - 1) * C₂
  have hKR : 0 < K_R := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) hC₁
  have hKC : 0 < K_C := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hC₂
  set K_D : ℝ := ((NumberField.discr K).natAbs : ℝ) ^ ((1 - 2 * σ₁) / 2)
  have hKD : 0 < K_D := Real.rpow_pos_of_pos hD_pos _
  set K_poly : ℝ := (|1 - σ₁| + 1) * (|σ₁| + 1)
  have hKpoly : 0 < K_poly := by dsimp [K_poly]; positivity
  set C_tail : ℝ := K_poly * K_D * K_R ^ nrRealPlaces K * K_C ^ nrComplexPlaces K * (M_ζ + 1)
  have hCtail : 0 < C_tail := by dsimp [C_tail]; positivity
  set A : ℝ := 2 + (nrRealPlaces K : ℝ) * A₁ + (nrComplexPlaces K : ℝ) * A₂
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨max M_cpt 0 + C_tail, add_pos_of_nonneg_of_pos (le_max_right _ _) hCtail, A, hA,
    fun w hw ↦ ?_⟩
  have hweq : w = (σ₁ : ℂ) + (w.im : ℂ) * I := by rw [← hw]; exact (Complex.re_add_im w).symm
  by_cases him : 1 ≤ |w.im|
  · -- Functional equation expresses `dedekindZetaCleared K w` via `1 - w` where `Re(1 - w) ≥ 2`.
    have h1wre : 1 < (1 - w).re := by simp [hw]; linarith
    have hxi_eq : 2 * NumberField.dedekindXi K w =
        (1 - w) * (-w) * (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ ((1 - w) / 2) *
          Complex.Gammaℝ (1 - w) ^ nrRealPlaces K * Complex.Gammaℂ (1 - w) ^ nrComplexPlaces K *
          NumberField.dedekindZeta K (1 - w) := by
      rw [← NumberField.dedekindXi_one_sub, NumberField.dedekindXi_eq_mul_dedekindZeta h1wre]
      ring
    have hcl_eq : dedekindZetaCleared K w =
        (1 - w) * (-w) *
          ((((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-w / 2) *
            (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ ((1 - w) / 2)) *
          (Complex.Gammaℝ (1 - w) / Complex.Gammaℝ w) ^ nrRealPlaces K *
          (Complex.Gammaℂ (1 - w) / Complex.Gammaℂ w) ^ nrComplexPlaces K *
          NumberField.dedekindZeta K (1 - w) := by
      rw [dedekindZetaCleared_def, hxi_eq]
      simp only [div_eq_mul_inv, mul_pow]
      ring
    have hpoly : ‖(1 - w) * (-w)‖ ≤ K_poly * (1 + |w.im|) ^ (2 : ℝ) := by
      rw [norm_mul, norm_neg]
      have h1 : ‖1 - w‖ ≤ (|1 - σ₁| + 1) * (1 + |w.im|) := by
        have := Complex.norm_le_abs_re_add_abs_im (1 - w)
        simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg, hw] at this
        nlinarith [abs_nonneg (1 - σ₁), abs_nonneg w.im]
      have h2 : ‖w‖ ≤ (|σ₁| + 1) * (1 + |w.im|) := by
        have := Complex.norm_le_abs_re_add_abs_im w
        rw [hw] at this
        nlinarith [abs_nonneg σ₁, abs_nonneg w.im]
      calc ‖1 - w‖ * ‖w‖
          ≤ ((|1 - σ₁| + 1) * (1 + |w.im|)) * ((|σ₁| + 1) * (1 + |w.im|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = K_poly * (1 + |w.im|) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; dsimp [K_poly]; ring
    have hD_norm : ‖(((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-w / 2) *
        (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ ((1 - w) / 2)‖ = K_D := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hD_pos, ← Real.rpow_add hD_pos]
      congr 1; simp [hw]; ring
    have hGR_rat : ‖Complex.Gammaℝ (1 - w) / Complex.Gammaℝ w‖ ≤ K_R * (1 + |w.im|) ^ A₁ := by
      rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def,
        show ((Real.pi : ℂ) ^ (-(1 - w) / 2) * Complex.Gamma ((1 - w) / 2)) /
            ((Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) =
          ((Real.pi : ℂ) ^ (-(1 - w) / 2) / (Real.pi : ℂ) ^ (-w / 2)) *
            (Complex.Gamma ((1 - w) / 2) / Complex.Gamma (w / 2)) by ring,
        norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos,
        show (-(1 - w) / 2).re - (-w / 2).re = (2 * σ₁ - 1) / 2 by simp [hw]; ring]
      exact (mul_le_mul_of_nonneg_left
        (hG₁ w ⟨hw.ge, hw.le⟩ him) (Real.rpow_pos_of_pos Real.pi_pos _).le).trans_eq
        (by dsimp [K_R]; ring)
    have hGC_rat : ‖Complex.Gammaℂ (1 - w) / Complex.Gammaℂ w‖ ≤ K_C * (1 + |w.im|) ^ A₂ := by
      have h2pi_ne : (2 : ℂ) ≠ 0 := two_ne_zero
      rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def,
        show (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - w)) * Complex.Gamma (1 - w)) /
            (2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w) =
          ((2 * (Real.pi : ℂ)) ^ (-(1 - w)) / (2 * (Real.pi : ℂ)) ^ (-w)) *
            (Complex.Gamma (1 - w) / Complex.Gamma w) by field_simp [h2pi_ne],
        norm_mul, norm_div,
        show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        ← Real.rpow_sub (by positivity : (0 : ℝ) < 2 * Real.pi),
        show (-(1 - w)).re - (-w).re = 2 * σ₁ - 1 by simp [hw]; ring]
      exact (mul_le_mul_of_nonneg_left
        (hG₂ w ⟨hw.ge, hw.le⟩ him)
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).le).trans_eq
        (by dsimp [K_C]; ring)
    have hGR_pow : ‖Complex.Gammaℝ (1 - w) / Complex.Gammaℝ w‖ ^ nrRealPlaces K ≤
        K_R ^ nrRealPlaces K * (1 + |w.im|) ^ ((nrRealPlaces K : ℝ) * A₁) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hGR_rat _).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (_ ^ A₁), ← Real.rpow_mul (by positivity), mul_comm A₁]
    have hGC_pow : ‖Complex.Gammaℂ (1 - w) / Complex.Gammaℂ w‖ ^ nrComplexPlaces K ≤
        K_C ^ nrComplexPlaces K * (1 + |w.im|) ^ ((nrComplexPlaces K : ℝ) * A₂) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hGC_rat _).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (_ ^ A₂), ← Real.rpow_mul (by positivity), mul_comm A₂]
    have hζ_le : ‖NumberField.dedekindZeta K (1 - w)‖ ≤ M_ζ + 1 :=
      (norm_dedekindZeta_le_of_two_le_re K (by simp [hw]; linarith)).trans (by linarith)
    have hbase : 0 < 1 + |w.im| := by positivity
    rw [hcl_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hD_norm]
    calc ‖(1 - w) * (-w)‖ * K_D * ‖Complex.Gammaℝ (1 - w) / Complex.Gammaℝ w‖ ^ nrRealPlaces K *
            ‖Complex.Gammaℂ (1 - w) / Complex.Gammaℂ w‖ ^ nrComplexPlaces K *
            ‖NumberField.dedekindZeta K (1 - w)‖
        ≤ (K_poly * (1 + |w.im|) ^ (2 : ℝ)) * K_D *
            (K_R ^ nrRealPlaces K * (1 + |w.im|) ^ ((nrRealPlaces K : ℝ) * A₁)) *
            (K_C ^ nrComplexPlaces K * (1 + |w.im|) ^ ((nrComplexPlaces K : ℝ) * A₂)) *
            (M_ζ + 1) := by gcongr
      _ = C_tail * ((1 + |w.im|) ^ (2 : ℝ) * (1 + |w.im|) ^ ((nrRealPlaces K : ℝ) * A₁) *
            (1 + |w.im|) ^ ((nrComplexPlaces K : ℝ) * A₂)) := by dsimp [C_tail]; ring
      _ = C_tail * (1 + |w.im|) ^ A := by
            rw [← Real.rpow_add hbase, ← Real.rpow_add hbase]
      _ ≤ (max M_cpt 0 + C_tail) * (1 + |w.im|) ^ A := by
            gcongr; linarith [le_max_right M_cpt 0]
  · push Not at him
    have hleM : ‖dedekindZetaCleared K w‖ ≤ M_cpt := by
      rw [hweq]; exact hMcpt ⟨w.im, abs_le.mp him.le, rfl⟩
    have hpow1 : (1 : ℝ) ≤ (1 + |w.im|) ^ A :=
      Real.one_le_rpow (by linarith [abs_nonneg w.im]) hA
    calc ‖dedekindZetaCleared K w‖ ≤ max M_cpt 0 := hleM.trans (le_max_left _ _)
      _ ≤ (max M_cpt 0 + C_tail) * 1 := by linarith
      _ ≤ (max M_cpt 0 + C_tail) * (1 + |w.im|) ^ A := by gcongr

/-- **Phragmén–Lindelöf uniform polynomial growth of `dedekindZetaCleared K`**: for every number
field `K`, `dedekindZetaCleared K` satisfies `TauCeti.HasVerticalStripGrowth`. -/
theorem hasVerticalStripGrowth_dedekindZetaCleared (K : Type*) [Field K] [NumberField K] :
    TauCeti.HasVerticalStripGrowth (dedekindZetaCleared K) := by
  rw [TauCeti.hasVerticalStripGrowth_iff]
  intro a b _
  set σ₂ : ℝ := max b 2 + 1
  set σ₁ : ℝ := min a (1 - σ₂) - 1
  have hσ₂_ge2 : 2 ≤ σ₂ := by dsimp [σ₂]; linarith [le_max_right b 2]
  have hσ₁_lt_a : σ₁ < a := by dsimp [σ₁]; linarith [min_le_left a (1 - σ₂)]
  have hσ₁_lt_σ₂ : σ₁ < σ₂ := by
    dsimp [σ₁, σ₂]; linarith [min_le_right a (1 - σ₂), le_max_right b 2]
  have h1σ₁_ge2 : 2 ≤ 1 - σ₁ := by
    dsimp [σ₁]; linarith [min_le_right a (1 - σ₂)]
  obtain ⟨C_L, hCL, A_L, hAL, hleft⟩ := exists_norm_dedekindZetaCleared_le_left_line K h1σ₁_ge2
  set M_ζ : ℝ := ∑' n, ‖LSeries.term (fun k ↦ (TauCeti.dedekindZetaCoeff K k : ℂ)) (2 : ℂ) n‖
  have hMζ : 0 ≤ M_ζ := tsum_nonneg fun _ ↦ norm_nonneg _
  set C_R : ℝ := (|σ₂| + 1) * (|σ₂ - 1| + 1) * (M_ζ + 1)
  have hCR : 0 < C_R := by dsimp [C_R]; positivity
  have hright : ∀ w : ℂ, w.re = σ₂ → ‖dedekindZetaCleared K w‖ ≤ C_R * (1 + |w.im|) ^ (2 : ℝ) := by
    intro w hw
    have hw1_gt : 1 < w.re := by linarith
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw1_gt; norm_num at hw1_gt
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw1_gt
    rw [dedekindZetaCleared_eq_mul_dedekindZetaCont K hw0 hw1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw1_gt, norm_mul, norm_mul]
    have h1 : ‖w‖ ≤ (|σ₂| + 1) * (1 + |w.im|) := by
      have := Complex.norm_le_abs_re_add_abs_im w; rw [hw] at this
      nlinarith [abs_nonneg σ₂, abs_nonneg w.im]
    have h2 : ‖w - 1‖ ≤ (|σ₂ - 1| + 1) * (1 + |w.im|) := by
      have := Complex.norm_le_abs_re_add_abs_im (w - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, hw] at this
      nlinarith [abs_nonneg (σ₂ - 1), abs_nonneg w.im]
    have h3 : ‖NumberField.dedekindZeta K w‖ ≤ M_ζ + 1 :=
      (norm_dedekindZeta_le_of_two_le_re K (by linarith)).trans (by linarith)
    calc ‖w‖ * ‖w - 1‖ * ‖NumberField.dedekindZeta K w‖
        ≤ ((|σ₂| + 1) * (1 + |w.im|)) * ((|σ₂ - 1| + 1) * (1 + |w.im|)) * (M_ζ + 1) := by
          gcongr
      _ = C_R * (1 + |w.im|) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; dsimp [C_R]; ring
  set k : ℕ := ⌈max A_L 2⌉₊
  have hk_L : A_L ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hk_2 : (2 : ℝ) ≤ (k : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  set G : ℂ → ℂ := fun z ↦ dedekindZetaCleared K z / (z - ((σ₁ - 1 : ℝ) : ℂ)) ^ k
  have hden_ge1 : ∀ z : ℂ, σ₁ ≤ z.re → 1 ≤ ‖z - ((σ₁ - 1 : ℝ) : ℂ)‖ := fun z hz ↦
    (show 1 ≤ (z - ((σ₁ - 1 : ℝ) : ℂ)).re by simp; linarith).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hden_im : ∀ z : ℂ, σ₁ ≤ z.re → 1 + |z.im| ≤ 2 * ‖z - ((σ₁ - 1 : ℝ) : ℂ)‖ := fun z hz ↦ by
    have h1 := hden_ge1 z hz
    have h2 : |z.im| ≤ ‖z - ((σ₁ - 1 : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (z - ((σ₁ - 1 : ℝ) : ℂ))
    linarith
  have hG_diff : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo σ₁ σ₂) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    have hzre : σ₁ ≤ z.re :=
      closure_minimal (fun _ (h : _ ∈ Complex.re ⁻¹' Set.Ioo σ₁ σ₂) ↦ h.1.le)
        (isClosed_le continuous_const Complex.continuous_re) hz
    refine ((differentiable_dedekindZetaCleared K z).div ((differentiableAt_id.sub_const _).pow k)
      (pow_ne_zero k fun h0 ↦ ?_)).differentiableWithinAt
    have := congrArg Complex.re (sub_eq_zero.mp h0); simp at this; linarith
  obtain ⟨C_exp, _, B_exp, _, hexp⟩ := exists_norm_dedekindZetaCleared_le_exp_strip K σ₁ σ₂
  have hG_exp : ∃ A B : ℝ, G =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨1, B_exp, Asymptotics.IsBigO.of_bound C_exp ?_⟩
    filter_upwards [(eventually_mem_principal
      (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)).filter_mono inf_le_right] with w hw
    dsimp [G]
    rw [norm_div, norm_pow, Real.abs_exp]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hden_ge1 w hw.1.le))).trans
      (hexp w ⟨hw.1.le, hw.2.le⟩)
  set C_PL : ℝ := max C_L C_R * 2 ^ k
  have hCPL : 0 < C_PL := by dsimp [C_PL]; positivity
  have hG_left : ∀ w : ℂ, w.re = σ₁ → ‖G w‖ ≤ C_PL := fun w hw ↦ by
    have hden_pos : 0 < ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := lt_of_lt_of_le zero_lt_one (hden_ge1 w hw.ge)
    dsimp [G]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hden_pos k)]
    have h1 : (1 + |w.im|) ^ A_L ≤ (1 + |w.im|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) hk_L
    have h2 : (1 + |w.im|) ^ k ≤ (2 * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖) ^ k :=
      pow_le_pow_left₀ (by positivity) (hden_im w hw.ge) k
    calc ‖dedekindZetaCleared K w‖ ≤ C_L * (1 + |w.im|) ^ A_L := hleft w hw
      _ ≤ max C_L C_R * (2 * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖) ^ k :=
          mul_le_mul (le_max_left _ _) (h1.trans h2) (by positivity) (by positivity)
      _ = C_PL * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ k := by rw [mul_pow]; dsimp [C_PL]; ring
  have hG_right : ∀ w : ℂ, w.re = σ₂ → ‖G w‖ ≤ C_PL := fun w hw ↦ by
    have hden_pos : 0 < ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (hden_ge1 w (by linarith))
    dsimp [G]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hden_pos k)]
    have h1 : (1 + |w.im|) ^ (2 : ℝ) ≤ (1 + |w.im|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) hk_2
    have h2 : (1 + |w.im|) ^ k ≤ (2 * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖) ^ k :=
      pow_le_pow_left₀ (by positivity) (hden_im w (by linarith)) k
    calc ‖dedekindZetaCleared K w‖ ≤ C_R * (1 + |w.im|) ^ (2 : ℝ) := hright w hw
      _ ≤ max C_L C_R * (2 * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖) ^ k :=
          mul_le_mul (le_max_right _ _) (h1.trans h2) (by positivity) (by positivity)
      _ = C_PL * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ k := by rw [mul_pow]; dsimp [C_PL]; ring
  set K_den : ℝ := σ₂ - σ₁ + 2
  have hKden : 0 < K_den := by dsimp [K_den]; linarith
  refine ⟨C_PL * K_den ^ k, by positivity, (k : ℝ), Nat.cast_nonneg k, 0, le_rfl, fun s hs _ ↦ ?_⟩
  have hs_in : s.re ∈ Set.Icc σ₁ σ₂ :=
    ⟨hσ₁_lt_a.le.trans hs.1, hs.2.trans (by dsimp [σ₂]; linarith [le_max_left b 2])⟩
  have hGs : ‖G s‖ ≤ C_PL :=
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hσ₁_lt_σ₂ hG_diff hG_exp
      hG_left hG_right hs_in
  have hden_pos : 0 < ‖s - ((σ₁ - 1 : ℝ) : ℂ)‖ := lt_of_lt_of_le zero_lt_one (hden_ge1 s hs_in.1)
  have hden_hi : ‖s - ((σ₁ - 1 : ℝ) : ℂ)‖ ≤ K_den * (1 + |s.im|) := by
    have hre_bd : |(s - ((σ₁ - 1 : ℝ) : ℂ)).re| ≤ σ₂ - σ₁ + 1 := by
      simp only [sub_re, ofReal_re]
      exact abs_le.mpr ⟨by linarith [hs_in.1, hs_in.2], by linarith [hs_in.2]⟩
    have := Complex.norm_le_abs_re_add_abs_im (s - ((σ₁ - 1 : ℝ) : ℂ))
    simp only [sub_im, ofReal_im, sub_zero] at this
    dsimp [K_den]; nlinarith [abs_nonneg s.im]
  dsimp [G] at hGs
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hden_pos k)] at hGs
  exact hGs.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hden_hi k)
    hCPL.le).trans_eq (by rw [mul_pow, Real.rpow_natCast]; ring)

/-- **Uniform polynomial growth of `NumberField.Hecke.dedekindZetaCont K`**: for every number
field `K`, `dedekindZetaCont K` satisfies `TauCeti.HasVerticalStripGrowth`. -/
theorem hasVerticalStripGrowth_dedekindZetaCont (K : Type*) [Field K] [NumberField K] :
    TauCeti.HasVerticalStripGrowth (NumberField.Hecke.dedekindZetaCont K) := by
  rw [TauCeti.hasVerticalStripGrowth_iff]
  intro a b hab
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := TauCeti.hasVerticalStripGrowth_iff.mp
    (hasVerticalStripGrowth_dedekindZetaCleared K) a b hab
  refine ⟨C, hC, A, hA, max T₀ 1, le_max_of_le_right zero_le_one, fun s hs ht ↦ ?_⟩
  have ht1 : 1 ≤ |s.im| := (le_max_right T₀ 1).trans ht
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at ht1; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at ht1; linarith
  have h1s : 1 ≤ ‖s‖ := ht1.trans (Complex.abs_im_le_norm s)
  have h1s1 : 1 ≤ ‖s - 1‖ := ht1.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hcl := hbd s hs ((le_max_left T₀ 1).trans ht)
  rw [dedekindZetaCleared_eq_mul_dedekindZetaCont K hs0 hs1, norm_mul, norm_mul] at hcl
  have hprod : 1 ≤ ‖s‖ * ‖s - 1‖ := one_le_mul_of_one_le_of_one_le h1s h1s1
  exact (le_mul_of_one_le_left (norm_nonneg _) hprod).trans hcl

/-- **Uniform polynomial growth of `TauCeti.LFunctions.dedekindZetaC K`**: for every number field
`K`, `dedekindZetaC K` satisfies `TauCeti.HasVerticalStripGrowth`. -/
theorem hasVerticalStripGrowth_dedekindZetaC (K : Type*) [Field K] [NumberField K] :
    TauCeti.HasVerticalStripGrowth (TauCeti.LFunctions.dedekindZetaC K) := by
  rw [TauCeti.hasVerticalStripGrowth_iff]
  intro a b hab
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := TauCeti.hasVerticalStripGrowth_iff.mp
    (hasVerticalStripGrowth_dedekindZetaCont K) a b hab
  refine ⟨C, hC, A, hA, max T₀ 1, le_max_of_le_right zero_le_one, fun s hs ht ↦ ?_⟩
  have him : s.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le one_pos ((le_max_right T₀ 1).trans ht))
  rw [dedekindZetaC_eq_dedekindZetaCont_of_im_ne_zero K him]
  exact hbd s hs ((le_max_left T₀ 1).trans ht)

/-! ### Part 4: Specialization to `ℚ` and `riemannZeta` -/

/-- For `K = ℚ`, the pole-cleared Dedekind zeta function takes value `1` at `s = 1`. -/
theorem dedekindZetaCleared_rat_one : dedekindZetaCleared ℚ 1 = 1 := by
  rw [dedekindZetaCleared_one, EulerProduct.dedekindZeta_residue_rat, Complex.ofReal_one]

/-- Away from `s = 0` and `s = 1`, Hecke's continued Dedekind zeta function of `ℚ` coincides with
Mathlib's `riemannZeta`. -/
theorem dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    NumberField.Hecke.dedekindZetaCont ℚ s = riemannZeta s := by
  have hr1 : nrRealPlaces ℚ = 1 := nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)
  have hr2 : nrComplexPlaces ℚ = 0 :=
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)
  have hd : (NumberField.discr ℚ).natAbs = 1 := by rw [NumberField.discr_rat]; rfl
  have hcl : dedekindZetaCleared ℚ s = s * (s - 1) * riemannZeta s := by
    rw [dedekindZetaCleared_def, hr1, hr2, hd, NumberField.dedekindXi_rat_eq_riemannXi,
      riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
    simp only [Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, pow_one, pow_zero, mul_one,
      one_mul]
    rw [div_eq_mul_inv]
    ring
  rw [dedekindZetaCleared_eq_mul_dedekindZetaCont ℚ hs0 hs1] at hcl
  exact mul_left_cancel₀ (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hcl

/-- **Specialization to `ℚ`**: `riemannZeta` satisfies `TauCeti.HasVerticalStripGrowth`, deduced
directly from `hasVerticalStripGrowth_dedekindZetaCont ℚ`. -/
theorem hasVerticalStripGrowth_riemannZeta_via_dedekind :
    TauCeti.HasVerticalStripGrowth riemannZeta := by
  rw [TauCeti.hasVerticalStripGrowth_iff]
  intro a b hab
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := TauCeti.hasVerticalStripGrowth_iff.mp
    (hasVerticalStripGrowth_dedekindZetaCont ℚ) a b hab
  refine ⟨C, hC, A, hA, max T₀ 1, le_max_of_le_right zero_le_one, fun s hs ht ↦ ?_⟩
  have ht1 : 1 ≤ |s.im| := (le_max_right T₀ 1).trans ht
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at ht1; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at ht1; linarith
  rw [← dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one hs0 hs1]
  exact hbd s hs ((le_max_left T₀ 1).trans ht)

end NumberField.IdelicZeta
