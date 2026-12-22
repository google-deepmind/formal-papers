module

public import PaperLib.Analysis.Sobolev.IntervalThirdOrder
public import Mathlib.Analysis.Distribution.TestFunction

import PaperLib.Analysis.Sobolev.BanachAubinLions
import PaperLib.Analysis.Sobolev.IntervalSobolevLifts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Distributional Regularity in $H^1(a, b)$ and $H^3(a, b)$

This module proves first-order and third-order one-dimensional distributional regularity theorems
on bounded open intervals `(a, b)` (`a < b`):

1. **First-order distributional $H^1(a, b)$ regularity**: if `w, g ∈ L²(a, b)` satisfy
   `∫ x in Ioo a b, w x * deriv (φ : ℝ → ℝ) x = -∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x` for all
   test functions `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)`, then there exists
   `u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` with `W1p.value u = w` and `W1p.gradient u = g`
   (`exists_w1p_of_testFunction_pairing`).
2. **Third-order distributional $H^3(a, b)$ regularity**: if `w, g ∈ L²(a, b)` satisfy
   `∫ x in Ioo a b, w x * iteratedDeriv 3 (φ : ℝ → ℝ) x = -∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x`
   for all test functions `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)`, then there exists
   `u : IntervalH3 a b` with `Wkp.value 3 u = w` and
   `Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u = g`
   (`exists_intervalH3_of_testFunction_pairing`).

The third-order proof subtracts a triple interval primitive `G₃` of `g`, reducing to a function
`r = w - G₃` annihilating `φ'''` for all test functions `φ`, and successively eliminates quadratic
and linear polynomial remainders via normalized bump-function primitives and the one-dimensional
du Bois--Reymond lemma.

## Main declarations

* `IntervalSobolev.exists_w1p_of_testFunction_pairing`: distributional `H¹(a, b)` constructor.
* `IntervalSobolev.exists_intervalH3_of_testFunction_pairing`: distributional `H³(a, b)`
  constructor.

## References

* Victor Hugo Gonzalez Martinez, Juan Ricardo Muñoz, *Feedback boundary stabilization for the
  Hirota-Satsuma system with time-delay*, arXiv:2408.15705 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Real Topology
open TauCeti

namespace IntervalSobolev

section DistributionalRegularity

variable {a b : ℝ}

/-- **Distributional `H¹(a, b)` constructor from `L²` test-function pairings.**
If `a < b` and `w, g ∈ L²(a, b)` satisfy
`∫ x in Ioo a b, w x * deriv (φ : ℝ → ℝ) x = -∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x`
for every compactly supported smooth test function `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)`, then there
exists `u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` with `W1p.value u = w` and `W1p.gradient u = g`. -/
theorem exists_w1p_of_testFunction_pairing (hab : a < b)
    (w g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hpair : ∀ φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b, w x * deriv (φ : ℝ → ℝ) x =
        -∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x) :
    ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.value u = w ∧ W1p.gradient u = g := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  have hw_int : IntegrableOn (w : ℝ → ℝ) (Ioo a b) volume := (Lp.memLp w).integrable (by norm_num)
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo a b) volume := (Lp.memLp g).integrable (by norm_num)
  obtain ⟨c, hc⟩ := exists_ae_eq_add_intervalIntegral_of_integral_deriv_smul
    hw_int.locallyIntegrableOn hg_int fun φ ↦ by
      have h1 : (fun t ↦ deriv (φ : ℝ → ℝ) t • w t) = fun t ↦ w t * deriv (φ : ℝ → ℝ) t := by
        ext t
        rw [smul_eq_mul, mul_comm]
      have h2 : (fun t ↦ (φ : ℝ → ℝ) t • g t) = fun t ↦ g t * (φ : ℝ → ℝ) t := by
        ext t
        rw [smul_eq_mul, mul_comm]
      rw [h1, h2, hpair φ]
  let G₁ : ℝ → ℝ := fun t ↦ ∫ s in a..t, g s
  have hG₁c : ContinuousOn G₁ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg_int
      (left_mem_Icc.2 hab.le)
  have hG₁m : MemLp G₁ 2 (volume.restrict (Ioo a b)) :=
    hG₁c.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hdG₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ G₁ g 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hg_int
  have hF : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (hG₁m.toLp G₁ : ℝ → ℝ) (fun x ↦ innerSL ℝ (g x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hdG₁.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hG₁m.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards with x
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  let uG : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := W1p.mk (hG₁m.toLp G₁) g hF
  refine ⟨uG + W1p.const c, ?_, ?_⟩
  · apply Lp.ext
    have huG_val : (W1p.value uG : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G₁ := by
      rw [show W1p.value uG = hG₁m.toLp G₁ from W1p.value_mk _ _ _]
      exact hG₁m.coeFn_toLp
    filter_upwards [W1p.value_add_const_ae uG c, huG_val, hc] with x hxadd hxG₁ hxw
    rw [hxadd, hxG₁, hxw, add_comm]
  · rw [map_add, W1p.gradient_const, add_zero, W1p.gradient_mk]

private lemma contDiff_deriv_of_infty {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (deriv ζ) :=
  (contDiff_infty_iff_deriv.mp hζ).2

private lemma tsupport_deriv_subset_Ioo {ζ : ℝ → ℝ} (hζs : tsupport ζ ⊆ Ioo a b) :
    tsupport (deriv ζ) ⊆ Ioo a b :=
  (tsupport_deriv_subset (f := ζ)).trans hζs

private lemma integrable_test_smul_Ioo {ζ q : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζs : tsupport ζ ⊆ Ioo a b) (hq : LocallyIntegrableOn q (Ioo a b) volume) :
    Integrable (fun x ↦ ζ x • q x) :=
  TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    ⟨ζ, hζ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport ζ)
      (hζs.trans Ioo_subset_Icc_self), hζs⟩ hq

private lemma exists_normed_bump_Ioo (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioo a b ∧
      ∫ x, ρ x = 1 := by
  let β : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hrOut : β.rOut = (b - a) / 4 := rfl
  refine ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, ?_, β.integral_normed⟩
  rw [β.tsupport_normed_eq, hrOut, Real.closedBall_eq_Icc]
  exact Icc_subset_Ioo (by linarith) (by linarith)

private lemma exists_test_primitive_sub_bump_integral {ρ η : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Ioo a b)
    (hρ1 : ∫ x, ρ x = 1) (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Ioo a b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      deriv ψ = fun x ↦ η x - (∫ y, η y) * ρ x := by
  have hηc : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (hηs.trans Ioo_subset_Icc_self)
  have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  let ξ : ℝ → ℝ := fun x ↦ η x - (∫ y, η y) * ρ x
  have hξ : ContDiff ℝ ∞ ξ := hη.sub (contDiff_const.mul hρ)
  have hξs : tsupport ξ ⊆ Ioo a b :=
    (tsupport_sub _ _).trans (union_subset hηs (tsupport_mul_subset_right.trans hρs))
  have hξ0 : ∫ x, ξ x = 0 := by
    dsimp only [ξ]
    rw [integral_sub hηi (hρi.const_mul _), MeasureTheory.integral_const_mul, hρ1, mul_one,
      sub_self]
  exact hξ.exists_contDiff_deriv_eq_of_integral_eq_zero hξs hξ0

private lemma integral_deriv_mul_eq_neg_integral_mul_of_tsupport (hab : a < b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ Ioo a b)
    {p p' : ℝ → ℝ} (hp : Continuous p) (hp' : Continuous p')
    (hder : ∀ x, HasDerivAt p (p' x) x) :
    ∫ x, deriv g x * p x = -∫ x, g x * p' x := by
  have hsupp_out : ∀ q r : ℝ → ℝ, tsupport q ⊆ Ioo a b → ∀ x ∉ Ioo a b, q x * r x = 0 :=
    fun q r hqs x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hqs hm), zero_mul]
  have hga : g a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hgs hm).1.ne rfl
  have hgb : g b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hgs hm).2.ne rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (hsupp_out (deriv g) p (tsupport_deriv_subset_Ioo hgs)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hsupp_out g p' hgs),
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_of_le hab.le, ← integral_of_le hab.le]
  have hprod_der : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ g t * p t) (deriv g x * p x + g x * p' x) x :=
    fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt.mul (hder x)
  have hi_a : IntervalIntegrable (fun t ↦ deriv g t * p t) volume a b :=
    ((contDiff_deriv_of_infty hg).continuous.mul hp).intervalIntegrable a b
  have hi_b : IntervalIntegrable (fun t ↦ g t * p' t) volume a b :=
    (hg.continuous.mul hp').intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der (hi_a.add hi_b)
  rw [intervalIntegral.integral_add hi_a hi_b, hga, hgb] at hftc
  linarith [hftc]

private lemma exists_c2_of_integral_deriv3_eq_zero (hab : a < b) {F : ℝ → ℝ}
    (hFloc : LocallyIntegrableOn F (Ioo a b) volume)
    (hF3 : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv (deriv (deriv ψ)) x • F x = 0) :
    ∃ c₂ : ℝ, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo a b →
      ∫ x, deriv (deriv η) x • (F x - c₂ * x ^ 2) = 0 := by
  obtain ⟨ρ, hρ, hρc, hρs, hρ1⟩ := exists_normed_bump_Ioo hab
  let C : ℝ := (1 / 2 : ℝ) * ∫ y, deriv (deriv ρ) y • F y
  refine ⟨C, fun η hη hηs ↦ ?_⟩
  obtain ⟨ψ, hψ, hψs, hψd⟩ :=
    exists_test_primitive_sub_bump_integral hρ hρc hρs hρ1 hη hηs
  have hann := hF3 ψ hψ hψs
  rw [hψd] at hann
  have hd2ξ : deriv (deriv fun x ↦ η x - (∫ y, η y) * ρ x) =
      fun x ↦ deriv (deriv η) x - (∫ y, η y) * deriv (deriv ρ) x := by
    have hd1 : deriv (fun x ↦ η x - (∫ y, η y) * ρ x) =
        fun x ↦ deriv η x - (∫ y, η y) * deriv ρ x := by
      ext x
      have h1 := (hη.differentiable (by simp) x).hasDerivAt
      have h2 := (hρ.differentiable (by simp) x).hasDerivAt.const_mul (∫ y, η y)
      exact (h1.sub h2).deriv
    rw [hd1]
    ext x
    have h1 := ((contDiff_deriv_of_infty hη).differentiable (by simp) x).hasDerivAt
    have h2 :=
      ((contDiff_deriv_of_infty hρ).differentiable (by simp) x).hasDerivAt.const_mul (∫ y, η y)
    exact (h1.sub h2).deriv
  rw [hd2ξ] at hann
  have hd2η_s := tsupport_deriv_subset_Ioo (tsupport_deriv_subset_Ioo hηs)
  have hd2ρ_s := tsupport_deriv_subset_Ioo (tsupport_deriv_subset_Ioo hρs)
  have hd2η_c := contDiff_deriv_of_infty (contDiff_deriv_of_infty hη)
  have hd2ρ_c := contDiff_deriv_of_infty (contDiff_deriv_of_infty hρ)
  have hi1 := integrable_test_smul_Ioo hd2η_c hd2η_s hFloc
  have hi2 := (integrable_test_smul_Ioo hd2ρ_c hd2ρ_s hFloc).const_mul (∫ y, η y)
  have hann' : (∫ x, deriv (deriv η) x • F x) -
      (∫ y, η y) * ∫ x, deriv (deriv ρ) x • F x = 0 := by
    rw [← MeasureTheory.integral_const_mul, ← integral_sub hi1 hi2, ← hann]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul]
    ring
  have hibp_quad : ∫ x, deriv (deriv η) x • (C * x ^ 2) = 2 * C * ∫ x, η x := by
    have h1 := integral_deriv_mul_eq_neg_integral_mul_of_tsupport hab
      (contDiff_deriv_of_infty hη) (tsupport_deriv_subset_Ioo hηs)
      (p := fun x ↦ C * x ^ 2) (p' := fun x ↦ 2 * C * x) (by fun_prop) (by fun_prop)
      fun x ↦ by
        convert (hasDerivAt_pow 2 x).const_mul C using 1
        push_cast
        ring
    have h2 := integral_deriv_mul_eq_neg_integral_mul_of_tsupport hab hη hηs
      (p := fun x ↦ 2 * C * x) (p' := fun _ ↦ 2 * C) (by fun_prop) (by fun_prop)
      fun x ↦ by simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * C)
    simp only [smul_eq_mul]
    rw [h1, h2, neg_neg]
    have hmul : ∫ x, η x * (2 * C) = (2 * C) * ∫ x, η x := by
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hmul]
  have hquad_loc : LocallyIntegrableOn (fun x ↦ C * x ^ 2) (Ioo a b) volume :=
    (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioo
  have hi_quad := integrable_test_smul_Ioo hd2η_c hd2η_s hquad_loc
  have hsub_smul : (fun x ↦ deriv (deriv η) x • (F x - C * x ^ 2)) =
      fun x ↦ deriv (deriv η) x • F x - deriv (deriv η) x • (C * x ^ 2) := by
    ext x
    simp only [smul_sub]
  rw [hsub_smul, integral_sub hi1 hi_quad, hibp_quad]
  dsimp only [C]
  linarith [hann']

private lemma exists_c1_of_integral_deriv2_eq_zero (hab : a < b) {G : ℝ → ℝ}
    (hGloc : LocallyIntegrableOn G (Ioo a b) volume)
    (hG2 : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv (deriv ψ) x • G x = 0) :
    ∃ c₁ : ℝ, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo a b →
      ∫ x, deriv η x • (G x - c₁ * x) = 0 := by
  obtain ⟨ρ, hρ, hρc, hρs, hρ1⟩ := exists_normed_bump_Ioo hab
  let c₁ : ℝ := -∫ y, deriv ρ y • G y
  refine ⟨c₁, fun η hη hηs ↦ ?_⟩
  obtain ⟨ψ, hψ, hψs, hψd⟩ :=
    exists_test_primitive_sub_bump_integral hρ hρc hρs hρ1 hη hηs
  have hann := hG2 ψ hψ hψs
  rw [hψd] at hann
  have hd1ξ : deriv (fun x ↦ η x - (∫ y, η y) * ρ x) =
      fun x ↦ deriv η x - (∫ y, η y) * deriv ρ x := by
    ext x
    have h1 := (hη.differentiable (by simp) x).hasDerivAt
    have h2 := (hρ.differentiable (by simp) x).hasDerivAt.const_mul (∫ y, η y)
    exact (h1.sub h2).deriv
  rw [hd1ξ] at hann
  have hdη_c := contDiff_deriv_of_infty hη
  have hdη_s := tsupport_deriv_subset_Ioo hηs
  have hdρ_c := contDiff_deriv_of_infty hρ
  have hdρ_s := tsupport_deriv_subset_Ioo hρs
  have hi1 := integrable_test_smul_Ioo hdη_c hdη_s hGloc
  have hi2 := (integrable_test_smul_Ioo hdρ_c hdρ_s hGloc).const_mul (∫ y, η y)
  have hann' : (∫ x, deriv η x • G x) - (∫ y, η y) * ∫ x, deriv ρ x • G x = 0 := by
    rw [← MeasureTheory.integral_const_mul, ← integral_sub hi1 hi2, ← hann]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul]
    ring
  have hibp_lin : ∫ x, deriv η x • (c₁ * x) = -c₁ * ∫ x, η x := by
    have h1 := integral_deriv_mul_eq_neg_integral_mul_of_tsupport hab hη hηs
      (p := fun x ↦ c₁ * x) (p' := fun _ ↦ c₁) (by fun_prop) (by fun_prop)
      fun x ↦ by simpa only [mul_one] using (hasDerivAt_id' x).const_mul c₁
    simp only [smul_eq_mul]
    rw [h1]
    have hmul : ∫ x, η x * c₁ = c₁ * ∫ x, η x := by
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hmul]
    ring
  have hlin_loc : LocallyIntegrableOn (fun x ↦ c₁ * x) (Ioo a b) volume :=
    (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioo
  have hi_lin := integrable_test_smul_Ioo hdη_c hdη_s hlin_loc
  have hsub_smul : (fun x ↦ deriv η x • (G x - c₁ * x)) =
      fun x ↦ deriv η x • G x - deriv η x • (c₁ * x) := by
    ext x
    simp only [smul_sub]
  rw [hsub_smul, integral_sub hi1 hi_lin, hibp_lin]
  dsimp only [c₁]
  linarith [hann']

/-- **Distributional `IntervalH3 a b` constructor from `L²` test-function pairings.**
If `a < b` and `w, g ∈ L²(a, b)` satisfy
`∫ x in Ioo a b, w x * iteratedDeriv 3 (φ : ℝ → ℝ) x = -∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x`
for every compactly supported smooth test function `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)`, then there
exists `u ∈ IntervalH3 a b` with `Wkp.value 3 u = w` and
`Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u = g`. -/
theorem exists_intervalH3_of_testFunction_pairing (hab : a < b)
    (w g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hpair : ∀ φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b, w x * iteratedDeriv 3 (φ : ℝ → ℝ) x =
        -∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x) :
    ∃ u : IntervalH3 a b,
      Wkp.value 3 u = w ∧ Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u = g := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp g).integrable (by norm_num)
  let G₁ : ℝ → ℝ := fun t ↦ ∫ s in a..t, g s
  have hG₁c : ContinuousOn G₁ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg_int
      (left_mem_Icc.2 hab.le)
  have hG₁_int : IntegrableOn G₁ (Ioo a b) volume :=
    hG₁c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let G₂ : ℝ → ℝ := fun t ↦ ∫ s in a..t, G₁ s
  have hG₂c : ContinuousOn G₂ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hG₁_int
      (left_mem_Icc.2 hab.le)
  have hG₂_int : IntegrableOn G₂ (Ioo a b) volume :=
    hG₂c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let G₃ : ℝ → ℝ := fun t ↦ ∫ s in a..t, G₂ s
  have hG₃c : ContinuousOn G₃ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hG₂_int
      (left_mem_Icc.2 hab.le)
  have hG₁m : MemLp G₁ 2 (volume.restrict (Ioo a b)) :=
    hG₁c.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hG₂m : MemLp G₂ 2 (volume.restrict (Ioo a b)) :=
    hG₂c.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hG₃m : MemLp G₃ 2 (volume.restrict (Ioo a b)) :=
    hG₃c.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hdG₃ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ G₃ G₂ 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hG₂_int
  have hdG₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ G₂ G₁ 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hG₁_int
  have hdG₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ G₁ g 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hg_int
  obtain ⟨uG, -, -, -, huG₃⟩ :=
    exists_intervalH3_of_hasWeakLineDerivOn hG₃m hG₂m hG₁m (Lp.memLp g) hdG₃ hdG₂ hdG₁
  have huG_pair : ∀ φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b, Wkp.value 3 uG x * iteratedDeriv 3 (φ : ℝ → ℝ) x =
        -∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x := by
    intro φ
    obtain ⟨vφ, hvφ_w1p0, hvφ₀, -, -, hvφ₃, hd1a, hd1b, hd2a, hd2b⟩ :=
      exists_intervalH3_of_testFunction hab φ
    have hibp := setIntegral_iteratedLineDerivZeroL_mul_value hab vφ uG
    rw [valRepH3L_left_of_mem_w1p0 hab hvφ_w1p0, valRepH3L_right_of_mem_w1p0 hab hvφ_w1p0,
      hd1a, hd1b, hd2a, hd2b] at hibp
    have hL :
        ∫ x in Ioo a b, Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) vφ x * Wkp.value 3 uG x =
          ∫ x in Ioo a b, Wkp.value 3 uG x * iteratedDeriv 3 (φ : ℝ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hvφ₃] with x hx
      rw [hx, mul_comm]
    have hR :
        ∫ x in Ioo a b, Wkp.value 3 vφ x * Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) uG x =
          ∫ x in Ioo a b, g x * (φ : ℝ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [value_ae_eq_valRepH3L hab vφ, huG₃, ae_restrict_mem measurableSet_Ioo]
        with x hx1 hx2 hxI
      rw [hx1, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI),
        hvφ₀ ⟨x, Ioo_subset_Icc_self hxI⟩, hx2, mul_comm]
    rw [hL, hR] at hibp
    linarith [hibp]
  let r : ℝ → ℝ := fun x ↦ w x - Wkp.value 3 uG x
  have hr_loc : LocallyIntegrableOn r (Ioo a b) volume :=
    IntegrableOn.locallyIntegrableOn
      (((Lp.memLp w).sub (Lp.memLp (Wkp.value 3 uG))).integrable (by norm_num))
  have hiter_zero : ∀ k : ℕ, iteratedDeriv k (0 : ℝ → ℝ) = 0 := by
    intro k
    induction k with
    | zero => ext t; simp only [iteratedDeriv_zero, Pi.zero_apply]
    | succ k ih => ext t; rw [iteratedDeriv_succ, ih]; exact deriv_const t (0 : ℝ)
  have hr_ann : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv (deriv (deriv ψ)) x • r x = 0 := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    let φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    have hiter3 : ∀ x, deriv (deriv (deriv ψ)) x = iteratedDeriv 3 (φ : ℝ → ℝ) x := fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      rfl
    have hsupp3 : ∀ x ∉ Ioo a b, iteratedDeriv 3 (φ : ℝ → ℝ) x * r x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ hx (φ.tsupport_subset hm)
      have hzero : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hd0 : iteratedDeriv 3 (φ : ℝ → ℝ) x = 0 := by
        rw [hzero.iteratedDeriv_eq 3, hiter_zero 3, Pi.zero_apply]
      rw [hd0, zero_mul]
    have hint_eq : ∫ x, deriv (deriv (deriv ψ)) x • r x =
        ∫ x in Ioo a b, (w x - Wkp.value 3 uG x) * iteratedDeriv 3 (φ : ℝ → ℝ) x := by
      have h1 : (fun x ↦ deriv (deriv (deriv ψ)) x • r x) =
          fun x ↦ iteratedDeriv 3 (φ : ℝ → ℝ) x * r x := by
        ext x
        rw [hiter3 x, smul_eq_mul]
      rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp3]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hmem3 : MemLp (iteratedDeriv 3 (φ : ℝ → ℝ)) 2 (volume.restrict (Ioo a b)) := by
      have hc3 : Continuous (iteratedDeriv 3 (φ : ℝ → ℝ)) :=
        φ.contDiff.continuous_iteratedDeriv 3 (by simp)
      exact hc3.continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    have hi_w : Integrable (fun x ↦ w x * iteratedDeriv 3 (φ : ℝ → ℝ) x)
        (volume.restrict (Ioo a b)) := (Lp.memLp w).integrable_mul hmem3
    have hi_uG : Integrable (fun x ↦ Wkp.value 3 uG x * iteratedDeriv 3 (φ : ℝ → ℝ) x)
        (volume.restrict (Ioo a b)) := (Lp.memLp (Wkp.value 3 uG)).integrable_mul hmem3
    have hsub_eq : (fun x ↦ (w x - Wkp.value 3 uG x) * iteratedDeriv 3 (φ : ℝ → ℝ) x) =
        (fun x ↦ w x * iteratedDeriv 3 (φ : ℝ → ℝ) x -
          Wkp.value 3 uG x * iteratedDeriv 3 (φ : ℝ → ℝ) x) := by
      ext x
      ring
    rw [hint_eq, hsub_eq, integral_sub hi_w hi_uG, hpair φ, huG_pair φ, sub_self]
  obtain ⟨c₂, hc₂⟩ := exists_c2_of_integral_deriv3_eq_zero hab hr_loc hr_ann
  have hr₂_loc : LocallyIntegrableOn (fun x ↦ r x - c₂ * x ^ 2) (Ioo a b) volume :=
    hr_loc.sub ((Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨c₁, hc₁⟩ := exists_c1_of_integral_deriv2_eq_zero hab hr₂_loc hc₂
  have hr₁_loc : LocallyIntegrableOn (fun x ↦ r x - c₂ * x ^ 2 - c₁ * x) (Ioo a b) volume :=
    hr₂_loc.sub ((Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨c₀, hc₀⟩ := hr₁_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hc₁
  let poly : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2
  have hp_contDiff : ContDiff ℝ 3 poly := by
    dsimp only [poly]
    fun_prop
  obtain ⟨uP, huP₀, -, -, huP₃⟩ := exists_intervalH3_of_contDiff hab hp_contDiff
  have hpoly3 : iteratedDeriv 3 poly = 0 := by
    have hd1 : deriv poly = fun x ↦ c₁ + 2 * c₂ * x := by
      ext x
      have h1 := (hasDerivAt_id' x).const_mul c₁
      have h2 : HasDerivAt (fun y ↦ c₂ * y ^ 2) (2 * c₂ * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul c₂ using 1
        push_cast
        ring
      simpa only [zero_add, mul_one] using
        (((hasDerivAt_const x c₀).fun_add h1).fun_add h2).deriv
    have hd2 : deriv (deriv poly) = fun _ ↦ 2 * c₂ := by
      rw [hd1]
      ext x
      simpa only [zero_add, mul_one] using
        ((hasDerivAt_const x c₁).fun_add ((hasDerivAt_id' x).const_mul (2 * c₂))).deriv
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]
    exact deriv_const x (2 * c₂)
  refine ⟨uG + uP, ?_, ?_⟩
  · apply Lp.ext
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add (Wkp.value 3 uG) (Wkp.value 3 uP), value_ae_eq_valRepH3L hab uP,
      hc₀, ae_restrict_mem measurableSet_Ioo] with x hadd hxP hrc hxI
    rw [hadd, Pi.add_apply, hxP, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI),
      huP₀ ⟨x, Ioo_subset_Icc_self hxI⟩]
    dsimp only [poly, r] at hrc ⊢
    linarith [hrc]
  · apply Lp.ext
    rw [map_add]
    filter_upwards [Lp.coeFn_add (Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) uG)
      (Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) uP), huG₃, huP₃]
      with x hadd hxG hxP
    rw [hadd, Pi.add_apply, hxG, hxP, hpoly3, Pi.zero_apply, add_zero]

end DistributionalRegularity

end IntervalSobolev

end
