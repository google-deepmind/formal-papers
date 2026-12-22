/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.HilbertRationalCorrespondence
public import PaperLib.NumberTheory.ModularForms.HilbertRationalHecke
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.NumberTheory.ModularForms.Newforms.Associated

import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization

/-!
# Rational Hilbert-to-Classical Newform Bridge and Conductor-Level Modularity

This module completes the correspondence over $\mathbb{Q}$ between parallel weight-two Hilbert
newforms and classical weight-two trivial-nebentypus newforms entirely under standard Lean axioms:

1. **Shimura Fourier integral identity**: over $\mathbb{Q}$, both Shimura's ideal Fourier
   coefficient `PaperLib.HilbertModular.fourierCoeff` at $(m)$ ($m \ge 1$) and
   `HilbertModular.fourierCoeffOne` coincide with the $q$-expansion coefficients of
   `ratToCuspForm`.
2. **Conductor and local Euler-factor bridge**: the algorithmic conductor norm of an elliptic
   curve over $\mathbb{Q}$ agrees over $\mathcal{O}_{\mathbb{Q}}$ and $\mathbb{Z}$, local and
   completed minimal-model Frobenius traces agree at every finite place, and $E.\mathrm{LFunction}$
   satisfies the Hecke prime-power recurrences at both good and bad primes.
3. **Main reduction theorem**: every strongly Hilbert modular elliptic curve over $\mathbb{Q}$
   admits a normalized weight-two trivial-nebentypus classical newform of exact level
   `Ideal.absNorm (E.algorithmicConductor ℤ)` whose Fourier coefficients equal `E.LFunction`.

## Main results

- `PaperLib.HilbertModular.fourierCoeff_rat_span_nat`: equality of Shimura's ideal Fourier
  coefficient at $(m)$ ($m \ge 1$) with `(qExpansion 1 (ratToCuspForm hn f)).coeff m`.
- `PaperLib.HilbertModular.fourierCoeffOne_rat_eq_qExpansion_coeff_one`: equality of
  `HilbertModular.fourierCoeffOne f` with `(qExpansion 1 (ratToCuspForm hn f)).coeff 1`.
- `PaperLib.HilbertModular.absNorm_algorithmicConductor_ringOfIntegers_rat`:
  `Ideal.absNorm (E.algorithmicConductor (𝓞 ℚ)) = Ideal.absNorm (E.algorithmicConductor ℤ)`.
- `PaperLib.HilbertModular.exists_newform_of_isStronglyHilbertModular_rat`: strong Hilbert
  modularity over $\mathbb{Q}$ implies conductor-level classical modularity.

## References

- G. Shimura, *The special values of the zeta functions associated with Hilbert modular forms*,
  Duke Math. J. 45 (1978), 637–679, Proposition 2.2, DOI: 10.1215/S0012-7094-78-04529-5.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, New York, 2005, Chapter 5, ISBN: 978-0-387-23229-4.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, New York, 2009, Chapter VII & Appendix C, ISBN: 978-0-387-09493-9.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm NumberField nonZeroDivisors Polynomial

namespace PaperLib.HilbertModular

private lemma rat_algebraMap_ringOfIntegers' (x : 𝓞 ℚ) :
    algebraMap (𝓞 ℚ) ℚ x = (Rat.ringOfIntegersEquiv x : ℚ) := by
  have hx : x = (Rat.ringOfIntegersEquiv x : 𝓞 ℚ) := by
    apply Rat.ringOfIntegersEquiv.injective
    simp
  conv_lhs => rw [hx]
  simp

private lemma rat_ideal_eq_span_absNorm' (I : Ideal (𝓞 ℚ)) :
    I = Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv
  have hq : (𝓞 ℚ ⧸ I) ≃+* (ℤ ⧸ I.map e.toRingHom) := Ideal.quotientEquiv I (I.map e.toRingHom) e rfl
  have hnorm : Ideal.absNorm I = Ideal.absNorm (I.map e.toRingHom) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr hq.toEquiv,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have hspanZ : I.map e.toRingHom = Ideal.span {((Ideal.absNorm (I.map e.toRingHom) : ℕ) : ℤ)} := by
    let g : ℤ := Submodule.IsPrincipal.generator (I.map e.toRingHom)
    have hg : I.map e.toRingHom = Ideal.span {g} :=
      (Submodule.IsPrincipal.span_singleton_generator (I.map e.toRingHom)).symm
    have hgnorm : Ideal.absNorm (I.map e.toRingHom) = g.natAbs := by
      rw [hg, Ideal.absNorm_span_singleton]
      simp
    rw [hgnorm, hg]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)
  have hmap : (I.map e.toRingHom).map e.symm.toRingHom = I := by
    rw [Ideal.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id (𝓞 ℚ) := by ext x; simp
    rw [hcomp, Ideal.map_id]
  conv_lhs => rw [← hmap, hspanZ, ← hnorm, Ideal.map_span, Set.image_singleton]
  simp only [RingEquiv.toRingHom_eq_coe, map_natCast]

private lemma rat_absNorm_span_nat' (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 ℚ)}) = m := by
  let e := Rat.ringOfIntegersEquiv
  have hmap : (Ideal.span {(m : 𝓞 ℚ)}).map e.toRingHom = Ideal.span {(m : ℤ)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hq : (𝓞 ℚ ⧸ Ideal.span {(m : 𝓞 ℚ)}) ≃+* (ℤ ⧸ Ideal.span {(m : ℤ)}) :=
    Ideal.quotientEquiv _ _ e hmap.symm
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr hq.toEquiv,
    ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
  simp

private lemma rat_coeIdeal_eq_spanSingleton' (I : Ideal (𝓞 ℚ)) :
    (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((Ideal.absNorm I : ℕ) : ℚ) := by
  conv_lhs => rw [rat_ideal_eq_span_absNorm' I]
  rw [FractionalIdeal.coeIdeal_span_singleton]
  simp

private lemma rat_mem_one_iff' (x : ℚ) :
    x ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ k : ℤ, x = (k : ℚ) := by
  rw [FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩
    rw [← ha, rat_algebraMap_ringOfIntegers']
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), by simp⟩

private lemma rat_mem_spanSingleton_iff (q x : ℚ) :
    x ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q ↔ ∃ k : ℤ, x = (k : ℚ) * q := by
  rw [FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩
    rw [← ha, Algebra.smul_def, rat_algebraMap_ringOfIntegers']
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), by rw [Algebra.smul_def]; simp⟩

private lemma rat_fractionalIdeal_pos_generator_unique' {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₁ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₂) :
    q₁ = q₂ := by
  have h1 : q₁ ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₂ := by
    rw [← h]; exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ q₁
  have h2 : q₂ ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₁ := by
    rw [h]; exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ q₂
  rcases (rat_mem_spanSingleton_iff q₂ q₁).mp h1 with ⟨a, ha⟩
  rcases (rat_mem_spanSingleton_iff q₁ q₂).mp h2 with ⟨b, hb⟩
  have hab : (a * b : ℤ) = 1 := by
    have hq : ((a * b : ℤ) : ℚ) * q₁ = 1 * q₁ := by
      push_cast; rw [one_mul]; conv_rhs => rw [ha, hb]
      ring
    exact_mod_cast mul_right_cancel₀ hq₁.ne' hq
  have ha_pos : (0 : ℤ) < a := by
    have : (0 : ℚ) < (a : ℚ) := by nlinarith
    exact_mod_cast this
  have hb_pos : (0 : ℤ) < b := by nlinarith
  have ha1 : a = 1 := by nlinarith
  rw [ha, ha1, Int.cast_one, one_mul]

private lemma rat_fractionalIdeal_exists_pos_generator' (𝔞 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
    (h𝔞 : 𝔞 ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞 := by
  let e := Rat.ringOfIntegersEquiv
  let g0 : ℤ := Submodule.IsPrincipal.generator (𝔞.num.map e.toRingHom)
  have hnum : 𝔞.num = Ideal.span {e.symm g0} := by
    have hmap := Submodule.IsPrincipal.span_singleton_generator (𝔞.num.map e.toRingHom)
    have h1 : (𝔞.num.map e.toRingHom).map e.symm.toRingHom = 𝔞.num := by
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id (𝓞 ℚ) := by ext x; simp
      rw [hcomp, Ideal.map_id]
    rw [← h1, ← hmap, Ideal.map_span, Set.image_singleton]
    rfl
  let d : ℚ := ((𝔞.den : 𝓞 ℚ) : ℚ)
  have hd_ne : d ≠ 0 := by
    have hden0 : (𝔞.den : 𝓞 ℚ) ≠ 0 := nonZeroDivisors.ne_zero 𝔞.den.property
    change ((𝔞.den : 𝓞 ℚ) : ℚ) ≠ 0
    exact_mod_cast hden0
  have hspan_den : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d * 𝔞 =
      (𝔞.num : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
    FractionalIdeal.den_mul_self_eq_num' (𝓞 ℚ)⁰ ℚ 𝔞
  let q₀ : ℚ := ((e.symm g0 : 𝓞 ℚ) : ℚ) / d
  have hspan_num : (𝔞.num : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((e.symm g0 : 𝓞 ℚ) : ℚ) := by
    rw [hnum, FractionalIdeal.coeIdeal_span_singleton]
  have hspan_q0 : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ = 𝔞 := by
    have hmul : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d *
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d * 𝔞 := by
      rw [← map_mul, mul_div_cancel₀ _ hd_ne, ← hspan_num, hspan_den]
    have hd_sp : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d ≠ 0 := by
      rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact mul_left_cancel₀ hd_sp hmul
  have hq0_ne : q₀ ≠ 0 := by
    intro h0; apply h𝔞; rw [← hspan_q0, h0, map_zero]
  by_cases hpos : 0 < q₀
  · exact ⟨q₀, hpos, hspan_q0⟩
  · refine ⟨-q₀, neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hq0_ne), ?_⟩
    rw [← hspan_q0]
    ext x
    rw [rat_mem_spanSingleton_iff, rat_mem_spanSingleton_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩

private lemma rat_absNorm_heightOne_eq_primesEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hq : (𝓞 ℚ ⧸ v.asIdeal) ≃+* (ℤ ⧸ v.asIdeal.map e.toRingHom) :=
    Ideal.quotientEquiv _ _ e rfl
  have h1 := Rat.HeightOneSpectrum.span_natGenerator v
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr hq.toEquiv,
    ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  rw [RingEquiv.toRingHom_eq_coe, ← h1, Ideal.absNorm_span_singleton]
  rw [Algebra.norm_self]
  exact Int.natAbs_natCast _

private lemma rat_heightOne_prime (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  rw [rat_absNorm_heightOne_eq_primesEquiv]
  exact (Rat.HeightOneSpectrum.primesEquiv v).prop

private lemma rat_ideal_dvd_iff_absNorm_dvd (I J : Ideal (𝓞 ℚ)) :
    I ∣ J ↔ Ideal.absNorm I ∣ Ideal.absNorm J := by
  conv_lhs => rw [rat_ideal_eq_span_absNorm' I, rat_ideal_eq_span_absNorm' J]
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    have hcZ := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_mul, map_natCast] at hcZ
    exact Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv c, hcZ⟩
  · rintro ⟨k, hk⟩
    exact ⟨(k : 𝓞 ℚ), by exact_mod_cast hk⟩

private lemma rat_not_dvd_iff_coprime (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (n : Ideal (𝓞 ℚ)) :
    ¬ q.asIdeal ∣ n ↔ Nat.Coprime (Ideal.absNorm q.asIdeal) (Ideal.absNorm n) := by
  rw [rat_ideal_dvd_iff_absNorm_dvd, (rat_heightOne_prime q).coprime_iff_not_dvd]

/-! ### 2. Shimura Fourier Integral Identity over `ℚ` -/

private lemma rat_differentIdeal_eq_top : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
  rw [← Ideal.absNorm_eq_one_iff, NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ),
    Rat.numberField_discr]
  rfl

private lemma rat_trace_ringOfIntegers (x : 𝓞 ℚ) :
    Algebra.trace ℤ (𝓞 ℚ) x = Rat.ringOfIntegersEquiv x := by
  have h := Algebra.trace_eq_of_equiv_equiv (RingEquiv.refl ℤ) Rat.ringOfIntegersEquiv
    (by ext r; simp) (x := x)
  simpa [Algebra.trace_self] using h

private lemma rat_qExpansion_integral_pm {N : ℕ} (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    {m : ℕ} (hm : 0 < m) (sgn : ℤ) (hsgn : sgn = (m : ℤ) ∨ sgn = -(m : ℤ)) :
    (Real.exp (2 * Real.pi) : ℂ) *
      ∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (sgn : ℂ)) *
          F (UpperHalfPlane.mk (((m : ℚ)⁻¹ : ℂ) * ((u : ℂ) * (sgn : ℂ) + Complex.I)) (by
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
            rw [Rat.cast_natCast,
              show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.add_im, Complex.I_im,
              show ((u : ℂ) * (sgn : ℂ)) = ((u * (sgn : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.ofReal_im, zero_add]
            exact mul_pos (inv_pos.mpr hm_pos) zero_lt_one)) =
      (UpperHalfPlane.qExpansion 1 F).coeff m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hq := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := F)
    one_pos h1 m (inv_pos.mpr hm_pos)
  rw [hq, Complex.ofReal_one, div_one, one_mul, ← intervalIntegral.integral_const_mul]
  rcases hsgn with rfl | rfl
  · refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hpt : UpperHalfPlane.mk (((m : ℚ)⁻¹ : ℂ) * ((u : ℂ) * ((m : ℤ) : ℂ) + Complex.I)) (by
        rw [Rat.cast_natCast,
          show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.I_im,
          show ((u : ℂ) * ((m : ℤ) : ℂ)) = ((u * (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_im, zero_add]
        exact mul_pos (inv_pos.mpr hm_pos) zero_lt_one) =
        ⟨(u : ℂ) + ((m : ℝ)⁻¹ : ℝ) * Complex.I, by simpa using inv_pos.mpr hm_pos⟩ := by
      apply UpperHalfPlane.ext
      push_cast; field_simp [hm_neC]
    rw [hpt, ← mul_assoc]
    congr 1
    rw [Function.Periodic.qParam, one_div, ← Complex.exp_natCast_mul, ← Complex.exp_neg,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hm_neC]
    ring_nf
    simp [Complex.I_sq]
    ring
  · have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (Real.exp (2 * Real.pi) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((-(m : ℤ) : ℤ) : ℂ)) *
          F (UpperHalfPlane.mk (((m : ℚ)⁻¹ : ℂ) *
              ((u : ℂ) * ((-(m : ℤ) : ℤ) : ℂ) + Complex.I)) (by
            rw [Rat.cast_natCast,
              show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.add_im, Complex.I_im,
              show ((u : ℂ) * ((-(m : ℤ) : ℤ) : ℂ)) =
                ((u * (-(m : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
              Complex.ofReal_im, zero_add]
            exact mul_pos (inv_pos.mpr hm_pos) zero_lt_one)))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hper : F (UpperHalfPlane.mk (((m : ℚ)⁻¹ : ℂ) *
        ((((1 : ℝ) - u : ℝ) : ℂ) * ((-(m : ℤ) : ℤ) : ℂ) + Complex.I)) (by
        rw [Rat.cast_natCast,
          show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.I_im,
          show ((((1 : ℝ) - u : ℝ) : ℂ) * ((-(m : ℤ) : ℤ) : ℂ)) =
            ((((1 : ℝ) - u) * (-(m : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_im, zero_add]
        exact mul_pos (inv_pos.mpr hm_pos) zero_lt_one)) =
        F ⟨(u : ℂ) + ((m : ℝ)⁻¹ : ℝ) * Complex.I, by simpa using inv_pos.mpr hm_pos⟩ := by
      have hp1 := SlashInvariantFormClass.periodic_comp_ofComplex F h1
      have harg : (((m : ℚ)⁻¹ : ℂ) *
          ((((1 : ℝ) - u : ℝ) : ℂ) * ((-(m : ℤ) : ℤ) : ℂ) + Complex.I)) + (1 : ℝ) =
          (u : ℂ) + ((m : ℝ)⁻¹ : ℝ) * Complex.I := by
        push_cast; field_simp [hm_neC]; ring
      have hval := hp1 (((m : ℚ)⁻¹ : ℂ) *
          ((((1 : ℝ) - u : ℝ) : ℂ) * ((-(m : ℤ) : ℤ) : ℂ) + Complex.I))
      dsimp only [Function.comp_apply] at hval
      rw [harg] at hval
      have him1 : 0 < (((m : ℚ)⁻¹ : ℂ) *
          ((((1 : ℝ) - u : ℝ) : ℂ) * ((-(m : ℤ) : ℤ) : ℂ) + Complex.I)).im := by
        rw [Rat.cast_natCast,
          show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.I_im,
          show ((((1 : ℝ) - u : ℝ) : ℂ) * ((-(m : ℤ) : ℤ) : ℂ)) =
            ((((1 : ℝ) - u) * (-(m : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_im, zero_add]
        exact mul_pos (inv_pos.mpr hm_pos) zero_lt_one
      have him2 : 0 < ((u : ℂ) + ((m : ℝ)⁻¹ : ℝ) * Complex.I).im := by
        simpa using inv_pos.mpr hm_pos
      have hof1 : UpperHalfPlane.ofComplex (((m : ℚ)⁻¹ : ℂ) *
          ((((1 : ℝ) - u : ℝ) : ℂ) * ((-(m : ℤ) : ℤ) : ℂ) + Complex.I)) =
          UpperHalfPlane.mk _ him1 :=
        UpperHalfPlane.ofComplex_apply_of_im_pos him1
      have hof2 : UpperHalfPlane.ofComplex ((u : ℂ) + ((m : ℝ)⁻¹ : ℝ) * Complex.I) =
          ⟨(u : ℂ) + ((m : ℝ)⁻¹ : ℝ) * Complex.I, him2⟩ :=
        UpperHalfPlane.ofComplex_apply_of_im_pos him2
      rw [hof1, hof2] at hval
      exact hval.symm
    rw [hper, ← mul_assoc]
    congr 1
    rw [Function.Periodic.qParam, one_div, ← Complex.exp_natCast_mul, ← Complex.exp_neg,
      Complex.ofReal_exp, ← Complex.exp_add]
    have h2pi : Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ))) = 1 := by
      rw [Complex.exp_neg, mul_comm (2 * Real.pi * Complex.I : ℂ), Complex.exp_natCast_mul,
        Complex.exp_two_pi_mul_I, one_pow, inv_one]
    rw [← one_mul (Complex.exp _), ← h2pi, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hm_neC]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- **Shimura Fourier integral identity over `ℚ`**: for any nonzero level `n ⊆ 𝓞 ℚ`, any Hilbert
cusp form `f : WeightTwoCuspForm ℚ n`, and any positive integer `m`, Shimura's ideal Fourier
coefficient at `Ideal.span {(m : 𝓞 ℚ)}` equals the `m`-th classical `q`-expansion coefficient of
`ratToCuspForm hn f`. -/
theorem fourierCoeff_rat_span_nat {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n) {m : ℕ} (hm : 0 < m) :
    fourierCoeff (Ideal.span {(m : 𝓞 ℚ)})
        (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hm.ne') f =
      (UpperHalfPlane.qExpansion 1 (ratToCuspForm hn f)).coeff m := by
  let I : Ideal (𝓞 ℚ) := Ideal.span {(m : 𝓞 ℚ)}
  have hI : I ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hm.ne'
  rw [congrFun (fourierCoeff_def I hI) f]
  have hnormI : Ideal.absNorm I = m := rat_absNorm_span_nat' m
  have hdiscr : (NumberField.discr ℚ).natAbs = 1 := by rw [Rat.numberField_discr]; rfl
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  rw [hnormI, hdiscr, hrank]
  simp only [Nat.cast_one, inv_one, mul_one]
  have hfrac : (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ *
      (differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((m : ℚ)⁻¹) := by
    rw [rat_differentIdeal_eq_top, FractionalIdeal.coeIdeal_top, mul_one,
      rat_coeIdeal_eq_spanSingleton', hnormI, map_inv₀]
  have hI_lin : I ≃ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ (Rat.ringOfIntegersEquiv x.val) / (m : ℤ)
      map_add' := fun x y ↦ by
        have hx : ((m : ℤ) : ℤ) ∣ Rat.ringOfIntegersEquiv x.val := by
          rcases Ideal.mem_span_singleton.mp x.property with ⟨c, hc⟩
          exact ⟨Rat.ringOfIntegersEquiv c, by simpa using congrArg Rat.ringOfIntegersEquiv hc⟩
        have hy : ((m : ℤ) : ℤ) ∣ Rat.ringOfIntegersEquiv y.val := by
          rcases Ideal.mem_span_singleton.mp y.property with ⟨c, hc⟩
          exact ⟨Rat.ringOfIntegersEquiv c, by simpa using congrArg Rat.ringOfIntegersEquiv hc⟩
        simp only [Submodule.coe_add, map_add]
        exact Int.add_ediv_of_dvd_left hx
      map_smul' := fun r x ↦ by
        have hx : ((m : ℤ) : ℤ) ∣ Rat.ringOfIntegersEquiv x.val := by
          rcases Ideal.mem_span_singleton.mp x.property with ⟨c, hc⟩
          exact ⟨Rat.ringOfIntegersEquiv c, by simpa using congrArg Rat.ringOfIntegersEquiv hc⟩
        change Rat.ringOfIntegersEquiv (r • x.val) / (m : ℤ) =
          r * (Rat.ringOfIntegersEquiv x.val / (m : ℤ))
        rw [zsmul_eq_mul, map_mul, map_intCast]
        exact Int.mul_ediv_assoc r hx
      invFun := fun k ↦ ⟨(k : 𝓞 ℚ) * (m : 𝓞 ℚ),
        Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 ℚ), mul_comm _ _⟩⟩
      left_inv := fun x ↦ by
        have hx : ((m : ℤ) : ℤ) ∣ Rat.ringOfIntegersEquiv x.val := by
          rcases Ideal.mem_span_singleton.mp x.property with ⟨c, hc⟩
          exact ⟨Rat.ringOfIntegersEquiv c, by simpa using congrArg Rat.ringOfIntegersEquiv hc⟩
        apply Subtype.ext
        apply Rat.ringOfIntegersEquiv.injective
        simp only [map_mul, map_intCast, map_natCast]
        exact Int.ediv_mul_cancel hx
      right_inv := fun k ↦ by
        simp only [map_mul, map_intCast, map_natCast]
        exact Int.mul_ediv_cancel k (Int.natCast_ne_zero.mpr hm.ne') }
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = 1 := by
    have h1 := Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := I)
    rw [hI_lin.finrank_eq, Module.finrank_self] at h1
    exact h1.symm
  have huniq : Nonempty (Unique (Module.Free.ChooseBasisIndex ℤ I)) :=
    (Fintype.card_eq_one_iff_nonempty_unique).mp hcard
  obtain ⟨hU⟩ := huniq
  let j₀ : Module.Free.ChooseBasisIndex ℤ I := hU.default
  let b₀ : ℤ := Rat.ringOfIntegersEquiv ((Module.Free.chooseBasis ℤ I j₀ : I) : 𝓞 ℚ)
  have hb₀_pm : b₀ = (m : ℤ) ∨ b₀ = -(m : ℤ) := by
    have h1 : (m : ℤ) ∣ b₀ := by
      rcases Ideal.mem_span_singleton.mp (Module.Free.chooseBasis ℤ I j₀).property with ⟨c, hc⟩
      exact ⟨Rat.ringOfIntegersEquiv c, by simpa [b₀] using congrArg Rat.ringOfIntegersEquiv hc⟩
    have h2 : b₀ ∣ (m : ℤ) := by
      have hm_mem : ((m : 𝓞 ℚ)) ∈ I := Ideal.subset_span (Set.mem_singleton _)
      let r : ℤ := (Module.Free.chooseBasis ℤ I).repr ⟨(m : 𝓞 ℚ), hm_mem⟩ j₀
      have hrepr := (Module.Free.chooseBasis ℤ I).sum_repr ⟨(m : 𝓞 ℚ), hm_mem⟩
      rw [Fintype.sum_unique] at hrepr
      have hval := congrArg (fun x : I ↦ Rat.ringOfIntegersEquiv x.val) hrepr
      change Rat.ringOfIntegersEquiv (r • (Module.Free.chooseBasis ℤ I j₀ : I).val) =
        Rat.ringOfIntegersEquiv (m : 𝓞 ℚ) at hval
      rw [zsmul_eq_mul, map_mul, map_intCast, map_natCast] at hval
      exact ⟨r, by simpa [b₀, mul_comm] using hval.symm⟩
    rcases Int.associated_iff.mp (associated_of_dvd_dvd h2 h1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hvol := MeasureTheory.volume_preserving_funUnique (Module.Free.ChooseBasisIndex ℤ I) ℝ
  have hpre : (MeasurableEquiv.funUnique (Module.Free.ChooseBasisIndex ℤ I) ℝ) ⁻¹'
      Set.Icc (0 : ℝ) 1 =
      Set.pi Set.univ (fun _ : Module.Free.ChooseBasisIndex ℤ I ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_univ_pi]
    exact ⟨fun hx j ↦ by rwa [hU.uniq j], fun hx ↦ hx j₀⟩
  have hm_posQ : (0 : ℚ) < (m : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  have hint_eq :
      ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ I ↦ Set.Icc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j, (x j : ℂ) *
            (Algebra.trace ℤ (𝓞 ℚ) ((Module.Free.chooseBasis ℤ I j : I) : 𝓞 ℚ) : ℂ)) *
        f.toFun ⟨(I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ *
            (differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ),
          mul_ne_zero (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hI))
            (FractionalIdeal.coeIdeal_ne_zero.mpr
              (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 ℚ)))⟩
          (fun σ ↦ UpperHalfPlane.mk
            ((∑ j, (x j : ℂ) *
              ((σ (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)) + Complex.I)
            (by
              have him : (∑ j : Module.Free.ChooseBasisIndex ℤ I,
                  (x j : ℂ) *
                    ((σ (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)).im =
                  0 := by
                rw [Complex.im_sum]
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                rw [← Complex.ofReal_mul, Complex.ofReal_im]
              rw [Complex.add_im, him, Complex.I_im, zero_add]
              exact zero_lt_one)) =
      ((m : ℂ)⁻¹) * ∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (b₀ : ℂ)) *
          ratToCuspForm hn f
            (UpperHalfPlane.mk (((m : ℚ)⁻¹ : ℂ) * ((u : ℂ) * (b₀ : ℂ) + Complex.I)) (by
              have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
              rw [Rat.cast_natCast,
                show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                Complex.add_im, Complex.I_im,
                show ((u : ℂ) * (b₀ : ℂ)) = ((u * (b₀ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.ofReal_im, zero_add]
              exact mul_pos (inv_pos.mpr hm_pos) zero_lt_one)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← hpre, ← hvol.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Module.Free.ChooseBasisIndex ℤ I) ℝ).measurableEmbedding,
      ← MeasureTheory.integral_const_mul]
    congr 1
    · congr 1
      have hmeas_eq : ∀ (i1 i2 : Fintype (Module.Free.ChooseBasisIndex ℤ I)),
          @MeasureTheory.Measure.pi (Module.Free.ChooseBasisIndex ℤ I) (fun _ ↦ ℝ)
            i1 (fun _ ↦ (inferInstance : MeasurableSpace ℝ)) (fun _ ↦ MeasureTheory.volume) =
          @MeasureTheory.Measure.pi (Module.Free.ChooseBasisIndex ℤ I) (fun _ ↦ ℝ)
            i2 (fun _ ↦ (inferInstance : MeasurableSpace ℝ)) (fun _ ↦ MeasureTheory.volume) :=
        fun i1 i2 ↦ by rw [Subsingleton.elim i1 i2]
      exact hmeas_eq _ _
    · funext x
      have htr : ∑ j : Module.Free.ChooseBasisIndex ℤ I,
          (x j : ℂ) * (Algebra.trace ℤ (𝓞 ℚ) ((Module.Free.chooseBasis ℤ I j : I) : 𝓞 ℚ) : ℂ) =
          (x j₀ : ℂ) * (b₀ : ℂ) := by
        rw [Fintype.sum_unique, rat_trace_ringOfIntegers]
      have hsum_z : ∑ j : Module.Free.ChooseBasisIndex ℤ I,
          (x j : ℂ) * (((Rat.castHom ℝ)
            (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 ℚ) : ℚ) : ℝ) : ℂ) =
          (x j₀ : ℂ) * (b₀ : ℂ) := by
        rw [Fintype.sum_unique]
        have hb : (((Module.Free.chooseBasis ℤ I j₀ : I) : 𝓞 ℚ) : ℚ) = (b₀ : ℚ) :=
          rat_algebraMap_ringOfIntegers' _
        change (x j₀ : ℂ) * (((Rat.castHom ℝ)
            (((Module.Free.chooseBasis ℤ I j₀ : I) : 𝓞 ℚ) : ℚ) : ℝ) : ℂ) = _
        rw [hb]; simp
      rw [htr, rat_toFun_eq_pos_gen_mul f _ hm_posQ hfrac.symm, ← ratToCuspForm_apply hn f]
      simp only [MeasurableEquiv.funUnique_apply]
      rw [mul_left_comm]
      congr 1
      · rw [Rat.cast_inv, Rat.cast_natCast]
      · congr 1
        · congr 1; ring
        · congr 1
          apply UpperHalfPlane.ext
          simp only [Rat.cast_inv, Rat.cast_natCast, hsum_z]
          rfl
  rw [hint_eq]
  have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mul_assoc, ← mul_assoc (Real.exp (2 * Real.pi) : ℂ), mul_comm (Real.exp (2 * Real.pi) : ℂ),
    ← mul_assoc, ← mul_assoc (m : ℂ), mul_inv_cancel₀ hm_neC, one_mul]
  exact rat_qExpansion_integral_pm (ratToCuspForm hn f) hm b₀ hb₀_pm

/-- **Normalization bridge over `ℚ`**: `HilbertModular.fourierCoeffOne f` equals the first
classical `q`-expansion coefficient `(qExpansion 1 (ratToCuspForm hn f)).coeff 1`. -/
theorem fourierCoeffOne_rat_eq_qExpansion_coeff_one {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n) :
    _root_.HilbertModular.fourierCoeffOne f =
      (UpperHalfPlane.qExpansion 1 (ratToCuspForm hn f)).coeff 1 := by
  rw [_root_.HilbertModular.fourierCoeffOne_apply]
  have hdiscr : (NumberField.discr ℚ).natAbs = 1 := by rw [Rat.numberField_discr]; rfl
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  rw [hdiscr, hrank]
  simp only [Nat.cast_one, inv_one, one_mul, mul_one]
  have hfrac : (differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (1 : ℚ) := by
    rw [rat_differentIdeal_eq_top, FractionalIdeal.coeIdeal_top, map_one]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) = 1 := by
    have h1 := Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := 𝓞 ℚ)
    have hlin : (𝓞 ℚ) ≃ₗ[ℤ] ℤ := Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv
    rw [hlin.finrank_eq, Module.finrank_self] at h1
    exact h1.symm
  obtain ⟨hU⟩ := (Fintype.card_eq_one_iff_nonempty_unique).mp hcard
  let j₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) := hU.default
  let b₀ : ℤ := Rat.ringOfIntegersEquiv (NumberField.RingOfIntegers.basis ℚ j₀)
  have hb₀_pm : b₀ = (1 : ℤ) ∨ b₀ = -(1 : ℤ) := by
    have h2 : b₀ ∣ 1 := by
      let r : ℤ := (NumberField.RingOfIntegers.basis ℚ).repr 1 j₀
      have hrepr := (NumberField.RingOfIntegers.basis ℚ).sum_repr 1
      rw [Fintype.sum_unique] at hrepr
      have hval := congrArg Rat.ringOfIntegersEquiv hrepr
      simp only [zsmul_eq_mul, map_mul, map_intCast, map_one] at hval
      exact ⟨r, by simpa [b₀, mul_comm] using hval.symm⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one h2)
  have hvol := MeasureTheory.volume_preserving_funUnique (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) ℝ
  have hpre : (MeasurableEquiv.funUnique (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) ℝ) ⁻¹'
      Set.Icc (0 : ℝ) 1 =
      Set.pi Set.univ (fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_univ_pi]
    exact ⟨fun hx j ↦ by rwa [hU.uniq j], fun hx ↦ hx j₀⟩
  have hint_eq :
      ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) ↦ Set.Icc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j, (x j : ℂ) *
            (Algebra.trace ℤ (𝓞 ℚ) (NumberField.RingOfIntegers.basis ℚ j) : ℂ)) *
        f.toFun ⟨(differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ),
          FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 ℚ))⟩
          (fun σ ↦ UpperHalfPlane.ofComplex
            ((∑ j, (x j : ℂ) *
              ((σ ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)) +
              Complex.I)) =
      ∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (b₀ : ℂ)) *
          ratToCuspForm hn f
            (UpperHalfPlane.mk (((1 : ℚ)⁻¹ : ℂ) * ((u : ℂ) * (b₀ : ℂ) + Complex.I)) (by
              rw [Rat.cast_one, inv_one, one_mul, Complex.add_im, Complex.I_im,
                show ((u : ℂ) * (b₀ : ℂ)) = ((u * (b₀ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.ofReal_im, zero_add]
              exact zero_lt_one)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← hpre, ← hvol.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) ℝ).measurableEmbedding]
    congr 1
    · congr 1
      have hmeas_eq : ∀ (i1 i2 : Fintype (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ))),
          @MeasureTheory.Measure.pi (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) (fun _ ↦ ℝ)
            i1 (fun _ ↦ (inferInstance : MeasurableSpace ℝ)) (fun _ ↦ MeasureTheory.volume) =
          @MeasureTheory.Measure.pi (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) (fun _ ↦ ℝ)
            i2 (fun _ ↦ (inferInstance : MeasurableSpace ℝ)) (fun _ ↦ MeasureTheory.volume) :=
        fun i1 i2 ↦ by rw [Subsingleton.elim i1 i2]
      exact hmeas_eq _ _
    · funext x
      have htr : ∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ),
          (x j : ℂ) * (Algebra.trace ℤ (𝓞 ℚ) (NumberField.RingOfIntegers.basis ℚ j) : ℂ) =
          (x j₀ : ℂ) * (b₀ : ℂ) := by
        rw [Fintype.sum_unique, rat_trace_ringOfIntegers]
      have hsum_z : ∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ),
          (x j : ℂ) *
            (((Rat.castHom ℝ) ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ) =
          (x j₀ : ℂ) * (b₀ : ℂ) := by
        rw [Fintype.sum_unique]
        have hb : ((NumberField.RingOfIntegers.basis ℚ j₀ : 𝓞 ℚ) : ℚ) = (b₀ : ℚ) :=
          rat_algebraMap_ringOfIntegers' (NumberField.RingOfIntegers.basis ℚ j₀)
        change (x j₀ : ℂ) * (((Rat.castHom ℝ)
            ((NumberField.RingOfIntegers.basis ℚ j₀ : 𝓞 ℚ) : ℚ) : ℝ) : ℂ) = _
        rw [hb]; simp
      rw [htr, rat_toFun_eq_pos_gen_mul f _ one_pos hfrac.symm, ← ratToCuspForm_apply hn f]
      simp only [MeasurableEquiv.funUnique_apply, Rat.cast_one, one_mul]
      congr 1
      · congr 1; ring
      · congr 1
        apply UpperHalfPlane.ext
        have him : 0 < ((∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ),
            (x j : ℂ) * (((Rat.castHom ℝ)
              ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)) + Complex.I).im := by
          rw [hsum_z, Complex.add_im, Complex.I_im,
            show ((x j₀ : ℂ) * (b₀ : ℂ)) = ((x j₀ * (b₀ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_im, zero_add]
          exact zero_lt_one
        simp only [UpperHalfPlane.coe_mk, UpperHalfPlane.ofComplex_apply_of_im_pos him]
        rw [hsum_z, inv_one, one_mul]
  rw [hint_eq]
  exact rat_qExpansion_integral_pm (ratToCuspForm hn f) one_pos b₀ hb₀_pm

/-! ### 3. Conductor Norm Equality and Local Euler-Factor Recurrence over `ℚ` -/

private noncomputable def ratHeightOneEquivInt :
    IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ≃ IsDedekindDomain.HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).trans
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm

private lemma ratHeightOneEquivInt_asIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    (ratHeightOneEquivInt v).asIdeal = v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := by
  have hv : v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : 𝓞 ℚ)} := by
    rw [rat_ideal_eq_span_absNorm' v.asIdeal, rat_absNorm_heightOne_eq_primesEquiv v]
  have hw : (ratHeightOneEquivInt v).asIdeal =
      Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)} := by
    have h1 := Rat.HeightOneSpectrum.span_natGenerator (ratHeightOneEquivInt v)
    have hgen : Rat.HeightOneSpectrum.natGenerator (ratHeightOneEquivInt v) =
        (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
      have h := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply
        (Rat.HeightOneSpectrum.primesEquiv v)
      exact congrArg Subtype.val h
    rw [hgen] at h1
    have hid : (Rat.IsIntegralClosure.intEquiv ℤ : ℤ ≃+* ℤ) = RingEquiv.refl ℤ := by
      ext x; exact map_intCast _ x
    rw [hid] at h1
    change Ideal.span _ = (ratHeightOneEquivInt v).asIdeal.map (RingHom.id ℤ) at h1
    rw [Ideal.map_id] at h1
    exact h1.symm
  rw [hv, hw, Ideal.map_span, Set.image_singleton]
  simp

private lemma rat_algorithmicOggExponent_eq (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) =
      E.algorithmicOggExponent (Localization.AtPrime (ratHeightOneEquivInt v).asIdeal) := by
  let w := ratHeightOneEquivInt v
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hmap : v.asIdeal.map e.toRingHom = w.asIdeal := (ratHeightOneEquivInt_asIdeal v).symm
  have hprime_comap :
      v.asIdeal.primeCompl ≤ Submonoid.comap e.toRingHom w.asIdeal.primeCompl := by
    intro a ha hmem
    apply ha
    rw [← hmap] at hmem
    have hbi := Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := v.asIdeal)
    rw [← hbi]
    exact hmem
  have hprime_comap_inv :
      w.asIdeal.primeCompl ≤ Submonoid.comap e.symm.toRingHom v.asIdeal.primeCompl := by
    intro a ha hmem
    apply ha
    rw [← hmap, ← e.apply_symm_apply a]
    exact Ideal.mem_map_of_mem e.toRingHom hmem
  let f1 : Localization.AtPrime v.asIdeal →+* Localization.AtPrime w.asIdeal :=
    IsLocalization.map _ e.toRingHom hprime_comap
  let f2 : Localization.AtPrime w.asIdeal →+* Localization.AtPrime v.asIdeal :=
    IsLocalization.map _ e.symm.toRingHom hprime_comap_inv
  have hf12 : f2.comp f1 = RingHom.id _ := by
    apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, IsLocalization.map_eq,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  have hf21 : f1.comp f2 = RingHom.id _ := by
    apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2, IsLocalization.map_eq,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  let eLoc : Localization.AtPrime v.asIdeal ≃+* Localization.AtPrime w.asIdeal :=
    { f1 with
      invFun := f2
      left_inv := fun x ↦ RingHom.congr_fun hf12 x
      right_inv := fun x ↦ RingHom.congr_fun hf21 x }
  have halg_compat :
      (algebraMap (Localization.AtPrime w.asIdeal) ℚ).comp eLoc.toRingHom =
        algebraMap (Localization.AtPrime v.asIdeal) ℚ := by
    apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
    ext a
    simp only [RingHom.comp_apply]
    change (algebraMap (Localization.AtPrime w.asIdeal) ℚ)
        (f1 (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) a)) =
      (algebraMap (Localization.AtPrime v.asIdeal) ℚ)
        (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) a)
    dsimp only [f1]
    rw [IsLocalization.map_eq,
      ← IsScalarTower.algebraMap_apply ℤ (Localization.AtPrime w.asIdeal) ℚ,
      ← IsScalarTower.algebraMap_apply (𝓞 ℚ) (Localization.AtPrime v.asIdeal) ℚ]
    exact (rat_algebraMap_ringOfIntegers' a).symm
  obtain ⟨W', D, ϖ, hmin_v, hD, hϖ, hterm⟩ :=
    E.exists_isTateTerminal_reductionSymbol (Localization.AtPrime v.asIdeal)
  have hD' : D • E = (W'.map eLoc.toRingHom).baseChange ℚ := by
    rw [hD, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map, halg_compat]
  have hϖ' : Irreducible (eLoc ϖ) := (MulEquiv.irreducible_iff eLoc.toMulEquiv).mpr hϖ
  have hdvd_iff : ∀ (n : ℕ) (x : Localization.AtPrime v.asIdeal),
      eLoc.toRingHom ϖ ^ n ∣ eLoc.toRingHom x ↔ ϖ ^ n ∣ x := by
    intro n x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨eLoc.symm y, eLoc.injective ?_⟩
      simpa [map_mul, map_pow] using hy
    · rintro ⟨y, hy⟩
      exact ⟨eLoc y, by simpa [map_mul, map_pow] using congrArg eLoc hy⟩
  have hterm' : (W'.map eLoc.toRingHom).IsTateTerminal (eLoc ϖ)
      (E.reductionSymbol (Localization.AtPrime v.asIdeal)) :=
    (WeierstrassCurve.isTateTerminal_map_iff eLoc.toRingHom hdvd_iff
      (W := W') (s := E.reductionSymbol (Localization.AtPrime v.asIdeal))).mpr hterm
  have hsym : E.reductionSymbol (Localization.AtPrime w.asIdeal) =
      E.reductionSymbol (Localization.AtPrime v.asIdeal) :=
    WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal D hD' hϖ' hterm'
  have hval_eq :
      E.localMinimalDiscriminantValuation (Localization.AtPrime w.asIdeal) =
        E.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal) := by
    have hne : W'.Δ ≠ 0 := fun h0 ↦
      (D • E).isUnit_Δ.ne_zero (by rw [hD, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_Δ, h0, map_zero])
    have hne' : (W'.map eLoc.toRingHom).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact fun h0 ↦ hne (eLoc.injective (h0.trans (map_zero eLoc).symm))
    have _ : WeierstrassCurve.IsMinimal (Localization.AtPrime w.asIdeal)
        ((W'.map eLoc.toRingHom).baseChange ℚ) := by
      have _ : (W'.baseChange ℚ).IsElliptic := hD ▸ inferInstance
      have _ : ((W'.map eLoc.toRingHom).baseChange ℚ).IsElliptic := hD' ▸ inferInstance
      rw [WeierstrassCurve.isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆ hϖ' _ hne']
      intro C ⟨h1, h2, h3, h4, h6⟩
      have hmv := (WeierstrassCurve.isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆
        hϖ W' hne).mp hmin_v
      refine hmv (C.map eLoc.symm.toRingHom) ?_
      have hmapC : (C.map eLoc.symm.toRingHom • W').map eLoc.toRingHom =
          C • (W'.map eLoc.toRingHom) := by
        rw [← WeierstrassCurve.map_variableChange]
        congr 1
        ext <;> exact RingHom.congr_fun hf21 _
      have hconv : ∀ (k : ℕ) (x : Localization.AtPrime v.asIdeal),
          eLoc.toRingHom ϖ ^ k ∣ eLoc.toRingHom x → ϖ ^ k ∣ x := fun k x h ↦ (hdvd_iff k x).mp h
      refine ⟨?_, hconv 2 _ ?_, hconv 3 _ ?_, hconv 4 _ ?_, hconv 6 _ ?_⟩
      · have h1' : eLoc.toRingHom ϖ ^ 1 ∣
            eLoc.toRingHom ((C.map eLoc.symm.toRingHom • W').a₁) := by
          rw [pow_one, ← WeierstrassCurve.map_a₁, hmapC]; exact h1
        simpa only [pow_one] using hconv 1 _ h1'
      · rw [← WeierstrassCurve.map_a₂, hmapC]; exact h2
      · rw [← WeierstrassCurve.map_a₃, hmapC]; exact h3
      · rw [← WeierstrassCurve.map_a₄, hmapC]; exact h4
      · rw [← WeierstrassCurve.map_a₆, hmapC]; exact h6
    have hv1 := E.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
      (Localization.AtPrime v.asIdeal) D hD
    have hv2 := E.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
      (Localization.AtPrime w.asIdeal) D hD'
    have hadd_eq : IsDiscreteValuationRing.addVal (Localization.AtPrime w.asIdeal)
          (W'.map eLoc.toRingHom).Δ =
        IsDiscreteValuationRing.addVal (Localization.AtPrime v.asIdeal) W'.Δ := by
      rw [WeierstrassCurve.map_Δ]
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
      let u' : (Localization.AtPrime w.asIdeal)ˣ := Units.map eLoc.toMonoidHom u
      have hu' : eLoc W'.Δ = (u' : Localization.AtPrime w.asIdeal) * (eLoc ϖ) ^ k := by
        rw [hu, map_mul, map_pow]; rfl
      change IsDiscreteValuationRing.addVal (Localization.AtPrime w.asIdeal) (eLoc W'.Δ) = _
      rw [hu', hu, IsDiscreteValuationRing.addVal_def' u' hϖ',
        IsDiscreteValuationRing.addVal_def' u hϖ]
    exact_mod_cast (hv2.trans (hadd_eq.trans hv1.symm))
  have h1 := E.natCast_algorithmicOggExponent (R := Localization.AtPrime v.asIdeal)
  have h2 := E.natCast_algorithmicOggExponent (R := Localization.AtPrime w.asIdeal)
  rw [hsym, hval_eq, ← h1] at h2
  exact_mod_cast h2.symm

/-- **Conductor norm agreement over `𝓞 ℚ` and `ℤ`**: the absolute norm of the algorithmic
conductor of any elliptic curve over `ℚ` computed over `𝓞 ℚ` equals its absolute norm computed
over `ℤ`. -/
theorem absNorm_algorithmicConductor_ringOfIntegers_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Ideal.absNorm (E.algorithmicConductor (𝓞 ℚ)) = Ideal.absNorm (E.algorithmicConductor ℤ) := by
  rw [WeierstrassCurve.algorithmicConductor_def, WeierstrassCurve.algorithmicConductor_def,
    map_finprod _ (E.hasFiniteMulSupport_pow_algorithmicOggExponent (𝓞 ℚ)),
    map_finprod _ (E.hasFiniteMulSupport_pow_algorithmicOggExponent ℤ)]
  rw [← finprod_comp_equiv ratHeightOneEquivInt]
  refine finprod_congr fun v ↦ ?_
  rw [map_pow, map_pow, rat_algorithmicOggExponent_eq E v]
  congr 1
  rw [ratHeightOneEquivInt_asIdeal v]
  let e := Rat.ringOfIntegersEquiv
  have hq : (𝓞 ℚ ⧸ v.asIdeal) ≃+* (ℤ ⧸ v.asIdeal.map e.toRingHom) :=
    Ideal.quotientEquiv _ _ e rfl
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr hq.toEquiv,
    ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

private lemma rat_frobeniusTrace_and_good_localization_eq_completion
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let R := Localization.AtPrime v.asIdeal
    let S := v.adicCompletionIntegers ℚ
    (((E.baseChange (v.adicCompletion ℚ)).minimal S).HasGoodReduction S ↔
      (E.minimal R).HasGoodReduction R) ∧
    (((E.baseChange (v.adicCompletion ℚ)).minimal S).reduction S).frobeniusTrace =
      ((E.minimal R).reduction R).frobeniusTrace := by
  intro R S
  let _ : Algebra R S := (v.localizationToCompletionIntegers (K := ℚ)).toAlgebra
  have halg : (v.instAlgebraAdicCompletion (K := ℚ)) = DivisionRing.toRatAlgebra :=
    Subsingleton.elim _ _
  have hRS : (algebraMap S (v.adicCompletion ℚ)).comp (algebraMap R S) =
      (algebraMap ℚ (v.adicCompletion ℚ)).comp (algebraMap R ℚ) := by
    have h0 := v.algebraMap_comp_localizationToCompletionIntegers (K := ℚ)
    convert h0 using 2
    exact congrArg (fun inst : Algebra ℚ (v.adicCompletion ℚ) ↦ @algebraMap ℚ _ _ _ inst) halg.symm
  have _ : IsLocalHom (algebraMap R S) := ⟨fun x hx ↦ by
    by_contra hnot
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hmem : x ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal x).mpr hnot
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    have hmem' : algebraMap R S ϖ ∣ algebraMap R S x :=
      (v.localizationToCompletionIntegers_dvd_iff (K := ℚ)).mpr hmem
    have hϖ' : Irreducible (algebraMap R S ϖ) :=
      (v.irreducible_localizationToCompletionIntegers_iff (K := ℚ)).mpr hϖ
    exact hϖ'.not_isUnit (isUnit_of_dvd_unit hmem' hx)⟩
  let W₁ := E.minimal R
  have hW₁_minS : WeierstrassCurve.IsMinimal S (W₁.baseChange (v.adicCompletion ℚ)) := by
    have h0 := @WeierstrassCurve.isMinimal_adicCompletionIntegers_baseChange (𝓞 ℚ) _ _ ℚ _ _ _ v
      W₁ inferInstance
    convert h0
    exact halg.symm
  obtain ⟨C₁, hC₁⟩ := E.exists_smul_eq_minimal R
  obtain ⟨C₂, hC₂⟩ := (E.baseChange (v.adicCompletion ℚ)).exists_smul_eq_minimal S
  let D : WeierstrassCurve.VariableChange (v.adicCompletion ℚ) :=
    C₂ * (C₁.map (algebraMap ℚ (v.adicCompletion ℚ)))⁻¹
  have hD : D • (W₁.baseChange (v.adicCompletion ℚ)) =
      (E.baseChange (v.adicCompletion ℚ)).minimal S := by
    change D • ((E.minimal R).baseChange (v.adicCompletion ℚ)) = _
    rw [← hC₁, WeierstrassCurve.baseChange, ← WeierstrassCurve.map_variableChange,
      mul_smul, inv_smul_smul]
    exact hC₂
  have hgood_iff : ((E.baseChange (v.adicCompletion ℚ)).minimal S).HasGoodReduction S ↔
      (E.minimal R).HasGoodReduction R := by
    have h1 : ((E.baseChange (v.adicCompletion ℚ)).minimal S).HasGoodReduction S ↔
        (W₁.baseChange (v.adicCompletion ℚ)).HasGoodReduction S := by
      have hval := WeierstrassCurve.valuation_Δ_eq_of_isMinimal_smul S D hD
      exact ⟨fun h ↦ ⟨hval.symm.trans h.goodReduction⟩, fun h ↦ ⟨hval.trans h.goodReduction⟩⟩
    exact h1.trans (WeierstrassCurve.hasGoodReduction_baseChange_iff R S hRS W₁)
  refine ⟨hgood_iff, ?_⟩
  have eR : IsLocalRing.ResidueField R ≃+* (𝓞 ℚ ⧸ v.asIdeal) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R).symm.toRingEquiv
  have hcardR : Nat.card (IsLocalRing.ResidueField R) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
    rw [Nat.card_congr eR.toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      rat_absNorm_heightOne_eq_primesEquiv v]
  have e2 : IsLocalRing.ResidueField S ≃+* ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
    (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField
  have hcardS : Nat.card (IsLocalRing.ResidueField S) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
    rw [Nat.card_congr e2.toEquiv, Nat.card_zmod]
  have hfinS : Finite (IsLocalRing.ResidueField S) :=
    Finite.of_equiv (ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) e2.symm.toEquiv
  have hfinR : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero
      (by rw [hcardR]; exact (Rat.HeightOneSpectrum.primesEquiv v).prop.ne_zero)
  have htr_D : (((E.baseChange (v.adicCompletion ℚ)).minimal S).reduction S).frobeniusTrace =
      ((W₁.baseChange (v.adicCompletion ℚ)).reduction S).frobeniusTrace := by
    obtain ⟨C_red, hC_red⟩ :=
      WeierstrassCurve.exists_smul_reduction_eq_of_isMinimal_smul S D hD
    rw [← hC_red, WeierstrassCurve.variableChange_frobeniusTrace]
  rw [htr_D, WeierstrassCurve.reduction_baseChange R S hRS W₁]
  have hbij : Function.Bijective
      (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)) := by
    have hinj := RingHom.injective
      (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S))
    exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardR.trans hcardS.symm⟩
  let eRes : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
    RingEquiv.ofBijective _ hbij
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.frobeniusTrace_def,
    Nat.card_congr eRes.toEquiv, WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def]
  congr 1
  have heq_iff : ∀ x y : IsLocalRing.ResidueField R,
      ((W₁.reduction R).baseChange (IsLocalRing.ResidueField S)).toAffine.Equation
          (eRes x) (eRes y) ↔
        (W₁.reduction R).toAffine.Equation x y := fun x y ↦
    (W₁.reduction R).toAffine.map_equation
      (f := algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)) hbij.1 x y
  let hsol : {p : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
      (W₁.reduction R).toAffine.Equation p.1 p.2} ≃
      {p : IsLocalRing.ResidueField S × IsLocalRing.ResidueField S //
        ((W₁.reduction R).baseChange (IsLocalRing.ResidueField S)).toAffine.Equation p.1 p.2} :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨(eRes p.1, eRes p.2), (heq_iff p.1 p.2).mpr hp⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨(eRes.symm p.1, eRes.symm p.2),
        (heq_iff _ _).mp (by simpa using hp)⟩
      left_inv := fun ⟨p, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨p, _⟩ ↦ by ext <;> simp }
  exact_mod_cast congrArg (· + 1) (Nat.card_congr hsol.symm)

private lemma rat_natCard_residueField_adicCompletionIntegers
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have _ : Fact (q : ℕ).Prime := ⟨q.prop⟩
  have e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma finsetProd_apply_prime_pow {ι : Type*} (s : Finset ι)
    (g : ι → ArithmeticFunction ℤ) (hg1 : ∀ i, g i 1 = 1)
    {p : ℕ} (hp : p.Prime) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (hother : ∀ i ∈ s, i ≠ i₀ → ∀ j : ℕ, 0 < j → g i (p ^ j) = 0) :
    ∀ k : ℕ, (∏ i ∈ s, g i) (p ^ k) = g i₀ (p ^ k) := by
  classical
  have hsub : ∀ (t : Finset ι),
      (∀ i ∈ t, ∀ j : ℕ, 0 < j → g i (p ^ j) = 0) →
      ∀ k : ℕ, (∏ i ∈ t, g i) (p ^ k) = if k = 0 then 1 else 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ k
      by_cases hk : k = 0
      · subst hk; simp
      · have hne1 : p ^ k ≠ 1 := fun h ↦ hp.ne_one ((Nat.pow_eq_one.mp h).resolve_right hk)
        simp [hk, ArithmeticFunction.one_apply_ne hne1]
    | insert a u ha ih =>
      intro ht k
      have hu : ∀ i ∈ u, ∀ j : ℕ, 0 < j → g i (p ^ j) = 0 :=
        fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have ha0 : ∀ j : ℕ, 0 < j → g a (p ^ j) = 0 := ht a (Finset.mem_insert_self a u)
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun d e ↦ g a d * (∏ i ∈ u, g i) e),
        Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      by_cases hk : k = 0
      · subst hk
        have h0 := ih hu 0
        simp only [pow_zero, ↓reduceIte] at h0
        simp [hg1 a, h0]
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.pow_div hjk hp.pos]
        by_cases hj0 : j = 0
        · subst hj0
          have hsub_ne : k - 0 ≠ 0 := by omega
          rw [ih hu (k - 0), ite_eq_right hsub_ne, mul_zero]
        · rw [ha0 j (Nat.pos_of_ne_zero hj0), zero_mul]
  intro k
  rw [← Finset.mul_prod_erase s g hi₀, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d e ↦ g i₀ d * (∏ i ∈ s.erase i₀, g i) e),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have herase : ∀ j : ℕ, (∏ i ∈ s.erase i₀, g i) (p ^ j) = if j = 0 then 1 else 0 :=
    hsub (s.erase i₀)
      (fun i hi ↦ hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  rw [Finset.sum_eq_single k]
  · rw [Nat.div_self (pow_pos hp.pos k), ← pow_zero p, herase 0, ite_eq_left rfl, mul_one]
  · intro j hj hjk_ne
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.pow_div hjk hp.pos, herase (k - j), ite_eq_right (by omega), mul_zero]
  · intro hk_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not

private lemma rat_LFunction_prime_pow (E : WeierstrassCurve ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    E.LFunction ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ k) =
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)).coeff k := by
  classical
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have hq : (q : ℕ).Prime := q.prop
  let qfun : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun w ↦ Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))
  have hqfun_eq : ∀ w, qfun w = (Rat.HeightOneSpectrum.primesEquiv w : ℕ) :=
    rat_natCard_residueField_adicCompletionIntegers
  have hqfun_inj : Function.Injective qfun := fun w₁ w₂ h ↦ by
    rw [hqfun_eq, hqfun_eq] at h
    exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  have hNorth : Northcott qfun := ⟨fun C ↦ (Set.finite_Iic C).preimage hqfun_inj.injOn⟩
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qfun
    (fun w ↦ (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w ↦ (E.baseChange (w.adicCompletion ℚ)).constantCoeff_localPowerSeries
      (w.adicCompletionIntegers ℚ))
    ((q : ℕ) ^ k)
  obtain ⟨s, hs_eq, hv_mem⟩ := (htend.and (Filter.eventually_ge_atTop ({v} : Finset _))).exists
  have hs_eq' : (∏ w ∈ s, (E.baseChange (w.adicCompletion ℚ)).localEulerFactor
      (w.adicCompletionIntegers ℚ)) ((q : ℕ) ^ k) = E.LFunction ((q : ℕ) ^ k) := by
    rw [WeierstrassCurve.LFunction]
    simp only [WeierstrassCurve.localEulerFactor]
    convert hs_eq using 2
    congr 1; funext w; congr 2
    have halg : (w.instAlgebraAdicCompletion (K := ℚ)) = DivisionRing.toRatAlgebra :=
      Subsingleton.elim _ _
    rw [halg]
  rw [← hs_eq', finsetProd_apply_prime_pow s _
    (fun w ↦ (E.baseChange (w.adicCompletion ℚ)).isMultiplicative_localEulerFactor
      (w.adicCompletionIntegers ℚ) |>.map_one) hq v (hv_mem (by simp))]
  · rw [WeierstrassCurve.localEulerFactor, rat_natCard_residueField_adicCompletionIntegers v]
    exact ArithmeticFunction.ofPowerSeries_apply_pow hq.one_lt _ k
  · intro w _ hwv j hj
    rw [WeierstrassCurve.localEulerFactor, rat_natCard_residueField_adicCompletionIntegers w,
      ArithmeticFunction.ofPowerSeries_apply (Rat.HeightOneSpectrum.primesEquiv w).prop.one_lt,
      Function.extend_apply']
    · rfl
    · rintro ⟨m, hm⟩
      have hm0 : m ≠ 0 := by
        rintro rfl
        have hne1 : (q : ℕ) ^ j ≠ 1 := fun h ↦
          hq.ne_one ((Nat.pow_eq_one.mp h).resolve_right hj.ne')
        exact hne1 hm.symm
      have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ (q : ℕ) ^ j :=
        hm ▸ dvd_pow_self _ hm0
      have hdvd' : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ (q : ℕ) :=
        (Rat.HeightOneSpectrum.primesEquiv w).prop.dvd_of_dvd_pow hdvd
      have heq : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = (q : ℕ) :=
        (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.primesEquiv w).prop hq).mp hdvd'
      exact hwv (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext heq))

private lemma rat_LFunction_prime_and_recurrence (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let p : ℕ := Ideal.absNorm v.asIdeal
    E.LFunction p =
      ((E.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace ∧
    ∀ r : ℕ,
      E.LFunction (p ^ (r + 2)) =
        E.LFunction p * E.LFunction (p ^ (r + 1)) -
          (if p ∣ Ideal.absNorm (E.algorithmicConductor (𝓞 ℚ)) then 0 else (p : ℤ)) *
            E.LFunction (p ^ r) := by
  intro p
  have hp_eq : p = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
    rat_absNorm_heightOne_eq_primesEquiv v
  let S := v.adicCompletionIntegers ℚ
  let Wv := E.baseChange (v.adicCompletion ℚ)
  have hfinS : Finite (IsLocalRing.ResidueField S) := by
    have e2 : IsLocalRing.ResidueField S ≃+* ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
      (IsLocalRing.ResidueField.mapEquiv
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
        PadicInt.residueField
    exact Finite.of_equiv _ e2.symm.toEquiv
  have hcardS : Nat.card (IsLocalRing.ResidueField S) = p := by
    rw [hp_eq]; exact rat_natCard_residueField_adicCompletionIntegers v
  have ⟨hgood_iff, htr_eq⟩ := rat_frobeniusTrace_and_good_localization_eq_completion E v
  have hpoly0 : (Wv.localPolynomial S).coeff 0 = 1 := by
    by_cases hg : (Wv.minimal S).HasGoodReduction S
    · rw [Wv.localPolynomial_eq_of_hasGoodReduction S hg]; simp
    · rw [Wv.localPolynomial_eq_of_not_hasGoodReduction S hg]; simp
  have hpoly1 : (Wv.localPolynomial S).coeff 1 =
      -((E.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace := by
    rw [← htr_eq]
    by_cases hg : (Wv.minimal S).HasGoodReduction S
    · rw [Wv.localPolynomial_eq_of_hasGoodReduction S hg]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
      ring
    · rw [Wv.localPolynomial_eq_of_not_hasGoodReduction S hg]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
      norm_num
      ring
  have hpoly2 : (Wv.localPolynomial S).coeff 2 =
      if p ∣ Ideal.absNorm (E.algorithmicConductor (𝓞 ℚ)) then 0 else (p : ℤ) := by
    have hdvd_iff : p ∣ Ideal.absNorm (E.algorithmicConductor (𝓞 ℚ)) ↔
        ¬ (E.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) := by
      rw [← rat_ideal_dvd_iff_absNorm_dvd, WeierstrassCurve.dvd_algorithmicConductor_iff E v]
    by_cases hg : (E.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal)
    · rw [ite_eq_right (hdvd_iff.not.mpr (not_not.mpr hg)),
        Wv.localPolynomial_eq_of_hasGoodReduction S (hgood_iff.mpr hg), hcardS]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    · rw [ite_eq_left (hdvd_iff.mpr hg),
        Wv.localPolynomial_eq_of_not_hasGoodReduction S (mt hgood_iff.mp hg)]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
      norm_num
  have hpoly_gt : ∀ j : ℕ, 3 ≤ j → (Wv.localPolynomial S).coeff j = 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj2 : j ≠ 2 := by omega
    by_cases hg : (Wv.minimal S).HasGoodReduction S
    · rw [Wv.localPolynomial_eq_of_hasGoodReduction S hg]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        hj0, hj1, hj2, ↓reduceIte, mul_zero, sub_zero, add_zero]
    · rw [Wv.localPolynomial_eq_of_not_hasGoodReduction S hg]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, hj0, hj1, ↓reduceIte, mul_zero, sub_zero]
  have hmul : (Wv.localPolynomial S : PowerSeries ℤ) * Wv.localPowerSeries S = 1 :=
    PowerSeries.mul_invOfUnit (Wv.localPolynomial S : PowerSeries ℤ) 1
      (by rw [Polynomial.constantCoeff_coe]; exact hpoly0)
  have hLp : E.LFunction p =
      ((E.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace := by
    rw [show p = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ 1 by rw [pow_one, hp_eq],
      rat_LFunction_prime_pow E v 1]
    have hc1 := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at hc1
    simp only [PowerSeries.coeff_zero_eq_constantCoeff,
      WeierstrassCurve.constantCoeff_localPowerSeries,
      Polynomial.coeff_coe, hpoly0, hpoly1, one_mul, mul_one] at hc1
    linarith
  refine ⟨hLp, fun r ↦ ?_⟩
  rw [hp_eq, rat_LFunction_prime_pow E v (r + 2), rat_LFunction_prime_pow E v (r + 1),
    rat_LFunction_prime_pow E v r, ← hp_eq, hLp]
  have hcr := congrArg (PowerSeries.coeff (r + 2)) hmul
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    ite_eq_right (by omega : r + 2 ≠ 0)] at hcr
  have hsum :
      ∑ x ∈ Finset.antidiagonal (r + 2),
        ((Wv.localPolynomial S : PowerSeries ℤ).coeff x.1) *
          (Wv.localPowerSeries S).coeff x.2 =
      ((Wv.localPolynomial S).coeff 0) * (Wv.localPowerSeries S).coeff (r + 2) +
      ((Wv.localPolynomial S).coeff 1) * (Wv.localPowerSeries S).coeff (r + 1) +
      ((Wv.localPolynomial S).coeff 2) * (Wv.localPowerSeries S).coeff r := by
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    have hrest : ∑ x ∈ Finset.antidiagonal r,
        ((Wv.localPolynomial S : PowerSeries ℤ).coeff (x.1 + 1 + 1)) *
          (Wv.localPowerSeries S).coeff x.2 =
        ((Wv.localPolynomial S).coeff 2) * (Wv.localPowerSeries S).coeff r := by
      rw [Finset.sum_eq_single (0, r)]
      · simp only [zero_add, Polynomial.coeff_coe]
      · intro x hx hx0
        have hx1 : 1 ≤ x.1 := by
          have hadd := Finset.mem_antidiagonal.mp hx
          by_contra hlt
          have h0 : x.1 = 0 := by omega
          apply hx0
          exact Prod.ext h0 (by omega)
        rw [Polynomial.coeff_coe, hpoly_gt (x.1 + 1 + 1) (by omega), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (zero_add r)) hnot
    rw [hrest]
    simp only [Polynomial.coeff_coe]
    ring
  rw [hsum, hpoly0, hpoly1, hpoly2, one_mul] at hcr
  linarith

/-! ### 4. Main Bridge: Strong Hilbert Modularity over `ℚ` Implies Conductor-Level Modularity -/

/-- **Strong Hilbert modularity over `ℚ` implies conductor-level classical modularity** (proved
entirely under standard Lean axioms): if an elliptic curve `E` over `ℚ` satisfies
`PaperLib.HilbertModular.IsStronglyHilbertModular ℚ E`, then there exists a normalized classical
weight-two trivial-nebentypus newform `g` of exact level `Ideal.absNorm (E.algorithmicConductor ℤ)`
whose Fourier coefficients match `E.LFunction n` for every `n : ℕ`. -/
theorem exists_newform_of_isStronglyHilbertModular_rat (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hmod : IsStronglyHilbertModular ℚ E) :
    ∃ (_ : NeZero (Ideal.absNorm (E.algorithmicConductor ℤ)))
      (g : HeckeRing.GL2.Newform (Ideal.absNorm (E.algorithmicConductor ℤ)) 2),
      g.χ = 1 ∧
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n = (E.LFunction n : ℂ) := by
  obtain ⟨f, hcoeff_bot, hmatch_all⟩ := (isStronglyHilbertModular_iff ℚ E).mp hmod
  let n : Ideal (𝓞 ℚ) := E.algorithmicConductor (𝓞 ℚ)
  have hn : n ≠ ⊥ := E.algorithmicConductor_ne_bot (𝓞 ℚ)
  let N : ℕ := Ideal.absNorm n
  have hN_eq : N = Ideal.absNorm (E.algorithmicConductor ℤ) :=
    absNorm_algorithmicConductor_ringOfIntegers_rat E
  have hN_ne : N ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hn
  have _ : NeZero N := ⟨hN_ne⟩
  let F : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 := ratToCuspForm hn f.toCuspForm
  have hFχ : F ∈ cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    ratToCuspForm_mem_cuspFormCharSpace_one hn f.toCuspForm
  have hF0 : F ≠ 0 := ratToCuspForm_ne_zero hn f.toCuspForm_ne_zero
  let a : ∀ p : ℕ, p.Prime → Nat.Coprime p N → ℂ := fun p hp _ ↦
    ((f.heckeEigenvalue
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, hp⟩ : Nat.Primes)) :
      f.coeffField) : ℂ)
  have hF_eig : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
      HeckeRing.GL2.heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) F = a p hp hpN • F := by
    intro p hp hpN
    have _ : NeZero p := ⟨hp.ne_zero⟩
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hv_norm : Ideal.absNorm v.asIdeal = p := by
      rw [rat_absNorm_heightOne_eq_primesEquiv v]
      exact congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
        (⟨p, hp⟩ : Nat.Primes))
    have hvn : ¬ v.asIdeal ∣ n := (rat_not_dvd_iff_coprime v n).mpr (hv_norm.symm ▸ hpN)
    have hT := heckeTCuspNat_ratToCuspForm_eq_smul hn v hvn
      ((f.heckeEigenvalue v : f.coeffField) : ℂ) (f.isHeckeEigenformAt_toCuspForm v hvn)
    have _ : NeZero (Ideal.absNorm v.asIdeal) := ⟨(rat_heightOne_prime v).ne_zero⟩
    have hcast : ∀ (p₁ p₂ : ℕ) (h : p₁ = p₂) (h1 : NeZero p₁) (h2 : NeZero p₂),
        HeckeRing.GL2.heckeTCuspNat 2 p₁ (_hn := h1) F =
          HeckeRing.GL2.heckeTCuspNat 2 p₂ (_hn := h2) F := by
      rintro p₁ _ rfl h1 h2; congr 1
    simpa [a, v] using
      (hcast p (Ideal.absNorm v.asIdeal) hv_norm.symm ⟨hp.ne_zero⟩ inferInstance).trans hT
  obtain ⟨M, hM_ne, hMN_dvd, g, hgχ_comp, hg_eig, hF_span, _⟩ :=
    HeckeRing.GL2.Newform.exists_newform_mem_span_levelRaise_of_forall_heckeTCuspNat_eq_smul
      hFχ hF0 hF_eig
  have hgχ : g.χ = 1 := by
    ext u
    obtain ⟨w, rfl⟩ := ZMod.unitsMap_surjective hMN_dvd u
    exact congrArg (fun φ : (ZMod N)ˣ →* ℂˣ ↦ (φ w : ℂ)) hgχ_comp
  have hMN : M = N := by
    by_contra hne
    let m : Ideal (𝓞 ℚ) := Ideal.span {(M : 𝓞 ℚ)}
    have hm_ne : m ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hM_ne.ne
    have hmn_dvd : m ∣ n := (rat_ideal_dvd_iff_absNorm_dvd m n).mpr (by
      rw [rat_absNorm_span_nat']; exact hMN_dvd)
    have hmn_ne : m ≠ n := fun h ↦ hne (by
      have hnorm := congrArg Ideal.absNorm h
      rw [rat_absNorm_span_nat'] at hnorm
      exact hnorm)
    have hg_char : g.toCuspForm ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ) := by
      rw [← hgχ]; exact g.mem_charSpace
    let gH := cuspFormToRat g.toCuspForm hg_char
    have hgH_ne : gH ≠ 0 := cuspFormToRat_ne_zero hg_char g.ne_zero
    apply f.not_exists_lower_eigenform m hm_ne hmn_dvd hmn_ne gH hgH_ne
    intro v hvn hvm
    let p : ℕ := Ideal.absNorm v.asIdeal
    have hp : p.Prime := rat_heightOne_prime v
    have hpN : Nat.Coprime p N := (rat_not_dvd_iff_coprime v n).mp hvn
    have hpM : Nat.Coprime p M := hpN.coprime_dvd_right hMN_dvd
    have _ : NeZero p := ⟨hp.ne_zero⟩
    let q : Nat.Primes := ⟨p, hp⟩
    have hv_eq : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q = v := by
      apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply q]
      exact Subtype.ext (rat_absNorm_heightOne_eq_primesEquiv v)
    have hg_Tp : HeckeRing.GL2.heckeTCuspNat 2 p g.toCuspForm =
        ((f.heckeEigenvalue v : f.coeffField) : ℂ) • g.toCuspForm := by
      have h1 := g.heckeTCuspNat_eq_eigenvalue_smul hp hpM
      have h2 := hg_eig p hp hpN
      dsimp only [a] at h2
      change g.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hMN_dvd) =
        ((f.heckeEigenvalue ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) :
          f.coeffField) : ℂ) at h2
      rw [hv_eq] at h2
      rw [h1, h2]
    exact isHeckeEigenformAt_cuspFormToRat g.toCuspForm hg_char v hvm _ hg_Tp
  subst hMN
  have hF_mem_single : F ∈ Submodule.span ℂ ({g.toCuspForm} : Set _) := by
    refine Submodule.span_mono ?_ hF_span
    rintro G ⟨d, hd_ne, hdM, rfl⟩
    have hd1 : d = 1 := by
      rcases hdM with ⟨k, hk⟩
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne.ne
      have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
      have hk_pos : 0 < k := by
        rcases k with _ | k
        · exact absurd (by simpa using hk) hN_ne
        · exact Nat.succ_pos k
      have hdk : d * k = 1 := by nlinarith
      exact (mul_eq_one.mp hdk).1
    subst hd1
    rw [Set.mem_singleton_iff]
    ext τ
    rw [CuspForm.coe_levelRaise]
    simp [SlashAction.slash_one]
  rcases Submodule.mem_span_singleton.mp hF_mem_single with ⟨c, hc⟩
  have hF_a1 : (UpperHalfPlane.qExpansion 1 F).coeff 1 = 1 := by
    rw [← fourierCoeffOne_rat_eq_qExpansion_coeff_one hn f.toCuspForm, f.fourierCoeffOne_toCuspForm]
  have hc1 : c = 1 := by
    have hq := congrArg (fun H : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 ↦
      (UpperHalfPlane.qExpansion 1 H).coeff 1) hc
    rw [FunLike.coe_smul,
      UpperHalfPlane.qExpansion_smul
        (ModularFormClass.analyticAt_cuspFunction_zero g.toCuspForm one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map N)) c,
      map_smul, smul_eq_mul, g.isNorm, mul_one, hF_a1] at hq
    exact hq
  have hFg : F = g.toCuspForm := by rw [← hc, hc1, one_smul]
  have hg_norm : (UpperHalfPlane.qExpansion 1 g.toEigenform.toCuspForm).coeff 1 = 1 := by
    rw [g.toEigenform_toCuspForm]; exact g.isNorm
  have hmatch : ∀ k : ℕ,
      (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff k = (E.LFunction k : ℂ) := by
    intro k
    induction k using Nat.recOnPrimeCoprime with
    | zero =>
      rw [CuspFormClass.qExpansion_coeff_zero g.toCuspForm one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N), ArithmeticFunction.map_zero, Int.cast_zero]
    | prime_pow p r hp =>
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
      have hv_norm : Ideal.absNorm v.asIdeal = p := by
        rw [rat_absNorm_heightOne_eq_primesEquiv v]
        exact congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
          (⟨p, hp⟩ : Nat.Primes))
      have hv_span : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
        rw [rat_ideal_eq_span_absNorm' v.asIdeal, hv_norm]
      have ⟨hLp, hLrec⟩ := rat_LFunction_prime_and_recurrence E v
      rw [hv_norm] at hLp hLrec
      have hgp : (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff p = (E.LFunction p : ℂ) := by
        rw [← hFg, ← fourierCoeff_rat_span_nat hn f.toCuspForm hp.pos]
        have hfc := (hmatch_all v).2
        rw [hLp]
        simpa [hv_span] using hfc
      have hchi_eq : (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ N) p *
          (p : ℂ) ^ ((2 : ℤ) - 1) =
          ((if p ∣ Ideal.absNorm (E.algorithmicConductor (𝓞 ℚ)) then (0 : ℤ)
            else (p : ℤ)) : ℂ) := by
        by_cases hpd : p ∣ N
        · have hpN : ¬ Nat.Coprime p N := by
            intro hc
            exact hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl hpd))
          rw [ite_eq_left hpd, Int.cast_zero,
            MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
        · have hpN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpd
          rw [ite_eq_right hpd, Int.cast_natCast, ← ZMod.coe_unitOfCoprime p hpN,
            MulChar.ofUnitHom_coe, hgχ, MonoidHom.one_apply, Units.val_one, one_mul,
            show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
      induction r using Nat.strongRecOn with
      | ind r ih =>
        match r with
        | 0 => rw [pow_zero, g.isNorm, E.LFunction_apply_one, Int.cast_one]
        | 1 => simpa [pow_one] using hgp
        | s + 2 =>
          rw [← g.toEigenform_toCuspForm,
            g.toEigenform.qExpansion_coeff_prime_pow_add_two hg_norm hp s,
            g.toEigenform_toCuspForm, g.toEigenform_χ, hgp, ih (s + 1) (by omega),
            ih s (by omega), hchi_eq]
          exact_mod_cast (hLrec s).symm
    | coprime a b ha hb hcop iha ihb =>
      rw [← g.toEigenform_toCuspForm, g.toEigenform.qExpansion_coeff_mul hg_norm hcop,
        g.toEigenform_toCuspForm, iha, ihb,
        E.isMultiplicative_LFunction.map_mul_of_coprime hcop, Int.cast_mul]
  have hret : ∀ (N' : ℕ) (h : N = N'),
      ∃ (_ : NeZero N') (g' : HeckeRing.GL2.Newform N' 2),
        g'.χ = 1 ∧ ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 g'.toCuspForm).coeff k =
          (E.LFunction k : ℂ) := by
    rintro _ rfl
    exact ⟨hM_ne, g, hgχ, hmatch⟩
  exact hret (Ideal.absNorm (E.algorithmicConductor ℤ)) hN_eq

end PaperLib.HilbertModular
