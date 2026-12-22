/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.HilbertRationalCorrespondence
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators

import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Rational Hilbert-to-Classical Hecke Operator Identification

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
exact identification over $\mathbb{Q}$ between Hilbert Hecke operators $T_{\mathfrak{q}}$
(`HilbertModular.heckeOpApply`) and classical Hecke operators $T_p$
(`HeckeRing.GL2.heckeTCuspNat`), establishing forward and reverse Hecke eigenform transfers under
`PaperLib.HilbertModular.ratToCuspForm` and `PaperLib.HilbertModular.cuspFormToRat`.

## Main results

- `PaperLib.HilbertModular.heckeTCuspNat_ratToCuspForm_eq_smul`: forward Hecke eigenform transfer
  from a rational Hilbert cusp form to its classical restriction `ratToCuspForm`.
- `PaperLib.HilbertModular.isHeckeEigenformAt_cuspFormToRat`: reverse Hecke eigenform transfer
  from a classical trivial-nebentypus cusp form to its Hilbert lift `cuspFormToRat`.

## References

- G. Shimura, *The special values of the zeta functions associated with Hilbert modular forms*,
  Duke Math. J. 45 (1978), 637–679, DOI: 10.1215/S0012-7094-78-04529-5.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, New York, 2005, Chapter 5, ISBN: 978-0-387-23229-4.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm NumberField nonZeroDivisors

namespace PaperLib.HilbertModular


private lemma rat_realEmbedding_unique' (σ : ℚ →+* ℝ) : σ = Rat.castHom ℝ :=
  Subsingleton.elim σ (Rat.castHom ℝ)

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

private lemma rat_heightOne_prime (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  let e := Rat.ringOfIntegersEquiv
  have hprime_map : (v.asIdeal.map e.toRingHom).IsPrime :=
    Ideal.map_isPrime_of_equiv e
  have hne_bot : v.asIdeal.map e.toRingHom ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    have h1 : (v.asIdeal.map e.toRingHom).map e.symm.toRingHom = v.asIdeal := by
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id (𝓞 ℚ) := by ext x; simp
      rw [hcomp, Ideal.map_id]
    rw [← h1, hbot, Ideal.map_bot]
  have hmap_span :
      v.asIdeal.map e.toRingHom = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} := by
    conv_lhs => rw [rat_ideal_eq_span_absNorm' v.asIdeal]
    rw [Ideal.map_span, Set.image_singleton]
    simp only [RingEquiv.toRingHom_eq_coe, map_natCast]
  rw [hmap_span] at hprime_map hne_bot
  have hne0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hne_bot
  have hprimeZ : Prime ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) :=
    (Ideal.span_singleton_prime hne0).mp hprime_map
  exact Nat.prime_iff_prime_int.mpr hprimeZ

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

private lemma rat_det_eq_one_of_pos_and_span (h : GL (Fin 2) ℚ)
    (hpos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det h.val))
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det h.val) = 1) :
    Matrix.det h.val = 1 := by
  have hd : 0 < Matrix.det h.val := Rat.cast_pos.mp (hpos (Rat.castHom ℝ))
  exact rat_fractionalIdeal_pos_generator_unique' hd one_pos (by simpa using hspan)

private noncomputable def diagBottom' (q : ℚ) (hq : q ≠ 0) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, q] (by rw [Matrix.det_fin_two]; simp [hq])

private lemma diagBottom'_det (q : ℚ) (hq : q ≠ 0) :
    Matrix.det (diagBottom' q hq).val = q := by
  change Matrix.det !![1, 0; 0, q] = q
  rw [Matrix.det_fin_two]; simp

private lemma map_ratCast_det' (g : GL (Fin 2) ℚ) :
    (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val =
      ((Matrix.det g.val : ℚ) : ℝ) := by
  change Matrix.det ((Rat.castHom ℝ).mapMatrix g.val) = (Rat.castHom ℝ) (Matrix.det g.val)
  exact (RingHom.map_det (Rat.castHom ℝ) g.val).symm

private noncomputable def scaleUHP' (q : ℚ) (hq : 0 < q) (τ : UpperHalfPlane) : UpperHalfPlane :=
  UpperHalfPlane.mk ((q : ℂ) * (τ : ℂ)) (by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hq) τ.im_pos)

private lemma diagBottom'_smul (q : ℚ) (hq : 0 < q) (τ : UpperHalfPlane) :
    Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (diagBottom' q hq.ne') • τ =
      scaleUHP' q⁻¹ (inv_pos.mpr hq) τ := by
  apply UpperHalfPlane.ext
  have hdet : 0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom' q hq.ne')).det.val := by
    rw [map_ratCast_det', diagBottom'_det]; exact_mod_cast hq
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  have h00 : (diagBottom' q hq.ne').val 0 0 = 1 := rfl
  have h01 : (diagBottom' q hq.ne').val 0 1 = 0 := rfl
  have h10 : (diagBottom' q hq.ne').val 1 0 = 0 := rfl
  have h11 : (diagBottom' q hq.ne').val 1 1 = q := rfl
  have hnum : (UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom' q hq.ne')) τ : ℂ) = (τ : ℂ) := by
    simp [UpperHalfPlane.num, h00, h01]
  have hden : (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom' q hq.ne')) τ : ℂ) = (q : ℂ) := by
    simp [UpperHalfPlane.denom, h10, h11]
  rw [hnum, hden]
  change (τ : ℂ) / (q : ℂ) = ((q⁻¹ : ℚ) : ℂ) * (τ : ℂ)
  rw [Rat.cast_inv, div_eq_inv_mul]

private lemma modularSlash_diagBottom' (q : ℚ) (hq : 0 < q) (F : UpperHalfPlane → ℂ)
    (τ : UpperHalfPlane) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (diagBottom' q hq.ne')) τ =
      (q : ℂ)⁻¹ * F (scaleUHP' q⁻¹ (inv_pos.mpr hq) τ) := by
  have hdet_val : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom' q hq.ne')).det.val = (q : ℝ) := by
    rw [map_ratCast_det', diagBottom'_det]
  have hdet_pos : 0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom' q hq.ne')).det.val := by
    rw [hdet_val]; exact_mod_cast hq
  have hσ_id : UpperHalfPlane.σ (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom' q hq.ne')) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left_iff]; exact fun hnot ↦ absurd hdet_pos hnot
  rw [ModularForm.slash_apply, hσ_id, ContinuousAlgEquiv.refl_apply, abs_of_pos hdet_pos,
    diagBottom'_smul q hq τ]
  have h10 : (diagBottom' q hq.ne').val 1 0 = 0 := rfl
  have h11 : (diagBottom' q hq.ne').val 1 1 = q := rfl
  have hdenom : (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom' q hq.ne')) τ : ℂ) = (q : ℂ) := by
    simp [UpperHalfPlane.denom, h10, h11]
  rw [hdet_val, hdenom]
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show (2 : ℤ) - 1 = 1 by rfl, zpow_one, _root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl,
    zpow_natCast, Complex.ofReal_ratCast]
  field_simp [hqc]

private noncomputable def heckeInfMat (n : Ideal (𝓞 ℚ))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    _root_.HilbertModular.HeckeMatrix ℚ n ⟨1, one_ne_zero⟩ q where
  toGL :=
    let p : ℕ := Ideal.absNorm q.asIdeal
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (rat_heightOne_prime q).ne_zero
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, (p : ℚ)⁻¹]
      (by rw [Matrix.det_fin_two]; simp [hp])
  det_pos := fun σ ↦ by
    have hp : ((Ideal.absNorm q.asIdeal : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rat_heightOne_prime q).ne_zero
    have hdet : Matrix.det !![((Ideal.absNorm q.asIdeal : ℕ) : ℚ), 0;
        0, ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹] = 1 := by
      rw [Matrix.det_fin_two]; simp [hp]
    change 0 < σ (Matrix.det !![((Ideal.absNorm q.asIdeal : ℕ) : ℚ), 0;
      0, ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹])
    rw [hdet, map_one]; exact zero_lt_one
  entry00_mem := (rat_mem_one_iff' _).mpr ⟨(Ideal.absNorm q.asIdeal : ℤ), by simp⟩
  entry01_mem := FractionalIdeal.zero_mem _
  entry10_mem := FractionalIdeal.zero_mem _
  entry11_mem := by
    rw [rat_coeIdeal_eq_spanSingleton', ← map_inv₀]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ _
  spanSingleton_det_eq := by
    have hp : ((Ideal.absNorm q.asIdeal : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rat_heightOne_prime q).ne_zero
    have hdet : Matrix.det !![((Ideal.absNorm q.asIdeal : ℕ) : ℚ), 0;
        0, ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹] = 1 := by
      rw [Matrix.det_fin_two]; simp [hp]
    change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰
      (Matrix.det !![((Ideal.absNorm q.asIdeal : ℕ) : ℚ), 0;
        0, ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹]) = 1
    rw [hdet, map_one]

private noncomputable def heckeFinMat (n : Ideal (𝓞 ℚ))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (r : Fin (Ideal.absNorm q.asIdeal)) :
    _root_.HilbertModular.HeckeMatrix ℚ n ⟨1, one_ne_zero⟩ q where
  toGL :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![1, (r.val : ℚ) * ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹; 0, 1]
      (by rw [Matrix.det_fin_two]; simp)
  det_pos := fun σ ↦ by
    have hdet : Matrix.det !![(1 : ℚ), (r.val : ℚ) * ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹;
        0, 1] = 1 := by rw [Matrix.det_fin_two]; simp
    change 0 < σ (Matrix.det !![(1 : ℚ), (r.val : ℚ) * ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹; 0, 1])
    rw [hdet, map_one]; exact zero_lt_one
  entry00_mem := FractionalIdeal.one_mem_one _
  entry01_mem := by
    rw [mul_one, rat_coeIdeal_eq_spanSingleton', ← map_inv₀]
    exact (rat_mem_spanSingleton_iff _ _).mpr ⟨(r.val : ℤ), by simp⟩
  entry10_mem := FractionalIdeal.zero_mem _
  entry11_mem := by
    rw [rat_coeIdeal_eq_spanSingleton', ← map_inv₀]
    have hp : ((Ideal.absNorm q.asIdeal : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rat_heightOne_prime q).ne_zero
    exact (rat_mem_spanSingleton_iff _ _).mpr ⟨(Ideal.absNorm q.asIdeal : ℤ), by simp [hp]⟩
  spanSingleton_det_eq := by
    have hdet : Matrix.det !![(1 : ℚ), (r.val : ℚ) * ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹;
        0, 1] = 1 := by rw [Matrix.det_fin_two]; simp
    change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰
      (Matrix.det !![(1 : ℚ), (r.val : ℚ) * ((Ideal.absNorm q.asIdeal : ℕ) : ℚ)⁻¹; 0, 1]) = 1
    rw [hdet, map_one]

private noncomputable def heckeRep (n : Ideal (𝓞 ℚ))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Option (Fin (Ideal.absNorm q.asIdeal)) →
      _root_.HilbertModular.HeckeMatrix ℚ n ⟨1, one_ne_zero⟩ q
  | none => heckeInfMat n q
  | some r => heckeFinMat n q r

private lemma heckeRep_bijective (n : Ideal (𝓞 ℚ))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hqn : ¬ q.asIdeal ∣ n) :
    Function.Bijective (fun o : Option (Fin (Ideal.absNorm q.asIdeal)) ↦
      _root_.HilbertModular.HeckeCoset.mk (heckeRep n q o)) := by
  set p : ℕ := Ideal.absNorm q.asIdeal with hp_def
  set N : ℕ := Ideal.absNorm n with hN_def
  have hp : p.Prime := rat_heightOne_prime q
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpN : Nat.Coprime p N := (rat_not_dvd_iff_coprime q n).mp hqn
  constructor
  · intro o₁ o₂ heq
    rw [_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff] at heq
    rcases heq with ⟨h00, h01, _, h11, _⟩
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some r =>
        exfalso
        dsimp only [heckeRep] at h11
        have hinv : ((heckeFinMat n q r).toGL⁻¹).val =
            !![1, -((r.val : ℚ) * (p : ℚ)⁻¹); 0, 1] := by
          rw [Matrix.GeneralLinearGroup.coe_inv]
          change (!![(1 : ℚ), (r.val : ℚ) * (p : ℚ)⁻¹; 0, 1])⁻¹ = _
          rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        have he11 : ((heckeInfMat n q).toGL * (heckeFinMat n q r).toGL⁻¹).val 1 1 =
            (p : ℚ)⁻¹ := by
          rw [Units.val_mul, hinv]
          change (!![(p : ℚ), 0; 0, (p : ℚ)⁻¹] * !![1, -((r.val : ℚ) * (p : ℚ)⁻¹); 0, 1]) 1 1 = _
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [he11] at h11
        rcases (rat_mem_one_iff' _).mp h11 with ⟨k, hk⟩
        have hpk : (p : ℤ) * k = 1 := by
          have hq : ((p : ℤ) * k : ℚ) = 1 := by
            push_cast; rw [← hk]; exact mul_inv_cancel₀ hp_ne
          exact_mod_cast hq
        have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp ⟨k, by simpa using hpk.symm⟩
        exact hp.not_dvd_one hp1
    | some r₁ =>
      cases o₂ with
      | none =>
        exfalso
        dsimp only [heckeRep] at h00
        have hinv : ((heckeInfMat n q).toGL⁻¹).val = !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] := by
          rw [Matrix.GeneralLinearGroup.coe_inv]
          change (!![(p : ℚ), 0; 0, (p : ℚ)⁻¹])⁻¹ = _
          rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp [hp_ne]
        have he00 : ((heckeFinMat n q r₁).toGL * (heckeInfMat n q).toGL⁻¹).val 0 0 =
            (p : ℚ)⁻¹ := by
          rw [Units.val_mul, hinv]
          change (!![1, (r₁.val : ℚ) * (p : ℚ)⁻¹; 0, 1] * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)]) 0 0 = _
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [he00] at h00
        rcases (rat_mem_one_iff' _).mp h00 with ⟨k, hk⟩
        have hpk : (p : ℤ) * k = 1 := by
          have hq : ((p : ℤ) * k : ℚ) = 1 := by
            push_cast; rw [← hk]; exact mul_inv_cancel₀ hp_ne
          exact_mod_cast hq
        have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp ⟨k, by simpa using hpk.symm⟩
        exact hp.not_dvd_one hp1
      | some r₂ =>
        congr 1
        dsimp only [heckeRep] at h01
        have hinv : ((heckeFinMat n q r₂).toGL⁻¹).val =
            !![1, -((r₂.val : ℚ) * (p : ℚ)⁻¹); 0, 1] := by
          rw [Matrix.GeneralLinearGroup.coe_inv]
          change (!![(1 : ℚ), (r₂.val : ℚ) * (p : ℚ)⁻¹; 0, 1])⁻¹ = _
          rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        have he01 : ((heckeFinMat n q r₁).toGL * (heckeFinMat n q r₂).toGL⁻¹).val 0 1 =
            ((r₁.val : ℚ) - (r₂.val : ℚ)) * (p : ℚ)⁻¹ := by
          rw [Units.val_mul, hinv]
          change (!![1, (r₁.val : ℚ) * (p : ℚ)⁻¹; 0, 1] *
            !![1, -((r₂.val : ℚ) * (p : ℚ)⁻¹); 0, 1]) 0 1 = _
          simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [inv_one, he01] at h01
        rcases (rat_mem_one_iff' _).mp h01 with ⟨k, hk⟩
        have hdiff : (r₁.val : ℤ) - (r₂.val : ℤ) = (p : ℤ) * k := by
          have hq : (((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ℚ) = ((p : ℤ) * k : ℚ) := by
            push_cast; rw [← hk]; field_simp [hp_ne]
          exact_mod_cast hq
        have hlt₁ : r₁.val < p := r₁.isLt
        have hlt₂ : r₂.val < p := r₂.isLt
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hdiff
        ext; omega
  · intro c
    let g := c.rep
    rw [← _root_.HilbertModular.HeckeCoset.mk_rep c]
    have hdet : Matrix.det g.toGL.val = 1 :=
      rat_det_eq_one_of_pos_and_span g.toGL g.det_pos g.spanSingleton_det_eq
    rcases (rat_mem_one_iff' _).mp g.entry00_mem with ⟨a, ha⟩
    have h01' : g.toGL.val 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (p : ℚ)⁻¹ := by
      have h := g.entry01_mem
      rwa [mul_one, rat_coeIdeal_eq_spanSingleton', ← map_inv₀] at h
    rcases (rat_mem_spanSingleton_iff _ _).mp h01' with ⟨b, hb⟩
    have h10' : g.toGL.val 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (N : ℚ) := by
      have h := g.entry10_mem
      rwa [mul_one, rat_coeIdeal_eq_spanSingleton'] at h
    rcases (rat_mem_spanSingleton_iff _ _).mp h10' with ⟨c0, hc0⟩
    let cZ : ℤ := c0 * (N : ℤ)
    have hcZ : g.toGL.val 1 0 = (cZ : ℚ) := by rw [hc0]; push_cast [cZ]; rfl
    have h11' : g.toGL.val 1 1 ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (p : ℚ)⁻¹ := by
      have h := g.entry11_mem
      rwa [rat_coeIdeal_eq_spanSingleton', ← map_inv₀] at h
    rcases (rat_mem_spanSingleton_iff _ _).mp h11' with ⟨d, hd⟩
    have hadbc : a * d - b * cZ = (p : ℤ) := by
      have hq : ((a * d - b * cZ : ℤ) : ℚ) = (p : ℚ) := by
        have hdet2 : g.toGL.val 0 0 * g.toGL.val 1 1 - g.toGL.val 0 1 * g.toGL.val 1 0 = 1 := by
          rw [← Matrix.det_fin_two, hdet]
        push_cast
        calc
          (a : ℚ) * (d : ℚ) - (b : ℚ) * (cZ : ℚ)
            = (p : ℚ) * ((a : ℚ) * ((d : ℚ) * (p : ℚ)⁻¹) -
                ((b : ℚ) * (p : ℚ)⁻¹) * (cZ : ℚ)) := by field_simp [hp_ne]
          _ = (p : ℚ) * (g.toGL.val 0 0 * g.toGL.val 1 1 - g.toGL.val 0 1 * g.toGL.val 1 0) := by
                rw [ha, hb, hcZ, hd]
          _ = (p : ℚ) := by rw [hdet2, mul_one]
      exact_mod_cast hq
    have hfinish_fin : ∀ (r : Fin p), (p : ℤ) ∣ b - a * (r.val : ℤ) →
        (p : ℤ) ∣ d - cZ * (r.val : ℤ) →
        _root_.HilbertModular.HeckeCoset.mk (heckeRep n q (some r)) =
          _root_.HilbertModular.HeckeCoset.mk g := by
      intro r hbr hdr
      rw [eq_comm, _root_.HilbertModular.HeckeCoset.mk_eq_mk_iff]
      dsimp only [heckeRep]
      rcases hbr with ⟨kb, hkb⟩
      rcases hdr with ⟨kd, hkd⟩
      have hinv : ((heckeFinMat n q r).toGL⁻¹).val =
          !![1, -((r.val : ℚ) * (p : ℚ)⁻¹); 0, 1] := by
        rw [Matrix.GeneralLinearGroup.coe_inv]
        change (!![(1 : ℚ), (r.val : ℚ) * (p : ℚ)⁻¹; 0, 1])⁻¹ = _
        rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hdetM : Matrix.det (g.toGL * (heckeFinMat n q r).toGL⁻¹).val = 1 := by
        rw [Units.val_mul, Matrix.det_mul, hdet, hinv, Matrix.det_fin_two]; simp
      refine ⟨?_, ?_, ?_, ?_, by rw [hdetM, map_one]⟩
      · have he : (g.toGL * (heckeFinMat n q r).toGL⁻¹).val 0 0 = (a : ℚ) := by
          rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, ha]; simp
        rw [he]; exact (rat_mem_one_iff' _).mpr ⟨a, rfl⟩
      · have he : (g.toGL * (heckeFinMat n q r).toGL⁻¹).val 0 1 = (kb : ℚ) := by
          rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
          have hkbq : (b : ℚ) - (a : ℚ) * (r.val : ℚ) = (p : ℚ) * (kb : ℚ) := by exact_mod_cast hkb
          have hm : (a : ℚ) * !![(1 : ℚ), -((r.val : ℚ) * (p : ℚ)⁻¹); 0, 1] 0 1 +
              (b : ℚ) * (p : ℚ)⁻¹ * !![(1 : ℚ), -((r.val : ℚ) * (p : ℚ)⁻¹); 0, 1] 1 1 =
              ((b : ℚ) - (a : ℚ) * (r.val : ℚ)) * (p : ℚ)⁻¹ := by
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, mul_one]; ring
          rw [hm, hkbq]; field_simp [hp_ne]
        rw [inv_one, he]; exact (rat_mem_one_iff' _).mpr ⟨kb, rfl⟩
      · have he : (g.toGL * (heckeFinMat n q r).toGL⁻¹).val 1 0 = (c0 : ℚ) * (N : ℚ) := by
          rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, hc0]; simp
        rw [mul_one, rat_coeIdeal_eq_spanSingleton', he]
        exact (rat_mem_spanSingleton_iff _ _).mpr ⟨c0, rfl⟩
      · have he : (g.toGL * (heckeFinMat n q r).toGL⁻¹).val 1 1 = (kd : ℚ) := by
          rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, hcZ, hd]
          have hkdq : (d : ℚ) - (cZ : ℚ) * (r.val : ℚ) = (p : ℚ) * (kd : ℚ) := by exact_mod_cast hkd
          have hm : (cZ : ℚ) * !![(1 : ℚ), -((r.val : ℚ) * (p : ℚ)⁻¹); 0, 1] 0 1 +
              (d : ℚ) * (p : ℚ)⁻¹ * !![(1 : ℚ), -((r.val : ℚ) * (p : ℚ)⁻¹); 0, 1] 1 1 =
              ((d : ℚ) - (cZ : ℚ) * (r.val : ℚ)) * (p : ℚ)⁻¹ := by
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, mul_one]; ring
          rw [hm, hkdq]; field_simp [hp_ne]
        rw [he]; exact (rat_mem_one_iff' _).mpr ⟨kd, rfl⟩
    by_cases hpa : (p : ℤ) ∣ a
    · by_cases hpc : (p : ℤ) ∣ cZ
      · refine ⟨none, ?_⟩
        rw [eq_comm, _root_.HilbertModular.HeckeCoset.mk_eq_mk_iff]
        dsimp only [heckeRep]
        rcases hpa with ⟨ka, hka⟩
        have hpc0 : (p : ℤ) ∣ c0 := by
          have hcop : IsCoprime (p : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hpN
          exact hcop.dvd_of_dvd_mul_right (by simpa [cZ] using hpc)
        rcases hpc0 with ⟨kc0, hkc0⟩
        have hinv : ((heckeInfMat n q).toGL⁻¹).val = !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] := by
          rw [Matrix.GeneralLinearGroup.coe_inv]
          change (!![(p : ℚ), 0; 0, (p : ℚ)⁻¹])⁻¹ = _
          rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp [hp_ne]
        have hdetM : Matrix.det (g.toGL * (heckeInfMat n q).toGL⁻¹).val = 1 := by
          rw [Units.val_mul, Matrix.det_mul, hdet, hinv, Matrix.det_fin_two]; simp [hp_ne]
        refine ⟨?_, ?_, ?_, ?_, by rw [hdetM, map_one]⟩
        · have he : (g.toGL * (heckeInfMat n q).toGL⁻¹).val 0 0 = (ka : ℚ) := by
            rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, ha]
            have hkaq : (a : ℚ) = (p : ℚ) * (ka : ℚ) := by exact_mod_cast hka
            have hm : (a : ℚ) * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 0 0 +
                g.toGL.val 0 1 * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 1 0 = (a : ℚ) * (p : ℚ)⁻¹ := by
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, mul_zero, add_zero]
            rw [hm, hkaq]; field_simp [hp_ne]
          rw [he]; exact (rat_mem_one_iff' _).mpr ⟨ka, rfl⟩
        · have he : (g.toGL * (heckeInfMat n q).toGL⁻¹).val 0 1 = (b : ℚ) := by
            rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, hb]
            have hm : g.toGL.val 0 0 * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 0 1 +
                (b : ℚ) * (p : ℚ)⁻¹ * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 1 1 =
                (b : ℚ) * (p : ℚ)⁻¹ * (p : ℚ) := by
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, mul_zero, zero_add]
            rw [hm]; field_simp [hp_ne]
          rw [inv_one, he]; exact (rat_mem_one_iff' _).mpr ⟨b, rfl⟩
        · have he : (g.toGL * (heckeInfMat n q).toGL⁻¹).val 1 0 = (kc0 : ℚ) * (N : ℚ) := by
            rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, hc0]
            have hkc0q : (c0 : ℚ) = (p : ℚ) * (kc0 : ℚ) := by exact_mod_cast hkc0
            have hm : (c0 : ℚ) * (N : ℚ) * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 0 0 +
                g.toGL.val 1 1 * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 1 0 =
                (c0 : ℚ) * (N : ℚ) * (p : ℚ)⁻¹ := by
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, mul_zero, add_zero]
            rw [hm, hkc0q]; field_simp [hp_ne]
          rw [mul_one, rat_coeIdeal_eq_spanSingleton', he]
          exact (rat_mem_spanSingleton_iff _ _).mpr ⟨kc0, rfl⟩
        · have he : (g.toGL * (heckeInfMat n q).toGL⁻¹).val 1 1 = (d : ℚ) := by
            rw [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, hd]
            have hm : g.toGL.val 1 0 * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 0 1 +
                (d : ℚ) * (p : ℚ)⁻¹ * !![(p : ℚ)⁻¹, 0; 0, (p : ℚ)] 1 1 =
                (d : ℚ) * (p : ℚ)⁻¹ * (p : ℚ) := by
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, mul_zero, zero_add]
            rw [hm]; field_simp [hp_ne]
          rw [he]; exact (rat_mem_one_iff' _).mpr ⟨d, rfl⟩
      · have _ : Fact p.Prime := ⟨hp⟩
        have hc_ne : (cZ : ZMod p) ≠ 0 := by
          intro h0; exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd cZ p).mp h0)
        let rZ : ZMod p := (d : ZMod p) * (cZ : ZMod p)⁻¹
        let r : Fin p := ⟨rZ.val, rZ.val_lt⟩
        have hdr : (p : ℤ) ∣ d - cZ * (r.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [r]
          rw [ZMod.natCast_zmod_val, show rZ = (d : ZMod p) * (cZ : ZMod p)⁻¹ from rfl,
            mul_comm (d : ZMod p), ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, sub_self]
        have hbr : (p : ℤ) ∣ b - a * (r.val : ℤ) := by
          have hmul : (p : ℤ) ∣ cZ * (b - a * (r.val : ℤ)) := by
            have hid : cZ * (b - a * (r.val : ℤ)) = a * (d - cZ * (r.val : ℤ)) - (p : ℤ) := by
              linear_combination -hadbc
            rw [hid]
            exact dvd_sub (dvd_mul_of_dvd_right hdr a) (dvd_refl _)
          exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hmul).resolve_left hpc
        exact ⟨some r, hfinish_fin r hbr hdr⟩
    · have _ : Fact p.Prime := ⟨hp⟩
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0; exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
      let rZ : ZMod p := (b : ZMod p) * (a : ZMod p)⁻¹
      let r : Fin p := ⟨rZ.val, rZ.val_lt⟩
      have hbr : (p : ℤ) ∣ b - a * (r.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast [r]
        rw [ZMod.natCast_zmod_val, show rZ = (b : ZMod p) * (a : ZMod p)⁻¹ from rfl,
          mul_comm (b : ZMod p), ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, sub_self]
      have hdr : (p : ℤ) ∣ d - cZ * (r.val : ℤ) := by
        have hmul : (p : ℤ) ∣ a * (d - cZ * (r.val : ℤ)) := by
          have hid : a * (d - cZ * (r.val : ℤ)) = (p : ℤ) + cZ * (b - a * (r.val : ℤ)) := by
            linear_combination hadbc
          rw [hid]
          exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hbr cZ)
        exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hmul).resolve_left hpa
      exact ⟨some r, hfinish_fin r hbr hdr⟩

private lemma heckeOpApply_rat_unit_eq_mul_heckeTCuspNat {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hqn : ¬ q.asIdeal ∣ n)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n) (τ : UpperHalfPlane) :
    let p : ℕ := Ideal.absNorm q.asIdeal
    have hp : p.Prime := rat_heightOne_prime q
    have _ : NeZero p := ⟨hp.ne_zero⟩
    have _ : NeZero (Ideal.absNorm n) := ⟨Ideal.absNorm_eq_zero_iff.not.mpr hn⟩
    _root_.HilbertModular.heckeOpApply q hqn f ⟨1, one_ne_zero⟩
        (fun _ ↦ scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)) τ) =
      (p : ℂ) * (HeckeRing.GL2.heckeTCuspNat 2 p (ratToCuspForm hn f)) τ := by
  intro p hp _ _
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let e : Option (Fin p) ≃ _root_.HilbertModular.HeckeCoset ℚ n ⟨1, one_ne_zero⟩ q :=
    Equiv.ofBijective _ (heckeRep_bijective n q hqn)
  let _ : Fintype (_root_.HilbertModular.HeckeCoset ℚ n ⟨1, one_ne_zero⟩ q) :=
    Fintype.ofEquiv (Option (Fin p)) e
  rw [_root_.HilbertModular.heckeOpApply_eq_sum]
  rw [← Equiv.sum_comp e]
  have hterm : ∀ o : Option (Fin p),
      _root_.HilbertModular.hilbertWeightTwoSlash (e o).rep.toGL (e o).rep.det_pos
          (f.toFun ⟨1, one_ne_zero⟩)
          (fun _ ↦ scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ) =
        ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
          Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (heckeRep n q o).toGL)
          (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ) := by
    intro o
    have heq_coset : _root_.HilbertModular.HeckeCoset.mk (e o).rep =
        _root_.HilbertModular.HeckeCoset.mk (heckeRep n q o) :=
      _root_.HilbertModular.HeckeCoset.mk_rep (e o)
    have hrel := (_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff _ _).mp heq_coset
    rcases hrel with ⟨h00, h01, h10, h11, hdet⟩
    have hγ_pos : ∀ σ : ℚ →+* ℝ,
        0 < σ (Matrix.det ((e o).rep.toGL * (heckeRep n q o).toGL⁻¹).val) := fun σ ↦ by
      rw [Units.val_mul, Matrix.det_mul, map_mul,
        Matrix.GeneralLinearGroup.coe_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]
      exact mul_pos ((e o).rep.det_pos σ) (inv_pos.mpr ((heckeRep n q o).det_pos σ))
    have hinv_slash := f.slash_invariant' ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩
      ((e o).rep.toGL * (heckeRep n q o).toGL⁻¹) hγ_pos (by simpa using h00) (by simpa using h01)
      (by simpa using h10) (by simpa using h11) (by simpa using hdet)
    have hfun : f.toFun ⟨1, one_ne_zero⟩ =
        fun w ↦ ratToCuspForm hn f (w (Rat.castHom ℝ)) := by
      funext w
      rw [ratToCuspForm_apply]
      congr 1; funext σ; rw [rat_realEmbedding_unique' σ]
    have hslash_rep : _root_.HilbertModular.hilbertWeightTwoSlash (e o).rep.toGL (e o).rep.det_pos
        (f.toFun ⟨1, one_ne_zero⟩) =
        _root_.HilbertModular.hilbertWeightTwoSlash (heckeRep n q o).toGL (heckeRep n q o).det_pos
        (f.toFun ⟨1, one_ne_zero⟩) := by
      funext z
      have hsimp : ((e o).rep.toGL * (heckeRep n q o).toGL⁻¹) * (heckeRep n q o).toGL =
          (e o).rep.toGL := by group
      have hprod_pos : ∀ σ : ℚ →+* ℝ,
          0 < σ (Matrix.det (((e o).rep.toGL * (heckeRep n q o).toGL⁻¹) *
            (heckeRep n q o).toGL).val) := fun σ ↦ by
        rw [hsimp]; exact (e o).rep.det_pos σ
      have hmul := _root_.HilbertModular.hilbertWeightTwoSlash_mul
        ((e o).rep.toGL * (heckeRep n q o).toGL⁻¹) (heckeRep n q o).toGL hγ_pos
        (heckeRep n q o).det_pos hprod_pos (f.toFun ⟨1, one_ne_zero⟩) z
      have hfn_eq : _root_.HilbertModular.hilbertWeightTwoSlash
          ((e o).rep.toGL * (heckeRep n q o).toGL⁻¹) hγ_pos (f.toFun ⟨1, one_ne_zero⟩) =
          f.toFun ⟨1, one_ne_zero⟩ := funext fun w ↦ (hinv_slash w).symm
      rw [hfn_eq] at hmul
      simpa [hsimp] using hmul
    rw [hslash_rep, hfun]
    exact hilbertWeightTwoSlash_rat_eq_modularSlash (heckeRep n q o).toGL (heckeRep n q o).det_pos
      (ratToCuspForm hn f) _
  simp_rw [hterm]
  rw [Fintype.sum_option]
  let Dp := diagBottom' (p : ℚ) hp_ne
  have hpush : ∀ g : GL (Fin 2) ℚ,
      ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
          Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)
        (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ) =
      (p : ℂ) * ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (g * Dp)) τ := by
    intro g
    have h1 := modularSlash_diagBottom' (p : ℚ) hp_pos
      ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g) τ
    rw [← SlashAction.slash_mul, ← map_mul,
      show Rat.castHom ℝ = algebraMap ℚ ℝ from Subsingleton.elim _ _,
      ← ModularForm.rat_slash, Rat.cast_natCast] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hp_neC, one_mul,
      show Rat.castHom ℝ = algebraMap ℚ ℝ from Subsingleton.elim _ _]
  have hinf_mat : (heckeInfMat n q).toGL * Dp = HeckeRing.GL2.scaleRep p := by
    apply Units.ext; ext i j
    rw [HeckeRing.GL2.coe_scaleRep p hp.pos, Units.val_mul]
    change (!![(p : ℚ), 0; 0, (p : ℚ)⁻¹] * !![1, 0; 0, (p : ℚ)]) i j = !![(p : ℚ), 0; 0, 1] i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
  have hfin_mat : ∀ r : Fin p,
      (heckeFinMat n q r).toGL * Dp = HeckeRing.GL2.upperTriRep p r := by
    intro r
    apply Units.ext; ext i j
    rw [HeckeRing.GL2.coe_upperTriRep p r, Units.val_mul]
    change (!![1, (r.val : ℚ) * (p : ℚ)⁻¹; 0, 1] * !![1, 0; 0, (p : ℚ)]) i j =
      !![1, (r.val : ℚ); 0, (p : ℚ)] i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
  have hdiam : diamondOpCuspNat 2 p (ratToCuspForm hn f) = ratToCuspForm hn f := by
    have hcop : Nat.Coprime p (Ideal.absNorm n) := (rat_not_dvd_iff_coprime q n).mp hqn
    rw [diamondOpCuspNat_of_coprime 2 hcop]
    exact (TauCeti.mem_cuspFormCharSpace_one_iff_diamondOpCusp _).mp
      (ratToCuspForm_mem_cuspFormCharSpace_one hn f) (ZMod.unitOfCoprime p hcop)
  rw [HeckeRing.GL2.coe_heckeTCuspNat_prime 2 hp (ratToCuspForm hn f), Pi.add_apply,
    HeckeRing.GL2.heckeSlashUpperTri_apply, hdiam]
  have hinf_term : ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (heckeRep n q none).toGL)
      (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ) =
      (p : ℂ) * ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        HeckeRing.GL2.scaleRep p) τ := by
    change ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (heckeInfMat n q).toGL)
      (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ) = _
    rw [hpush, hinf_mat]
  have hfin_term : ∀ r : Fin p,
      ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
          Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (heckeRep n q (some r)).toGL)
        (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ) =
        (p : ℂ) * ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
          HeckeRing.GL2.upperTriRep p r) τ := by
    intro r
    change ((ratToCuspForm hn f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (heckeFinMat n q r).toGL)
      (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ) = _
    rw [hpush, hfin_mat r]
  rw [hinf_term]
  simp_rw [hfin_term]
  rw [← Finset.mul_sum, ← mul_add, add_comm]

/-- **Forward Hecke eigenform transfer over `ℚ`**: if a rational Hilbert cusp form `f` is a Hecke
eigenform at a height-one prime `q ∤ n` with eigenvalue `lam`, then its classical restriction
`ratToCuspForm hn f` is a `T_p`-eigenform (`p = Ideal.absNorm q.asIdeal`) with the same eigenvalue
`lam`. -/
theorem heckeTCuspNat_ratToCuspForm_eq_smul {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hqn : ¬ q.asIdeal ∣ n) (lam : ℂ)
    {f : _root_.HilbertModular.WeightTwoCuspForm ℚ n}
    (heig : _root_.HilbertModular.IsHeckeEigenformAt q hqn lam f) :
    let p : ℕ := Ideal.absNorm q.asIdeal
    have _ : NeZero p := ⟨Ideal.absNorm_eq_zero_iff.not.mpr q.ne_bot⟩
    have _ : NeZero (Ideal.absNorm n) := ⟨Ideal.absNorm_eq_zero_iff.not.mpr hn⟩
    HeckeRing.GL2.heckeTCuspNat 2 p (ratToCuspForm hn f) = lam • ratToCuspForm hn f := by
  intro p _ _
  have hp : p.Prime := rat_heightOne_prime q
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  ext τ
  have hL := heckeOpApply_rat_unit_eq_mul_heckeTCuspNat hn q hqn f τ
  have heig' := (_root_.HilbertModular.isHeckeEigenformAt_iff q hqn lam f).mp heig
    ⟨1, one_ne_zero⟩ (fun _ ↦ scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ)
  have hspan_q : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (p : ℚ) =
      (q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    rw [mul_one, rat_coeIdeal_eq_spanSingleton']
  have hR := rat_toFun_eq_pos_gen_mul f
    ⟨(q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
      mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) one_ne_zero⟩
    hp_pos hspan_q (fun _ ↦ scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ)
  have hcancel : UpperHalfPlane.mk
      ((((p : ℚ) : ℂ)) * (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ : ℂ))
      (by
        rw [show (((p : ℚ) : ℂ)) = (((p : ℚ) : ℝ) : ℂ) by norm_cast, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by exact_mod_cast hp_pos)
          (scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ).im_pos) = τ := by
    apply UpperHalfPlane.ext
    change (((p : ℚ) : ℂ)) * ((((p : ℚ)⁻¹ : ℚ) : ℂ) * (τ : ℂ)) = (τ : ℂ)
    rw [Rat.cast_inv, Rat.cast_natCast, ← mul_assoc, mul_inv_cancel₀ hp_neC, one_mul]
  rw [hcancel] at hR
  have hmul : (p : ℂ) * (HeckeRing.GL2.heckeTCuspNat 2 p (ratToCuspForm hn f)) τ =
      (p : ℂ) * (lam * ratToCuspForm hn f τ) := by
    rw [← hL, heig', hR, Rat.cast_natCast, ← ratToCuspForm_apply hn f τ]
    ring
  exact mul_left_cancel₀ hp_neC hmul

private lemma diagBottom'_inv (r : ℚ) (hr : r ≠ 0) :
    (diagBottom' r hr)⁻¹ = diagBottom' r⁻¹ (inv_ne_zero hr) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext; rw [Units.val_mul]
  change !![(1 : ℚ), 0; 0, r] * !![1, 0; 0, r⁻¹] = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr]

private lemma diagBottom'_conj_det (r : ℚ) (hr : r ≠ 0) (M : GL (Fin 2) ℚ) :
    Matrix.det (diagBottom' r hr * M * (diagBottom' r hr)⁻¹).val = Matrix.det M.val := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.GeneralLinearGroup.coe_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hd : Matrix.det (diagBottom' r hr).val ≠ 0 := by rw [diagBottom'_det]; exact hr
  field_simp [hd]

private lemma diagBottom'_conj_entries (r : ℚ) (hr : r ≠ 0) (M : GL (Fin 2) ℚ) :
    (diagBottom' r hr * M * (diagBottom' r hr)⁻¹).val 0 0 = M.val 0 0 ∧
    (diagBottom' r hr * M * (diagBottom' r hr)⁻¹).val 0 1 = M.val 0 1 * r⁻¹ ∧
    (diagBottom' r hr * M * (diagBottom' r hr)⁻¹).val 1 0 = r * M.val 1 0 ∧
    (diagBottom' r hr * M * (diagBottom' r hr)⁻¹).val 1 1 = M.val 1 1 := by
  rw [diagBottom'_inv r hr, Units.val_mul, Units.val_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((!![(1 : ℚ), 0; 0, r] * M.val) * !![1, 0; 0, r⁻¹]) 0 0 = M.val 0 0
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · change ((!![(1 : ℚ), 0; 0, r] * M.val) * !![1, 0; 0, r⁻¹]) 0 1 = M.val 0 1 * r⁻¹
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · change ((!![(1 : ℚ), 0; 0, r] * M.val) * !![1, 0; 0, r⁻¹]) 1 0 = r * M.val 1 0
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · change ((!![(1 : ℚ), 0; 0, r] * M.val) * !![1, 0; 0, r⁻¹]) 1 1 = M.val 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hr]; ring

private noncomputable def conjHeckeMat {n : Ideal (𝓞 ℚ)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) {r : ℚ} (hr : 0 < r)
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r = 𝔞.val)
    (h : _root_.HilbertModular.HeckeMatrix ℚ n ⟨1, one_ne_zero⟩ q) :
    _root_.HilbertModular.HeckeMatrix ℚ n 𝔞 q where
  toGL := diagBottom' r hr.ne' * h.toGL * (diagBottom' r hr.ne')⁻¹
  det_pos := fun σ ↦ (diagBottom'_conj_det r hr.ne' h.toGL).symm ▸ h.det_pos σ
  entry00_mem := (diagBottom'_conj_entries r hr.ne' h.toGL).1.symm ▸ h.entry00_mem
  entry01_mem := by
    rw [(diagBottom'_conj_entries r hr.ne' h.toGL).2.1, mul_inv, ← hspan, ← map_inv₀]
    have h01 := h.entry01_mem
    rw [mul_one] at h01
    exact FractionalIdeal.mul_mem_mul h01 (FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ r⁻¹)
  entry10_mem := by
    rw [(diagBottom'_conj_entries r hr.ne' h.toGL).2.2.1, mul_comm r, ← hspan]
    have h10 := h.entry10_mem
    rw [mul_one] at h10
    exact FractionalIdeal.mul_mem_mul h10 (FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ r)
  entry11_mem := (diagBottom'_conj_entries r hr.ne' h.toGL).2.2.2.symm ▸ h.entry11_mem
  spanSingleton_det_eq :=
    (diagBottom'_conj_det r hr.ne' h.toGL).symm ▸ h.spanSingleton_det_eq

private lemma conjHeckeMat_iff {n : Ideal (𝓞 ℚ)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) {r : ℚ} (hr : 0 < r)
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r = 𝔞.val)
    (h₁ h₂ : _root_.HilbertModular.HeckeMatrix ℚ n ⟨1, one_ne_zero⟩ q) :
    _root_.HilbertModular.HeckeCoset.mk (conjHeckeMat q 𝔞 hr hspan h₁) =
      _root_.HilbertModular.HeckeCoset.mk (conjHeckeMat q 𝔞 hr hspan h₂) ↔
    _root_.HilbertModular.HeckeCoset.mk h₁ = _root_.HilbertModular.HeckeCoset.mk h₂ := by
  rw [_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff,
    _root_.HilbertModular.HeckeCoset.mk_eq_mk_iff]
  let Br := diagBottom' r hr.ne'
  have hmul : (conjHeckeMat q 𝔞 hr hspan h₁).toGL * (conjHeckeMat q 𝔞 hr hspan h₂).toGL⁻¹ =
      Br * (h₁.toGL * h₂.toGL⁻¹) * Br⁻¹ := by
    change (Br * h₁.toGL * Br⁻¹) * (Br * h₂.toGL * Br⁻¹)⁻¹ = _
    group
  rw [hmul]
  set M := h₁.toGL * h₂.toGL⁻¹
  have hdet := diagBottom'_conj_det r hr.ne' M
  have he := diagBottom'_conj_entries r hr.ne' M
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2, hdet, inv_one, mul_one, ← hspan, ← map_inv₀]
  have h01_iff : M.val 0 1 * r⁻¹ ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r⁻¹ ↔
      M.val 0 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    rw [rat_mem_spanSingleton_iff, rat_mem_one_iff']
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, mul_right_cancel₀ (inv_ne_zero hr.ne') hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]⟩
  have h10_iff : r * M.val 1 0 ∈ (n : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r ↔
      M.val 1 0 ∈ (n : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    rw [rat_coeIdeal_eq_spanSingleton', ← map_mul, rat_mem_spanSingleton_iff,
      rat_mem_spanSingleton_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, mul_left_cancel₀ hr.ne' (by linarith)⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
  rw [h01_iff, h10_iff]

private lemma conjHeckeMat_surj {n : Ideal (𝓞 ℚ)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) {r : ℚ} (hr : 0 < r)
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r = 𝔞.val)
    (g : _root_.HilbertModular.HeckeMatrix ℚ n 𝔞 q) :
    ∃ h : _root_.HilbertModular.HeckeMatrix ℚ n ⟨1, one_ne_zero⟩ q,
      conjHeckeMat q 𝔞 hr hspan h = g := by
  let Br := diagBottom' r hr.ne'
  let Br_inv := diagBottom' r⁻¹ (inv_ne_zero hr.ne')
  have hBr_inv : Br⁻¹ = Br_inv := diagBottom'_inv r hr.ne'
  have hBr_inv_inv : Br_inv⁻¹ = Br := by rw [← hBr_inv, inv_inv]
  let hGL := Br_inv * g.toGL * Br_inv⁻¹
  have hdet : Matrix.det hGL.val = Matrix.det g.toGL.val :=
    diagBottom'_conj_det r⁻¹ (inv_ne_zero hr.ne') g.toGL
  have he := diagBottom'_conj_entries r⁻¹ (inv_ne_zero hr.ne') g.toGL
  rw [inv_inv] at he
  have hh01 : hGL.val 0 1 ∈ ((q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1)⁻¹ := by
    rw [he.2.1, mul_one]
    have h01 := g.entry01_mem
    rw [mul_inv, ← hspan, ← map_inv₀] at h01
    have hmul := FractionalIdeal.mul_mem_mul h01 (FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ r)
    rwa [mul_assoc, ← map_mul, inv_mul_cancel₀ hr.ne', map_one, mul_one] at hmul
  have hh10 : hGL.val 1 0 ∈ (n : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1 := by
    rw [he.2.2.1, mul_one, mul_comm r⁻¹]
    have h10 := g.entry10_mem
    rw [← hspan] at h10
    have hmul := FractionalIdeal.mul_mem_mul h10
      (FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ r⁻¹)
    rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hr.ne', map_one, mul_one] at hmul
  refine ⟨⟨hGL, fun σ ↦ hdet ▸ g.det_pos σ, he.1 ▸ g.entry00_mem, hh01, hh10,
    he.2.2.2 ▸ g.entry11_mem, hdet ▸ g.spanSingleton_det_eq⟩, ?_⟩
  ext1
  change Br * (Br_inv * g.toGL * Br_inv⁻¹) * Br⁻¹ = g.toGL
  rw [hBr_inv_inv, ← hBr_inv]
  group

private noncomputable def conjHeckeCosetEquiv {n : Ideal (𝓞 ℚ)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) {r : ℚ} (hr : 0 < r)
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r = 𝔞.val) :
    _root_.HilbertModular.HeckeCoset ℚ n ⟨1, one_ne_zero⟩ q ≃
      _root_.HilbertModular.HeckeCoset ℚ n 𝔞 q :=
  Equiv.ofBijective
    (fun c ↦ _root_.HilbertModular.HeckeCoset.mk (conjHeckeMat q 𝔞 hr hspan c.rep))
    ⟨fun c₁ c₂ heq ↦ by
      have h1 := (conjHeckeMat_iff q 𝔞 hr hspan c₁.rep c₂.rep).mp heq
      rwa [_root_.HilbertModular.HeckeCoset.mk_rep, _root_.HilbertModular.HeckeCoset.mk_rep] at h1,
     fun c ↦ by
      obtain ⟨h, hh⟩ := conjHeckeMat_surj q 𝔞 hr hspan c.rep
      refine ⟨_root_.HilbertModular.HeckeCoset.mk h, ?_⟩
      dsimp only
      have hrep : _root_.HilbertModular.HeckeCoset.mk
          (_root_.HilbertModular.HeckeCoset.mk h).rep =
          _root_.HilbertModular.HeckeCoset.mk h :=
        _root_.HilbertModular.HeckeCoset.mk_rep _
      rw [(conjHeckeMat_iff q 𝔞 hr hspan _ h).mpr hrep, hh,
        _root_.HilbertModular.HeckeCoset.mk_rep]⟩

private lemma heckeOpApply_rat_eq_pos_gen_mul {n : Ideal (𝓞 ℚ)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hqn : ¬ q.asIdeal ∣ n)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n)
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) {r : ℚ} (hr : 0 < r)
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r = 𝔞.val)
    (z : (ℚ →+* ℝ) → UpperHalfPlane) :
    _root_.HilbertModular.heckeOpApply q hqn f 𝔞 z =
      (r : ℂ) * _root_.HilbertModular.heckeOpApply q hqn f ⟨1, one_ne_zero⟩
        (fun _ ↦ scaleUHP' r hr (z (Rat.castHom ℝ))) := by
  let Br := diagBottom' r hr.ne'
  let Br_inv := diagBottom' r⁻¹ (inv_ne_zero hr.ne')
  have hBr_inv_eq : Br⁻¹ = Br_inv := diagBottom'_inv r hr.ne'
  let e := conjHeckeCosetEquiv (n := n) q 𝔞 hr hspan
  let _ : Fintype (_root_.HilbertModular.HeckeCoset ℚ n ⟨1, one_ne_zero⟩ q) :=
    @Fintype.ofFinite _ (_root_.HilbertModular.finite_heckeCoset ℚ n ⟨1, one_ne_zero⟩ q hqn)
  let _ : Fintype (_root_.HilbertModular.HeckeCoset ℚ n 𝔞 q) :=
    Fintype.ofEquiv _ e
  rw [_root_.HilbertModular.heckeOpApply_eq_sum, _root_.HilbertModular.heckeOpApply_eq_sum,
    ← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let h := c.rep
  have hrep_eq : _root_.HilbertModular.HeckeCoset.mk (e c).rep =
      _root_.HilbertModular.HeckeCoset.mk (conjHeckeMat q 𝔞 hr hspan h) :=
    _root_.HilbertModular.HeckeCoset.mk_rep (e c)
  have hslash_rep : _root_.HilbertModular.hilbertWeightTwoSlash (e c).rep.toGL (e c).rep.det_pos
      (f.toFun 𝔞) z =
      _root_.HilbertModular.hilbertWeightTwoSlash (conjHeckeMat q 𝔞 hr hspan h).toGL
        (conjHeckeMat q 𝔞 hr hspan h).det_pos (f.toFun 𝔞) z := by
    rcases (_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff _ _).mp hrep_eq with
      ⟨h00, h01, h10, h11, hdet⟩
    have hγ_pos : ∀ σ : ℚ →+* ℝ,
        0 < σ (Matrix.det ((e c).rep.toGL * (conjHeckeMat q 𝔞 hr hspan h).toGL⁻¹).val) :=
      fun σ ↦ by
        rw [Units.val_mul, Matrix.det_mul, map_mul, Matrix.GeneralLinearGroup.coe_inv,
          Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]
        exact mul_pos ((e c).rep.det_pos σ) (inv_pos.mpr ((conjHeckeMat q 𝔞 hr hspan h).det_pos σ))
    have haa : 𝔞.val * 𝔞.val⁻¹ = 1 := mul_inv_cancel₀ 𝔞.property
    have hinv_slash := f.slash_invariant' 𝔞 𝔞 ⟨1, one_ne_zero⟩
      ((e c).rep.toGL * (conjHeckeMat q 𝔞 hr hspan h).toGL⁻¹) hγ_pos (by simpa using h00)
      (by simpa using h01) (by simpa using h10) (by simpa [haa] using h11)
      (by simpa [haa] using hdet)
    have hsimp : ((e c).rep.toGL * (conjHeckeMat q 𝔞 hr hspan h).toGL⁻¹) *
        (conjHeckeMat q 𝔞 hr hspan h).toGL = (e c).rep.toGL := by group
    have hprod_pos : ∀ σ : ℚ →+* ℝ,
        0 < σ (Matrix.det (((e c).rep.toGL * (conjHeckeMat q 𝔞 hr hspan h).toGL⁻¹) *
          (conjHeckeMat q 𝔞 hr hspan h).toGL).val) := fun σ ↦ by
      rw [hsimp]; exact (e c).rep.det_pos σ
    have hmul := _root_.HilbertModular.hilbertWeightTwoSlash_mul
      ((e c).rep.toGL * (conjHeckeMat q 𝔞 hr hspan h).toGL⁻¹)
      (conjHeckeMat q 𝔞 hr hspan h).toGL hγ_pos (conjHeckeMat q 𝔞 hr hspan h).det_pos
      hprod_pos (f.toFun 𝔞) z
    have hfn_eq : _root_.HilbertModular.hilbertWeightTwoSlash
        ((e c).rep.toGL * (conjHeckeMat q 𝔞 hr hspan h).toGL⁻¹) hγ_pos (f.toFun 𝔞) = f.toFun 𝔞 :=
      funext fun w ↦ (hinv_slash w).symm
    rw [hfn_eq] at hmul
    simpa [hsimp] using hmul
  rw [hslash_rep]
  have hF1 : f.toFun 𝔞 = fun w ↦
      ((fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Br_inv) (w (Rat.castHom ℝ)) := by
    funext w
    rw [rat_toFun_eq_pos_gen_mul f 𝔞 hr hspan w,
      modularSlash_diagBottom' r⁻¹ (inv_pos.mpr hr)]
    simp only [inv_inv, Rat.cast_inv]
    rfl
  have hz_eq : z = fun _ ↦ z (Rat.castHom ℝ) := by
    funext σ; rw [rat_realEmbedding_unique' σ]
  have hL_eval : _root_.HilbertModular.hilbertWeightTwoSlash (conjHeckeMat q 𝔞 hr hspan h).toGL
      (conjHeckeMat q 𝔞 hr hspan h).det_pos (f.toFun 𝔞) z =
      (((fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Br_inv) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (Br * h.toGL * Br⁻¹))
        (z (Rat.castHom ℝ)) := by
    rw [hF1, hz_eq]
    exact hilbertWeightTwoSlash_rat_eq_modularSlash (conjHeckeMat q 𝔞 hr hspan h).toGL
      (conjHeckeMat q 𝔞 hr hspan h).det_pos _ _
  have hR_eval : _root_.HilbertModular.hilbertWeightTwoSlash h.toGL h.det_pos
      (f.toFun ⟨1, one_ne_zero⟩) (fun _ ↦ scaleUHP' r hr (z (Rat.castHom ℝ))) =
      ((fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)]
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) h.toGL)
        (scaleUHP' r hr (z (Rat.castHom ℝ))) := by
    have hfun : f.toFun ⟨1, one_ne_zero⟩ =
        fun w ↦ (fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) (w (Rat.castHom ℝ)) := by
      funext w; congr 1; funext σ; rw [rat_realEmbedding_unique' σ]
    conv_lhs => rw [hfun]
    exact hilbertWeightTwoSlash_rat_eq_modularSlash h.toGL h.det_pos
      (fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) (scaleUHP' r hr (z (Rat.castHom ℝ)))
  rw [hL_eval, hR_eval, ← SlashAction.slash_mul, ← map_mul]
  have hsimp : Br_inv * (Br * h.toGL * Br⁻¹) = h.toGL * Br_inv := by
    rw [← hBr_inv_eq]; group
  rw [hsimp, map_mul, SlashAction.slash_mul, modularSlash_diagBottom' r⁻¹ (inv_pos.mpr hr)]
  simp only [inv_inv, Rat.cast_inv]

/-- **Reverse Hecke eigenform transfer over `ℚ`**: if a classical weight-two trivial-nebentypus
cusp form `g` of level `M` satisfies `T_p g = lam • g` at a prime `p = Ideal.absNorm q.asIdeal`
not dividing `M`, then its Hilbert lift `cuspFormToRat g hgχ` is a Hilbert Hecke eigenform at `q`
with eigenvalue `lam` across all fractional ideal classes. -/
theorem isHeckeEigenformAt_cuspFormToRat {M : ℕ} [NeZero M]
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hgχ : g ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hqM : ¬ q.asIdeal ∣ Ideal.span {(M : 𝓞 ℚ)}) (lam : ℂ)
    (heig : let p : ℕ := Ideal.absNorm q.asIdeal
      have _ : NeZero p := ⟨Ideal.absNorm_eq_zero_iff.not.mpr q.ne_bot⟩
      HeckeRing.GL2.heckeTCuspNat 2 p g = lam • g) :
    _root_.HilbertModular.IsHeckeEigenformAt q hqM lam (cuspFormToRat g hgχ) := by
  let p : ℕ := Ideal.absNorm q.asIdeal
  have hp : p.Prime := rat_heightOne_prime q
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hM_ne : Ideal.span {(M : 𝓞 ℚ)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (NeZero.ne M)
  have _ : NeZero (Ideal.absNorm (Ideal.span {(M : 𝓞 ℚ)})) :=
    ⟨Ideal.absNorm_eq_zero_iff.not.mpr hM_ne⟩
  have hrat_eq : ∀ τ : UpperHalfPlane,
      ratToCuspForm hM_ne (cuspFormToRat g hgχ) τ = g τ := fun τ ↦ by
    rw [ratToCuspForm_apply, cuspFormToRat_apply_one]
  have hunit : ∀ w : UpperHalfPlane,
      _root_.HilbertModular.heckeOpApply q hqM (cuspFormToRat g hgχ) ⟨1, one_ne_zero⟩ (fun _ ↦ w) =
        lam * (cuspFormToRat g hgχ).toFun ⟨(q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
          mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) one_ne_zero⟩ (fun _ ↦ w) := by
    intro w
    let τ := scaleUHP' (p : ℚ) hp_pos w
    have hw : scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ = w := by
      apply UpperHalfPlane.ext
      change (((p : ℚ)⁻¹ : ℚ) : ℂ) * ((((p : ℚ) : ℂ)) * (w : ℂ)) = (w : ℂ)
      rw [Rat.cast_inv, Rat.cast_natCast, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul]
    rw [← hw, heckeOpApply_rat_unit_eq_mul_heckeTCuspNat hM_ne q hqM (cuspFormToRat g hgχ) τ]
    have hnormM : Ideal.absNorm (Ideal.span {(M : 𝓞 ℚ)}) = M := rat_absNorm_span_nat' M
    have hT_eq : (HeckeRing.GL2.heckeTCuspNat 2 p (ratToCuspForm hM_ne (cuspFormToRat g hgχ))) τ =
        (HeckeRing.GL2.heckeTCuspNat 2 p g) τ := by
      have hdiam1 : diamondOpCuspNat 2 p (ratToCuspForm hM_ne (cuspFormToRat g hgχ)) =
          ratToCuspForm hM_ne (cuspFormToRat g hgχ) := by
        have hcop : Nat.Coprime p (Ideal.absNorm (Ideal.span {(M : 𝓞 ℚ)})) :=
          (rat_not_dvd_iff_coprime q _).mp hqM
        rw [diamondOpCuspNat_of_coprime 2 hcop]
        exact (TauCeti.mem_cuspFormCharSpace_one_iff_diamondOpCusp _).mp
          (ratToCuspForm_mem_cuspFormCharSpace_one hM_ne _) (ZMod.unitOfCoprime p hcop)
      have hdiam2 : diamondOpCuspNat 2 p g = g := by
        have hcop : Nat.Coprime p M := by
          rw [← hnormM]; exact (rat_not_dvd_iff_coprime q _).mp hqM
        rw [diamondOpCuspNat_of_coprime 2 hcop]
        exact (TauCeti.mem_cuspFormCharSpace_one_iff_diamondOpCusp _).mp hgχ
          (ZMod.unitOfCoprime p hcop)
      rw [HeckeRing.GL2.coe_heckeTCuspNat_prime 2 hp,
        HeckeRing.GL2.coe_heckeTCuspNat_prime 2 hp, hdiam1, hdiam2]
      have hfn : (ratToCuspForm hM_ne (cuspFormToRat g hgχ) : UpperHalfPlane → ℂ) = g :=
        funext hrat_eq
      rw [hfn]
    rw [hT_eq, heig]
    have hspan_q : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (p : ℚ) =
        (q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
      rw [mul_one, rat_coeIdeal_eq_spanSingleton']
    rw [rat_toFun_eq_pos_gen_mul (cuspFormToRat g hgχ)
      ⟨(q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) one_ne_zero⟩
      hp_pos hspan_q (fun _ ↦ scaleUHP' (p : ℚ)⁻¹ (inv_pos.mpr hp_pos) τ)]
    rw [hw, cuspFormToRat_apply_one]
    have hτ : UpperHalfPlane.mk ((((p : ℚ) : ℂ)) * (w : ℂ)) (by
        rw [show (((p : ℚ) : ℂ)) = (((p : ℚ) : ℝ) : ℂ) by norm_cast, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by exact_mod_cast hp_pos) w.im_pos) = τ := rfl
    rw [hτ, Rat.cast_natCast]
    change (p : ℂ) * (lam * g τ) = lam * ((p : ℂ) * g τ)
    ring
  rw [_root_.HilbertModular.isHeckeEigenformAt_iff]
  intro 𝔞 z
  obtain ⟨r, hr, hspan⟩ := rat_fractionalIdeal_exists_pos_generator' 𝔞.val 𝔞.property
  rw [heckeOpApply_rat_eq_pos_gen_mul q hqM (cuspFormToRat g hgχ) 𝔞 hr hspan z,
    hunit (scaleUHP' r hr (z (Rat.castHom ℝ)))]
  have hspan_qa : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((p : ℚ) * r) =
      (q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val := by
    rw [rat_coeIdeal_eq_spanSingleton', ← hspan, map_mul]
  have hspan_q : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (p : ℚ) =
      (q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1 := by
    rw [mul_one, rat_coeIdeal_eq_spanSingleton']
  rw [rat_toFun_eq_pos_gen_mul (cuspFormToRat g hgχ)
      ⟨(q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1, _⟩ hp_pos hspan_q,
    rat_toFun_eq_pos_gen_mul (cuspFormToRat g hgχ)
      ⟨(q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val, _⟩ (mul_pos hp_pos hr) hspan_qa]
  rw [cuspFormToRat_apply_one, cuspFormToRat_apply_one]
  have hpt : UpperHalfPlane.mk ((((p : ℚ) : ℂ)) * (scaleUHP' r hr (z (Rat.castHom ℝ)) : ℂ)) (by
        rw [show (((p : ℚ) : ℂ)) = (((p : ℚ) : ℝ) : ℂ) by norm_cast, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by exact_mod_cast hp_pos) (scaleUHP' r hr (z (Rat.castHom ℝ))).im_pos) =
      UpperHalfPlane.mk ((((p : ℚ) * r : ℚ) : ℂ) * (z (Rat.castHom ℝ) : ℂ)) (by
        rw [show (((p : ℚ) * r : ℚ) : ℂ) = ((((p : ℚ) * r : ℚ) : ℝ) : ℂ) by norm_cast,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by exact_mod_cast mul_pos hp_pos hr) (z (Rat.castHom ℝ)).im_pos) := by
    apply UpperHalfPlane.ext
    change (((p : ℚ) : ℂ)) * ((r : ℂ) * (z (Rat.castHom ℝ) : ℂ)) =
      (((p : ℚ) * r : ℚ) : ℂ) * (z (Rat.castHom ℝ) : ℂ)
    push_cast; ring
  rw [hpt]; push_cast; ring

end PaperLib.HilbertModular
