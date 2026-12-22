/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.HilbertCuspForm
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Associated

import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Shimura Ideal Fourier Coefficients and Rational Hilbert-to-Classical Modularity Correspondence

This module defines Shimura's ideal-indexed Fourier coefficients for parallel weight-two Hilbert
cusp forms over an arbitrary totally real number field $K$, introduces strong Hilbert modularity
for elliptic curves over $K$ (encoding full Euler-factor equality at every finite place, good and
bad), and proves under standard Lean axioms the correspondence over $\mathbb{Q}$ between parallel
weight-two Hilbert cusp forms and classical weight-two trivial-nebentypus cusp forms for
$\Gamma_0(N)$.

## Main definitions

- `PaperLib.HilbertModular.fourierCoeff`: Shimura's ideal-indexed Fourier coefficient $c(I, f)$
  of a parallel weight-two Hilbert cusp form at any nonzero integral ideal $I \subseteq
  \mathcal{O}_K$.
- `PaperLib.HilbertModular.IsStronglyHilbertModular`: existence of a rational-coefficient
  weight-two Hilbert newform at the algorithmic conductor whose Hecke eigenvalues and ideal
  Fourier coefficients match the local Frobenius traces of $W$ at every height-one prime.
- `PaperLib.HilbertModular.ratToCuspForm`: restriction of a parallel weight-two Hilbert cusp
  form over $\mathbb{Q}$ of nonzero level $\mathfrak{n}$ to a classical weight-two cusp form for
  $\Gamma_1(N)$ ($N = \mathrm{N}(\mathfrak{n})$).
- `PaperLib.HilbertModular.cuspFormToRat`: lifting a classical weight-two trivial-nebentypus cusp
  form for $\Gamma_0(M)$ to a parallel weight-two Hilbert cusp form over $\mathbb{Q}$ of ideal
  level $(M)$.

## Main results

- `PaperLib.HilbertModular.fourierCoeff_def`, `PaperLib.HilbertModular.fourierCoeff_zero`:
  definitional formula and vanishing at zero for ideal Fourier coefficients.
- `PaperLib.HilbertModular.isStronglyHilbertModular_def`,
  `PaperLib.HilbertModular.isStronglyHilbertModular_iff`,
  `PaperLib.HilbertModular.IsStronglyHilbertModular.isHilbertModular`: definitional
  characterization of strong Hilbert modularity and implication to `HilbertModular`.
- `PaperLib.HilbertModular.hilbertWeightTwoSlash_rat_eq_modularSlash`,
  `PaperLib.HilbertModular.ratToCuspForm_apply`,
  `PaperLib.HilbertModular.ratToCuspForm_mem_cuspFormCharSpace_one`,
  `PaperLib.HilbertModular.rat_toFun_eq_pos_gen_mul`,
  `PaperLib.HilbertModular.ratToCuspForm_ne_zero`,
  `PaperLib.HilbertModular.cuspFormToRat_apply_one`,
  `PaperLib.HilbertModular.cuspFormToRat_ne_zero`: slash compatibility, trivial nebentypus,
  component scaling, and non-vanishing for the rational Hilbert-to-classical correspondence.

## References

- G. Shimura, *The special values of the zeta functions associated with Hilbert modular forms*,
  Duke Math. J. 45 (1978), 637–679, Proposition 2.2, DOI: 10.1215/S0012-7094-78-04529-5.
- H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de Hilbert*,
  Ann. Sci. École Norm. Sup. (4) 19 (1986), 409–468, DOI: 10.24033/asens.1512.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, New York, 2005, Chapter 5, ISBN: 978-0-387-23229-4.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm NumberField nonZeroDivisors

universe u

namespace PaperLib.HilbertModular

/-! ### 1. Shimura Ideal Fourier Coefficients and Strong Hilbert Modularity -/

private lemma idealUpperHalfPoint_im_pos {K : Type u} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (x : Module.Free.ChooseBasisIndex ℤ I → ℝ) (σ : K →+* ℝ) :
    0 < ((∑ j, (x j : ℂ) *
      ((σ (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 K) : K) : ℝ) : ℂ)) + Complex.I).im := by
  have him : (∑ j : Module.Free.ChooseBasisIndex ℤ I,
      (x j : ℂ) * ((σ (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 K) : K) : ℝ) : ℂ)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_im]
  rw [Complex.add_im, him, Complex.I_im, zero_add]
  exact zero_lt_one

private noncomputable def idealUpperHalfPoint {K : Type u} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (x : Module.Free.ChooseBasisIndex ℤ I → ℝ) :
    (K →+* ℝ) → UpperHalfPlane :=
  fun σ ↦ UpperHalfPlane.mk
    ((∑ j, (x j : ℂ) *
      ((σ (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 K) : K) : ℝ) : ℂ)) + Complex.I)
    (idealUpperHalfPoint_im_pos I x σ)

private lemma continuous_idealUpperHalfPoint {K : Type u} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) : Continuous (idealUpperHalfPoint (K := K) I) := by
  refine continuous_pi fun σ ↦ Continuous.upperHalfPlaneMk ?_ _
  refine Continuous.add (continuous_finsetSum Finset.univ fun j _ ↦ ?_) continuous_const
  exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const

private noncomputable def fourierCoeffComponent {K : Type u} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : {𝔞 : FractionalIdeal (𝓞 K)⁰ K // 𝔞 ≠ 0} :=
  ⟨(I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K),
    mul_ne_zero (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hI))
      (FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K)))⟩

private noncomputable def fourierCoeffIntegrand {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm K n)
    (x : Module.Free.ChooseBasisIndex ℤ I → ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
      ∑ j, (x j : ℂ) *
        (Algebra.trace ℤ (𝓞 K) ((Module.Free.chooseBasis ℤ I j : I) : 𝓞 K) : ℂ)) *
    f.toFun (fourierCoeffComponent I hI) (idealUpperHalfPoint I x)

private lemma continuous_fourierCoeffIntegrand {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm K n) :
    Continuous (fourierCoeffIntegrand I hI f) := by
  refine Continuous.mul ?_ ((f.continuous (fourierCoeffComponent I hI)).comp
    (continuous_idealUpperHalfPoint I))
  refine Complex.continuous_exp.comp (Continuous.mul continuous_const ?_)
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const

private lemma integrableOn_fourierCoeffIntegrand {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm K n) :
    MeasureTheory.IntegrableOn (fourierCoeffIntegrand I hI f)
      (Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ I ↦ Set.Icc (0 : ℝ) 1) :=
  (continuous_fourierCoeffIntegrand I hI f).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The normalized ideal Fourier coefficient $c(I, f)$ of a parallel weight-two Hilbert cusp form
at any nonzero integral ideal $I \subseteq \mathcal{O}_K$, extracted at the fractional ideal
component $I^{-1} \mathfrak{d}_K$ by integrating over a fundamental domain $[0, 1]^{[K:\mathbb{Q}]}$
for $I$ and scaling by $N(I) |\mathrm{disc}(K)|^{-1} e^{2\pi [K:\mathbb{Q}]}$ (Shimura 1978,
*Duke Math. J.* 45, Prop. 2.2). -/
noncomputable def fourierCoeff {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    _root_.HilbertModular.WeightTwoCuspForm K n →ₗ[ℂ] ℂ where
  toFun f :=
    (Ideal.absNorm I : ℂ) * ((NumberField.discr K).natAbs : ℂ)⁻¹ *
      (Real.exp (2 * Real.pi * (Module.finrank ℚ K : ℝ)) : ℂ) *
      ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ I ↦ Set.Icc (0 : ℝ) 1,
        fourierCoeffIntegrand I hI f x
  map_add' f g := by
    have hadd : ∀ x, fourierCoeffIntegrand I hI (f + g) x =
        fourierCoeffIntegrand I hI f x + fourierCoeffIntegrand I hI g x := fun x ↦ by
      simp [fourierCoeffIntegrand, mul_add]
    simp_rw [hadd]
    rw [MeasureTheory.integral_add (integrableOn_fourierCoeffIntegrand I hI f)
      (integrableOn_fourierCoeffIntegrand I hI g), mul_add]
  map_smul' c f := by
    have hsmul : ∀ x, fourierCoeffIntegrand I hI (c • f) x =
        c • fourierCoeffIntegrand I hI f x := fun x ↦ by
      simp only [fourierCoeffIntegrand, _root_.HilbertModular.WeightTwoCuspForm.smul_toFun,
        smul_eq_mul]
      ring
    simp_rw [hsmul]
    rw [MeasureTheory.integral_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- Definitional formula for `PaperLib.HilbertModular.fourierCoeff`. -/
theorem fourierCoeff_def {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (fourierCoeff (K := K) (n := n) I hI :
        _root_.HilbertModular.WeightTwoCuspForm K n → ℂ) = fun f ↦
      (Ideal.absNorm I : ℂ) * ((NumberField.discr K).natAbs : ℂ)⁻¹ *
        (Real.exp (2 * Real.pi * (Module.finrank ℚ K : ℝ)) : ℂ) *
        ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ I ↦ Set.Icc (0 : ℝ) 1,
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j, (x j : ℂ) *
              (Algebra.trace ℤ (𝓞 K) ((Module.Free.chooseBasis ℤ I j : I) : 𝓞 K) : ℂ)) *
          f.toFun ⟨(I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
              (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K),
            mul_ne_zero (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hI))
              (FractionalIdeal.coeIdeal_ne_zero.mpr
                (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K)))⟩
            (fun σ ↦ UpperHalfPlane.mk
              ((∑ j, (x j : ℂ) *
                ((σ (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 K) : K) : ℝ) : ℂ)) + Complex.I)
              (by
                have him : (∑ j : Module.Free.ChooseBasisIndex ℤ I,
                    (x j : ℂ) *
                      ((σ (((Module.Free.chooseBasis ℤ I j : I) : 𝓞 K) : K) : ℝ) : ℂ)).im =
                    0 := by
                  rw [Complex.im_sum]
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  rw [← Complex.ofReal_mul, Complex.ofReal_im]
                rw [Complex.add_im, him, Complex.I_im, zero_add]
                exact zero_lt_one)) := by
  rfl

/-- The ideal Fourier coefficient of the zero Hilbert cusp form is `0`. -/
@[simp]
theorem fourierCoeff_zero {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    fourierCoeff (K := K) (n := n) I hI 0 = 0 :=
  map_zero _

/-- An elliptic curve `W` over a totally real number field `K` is strongly Hilbert modular if
there exists a normalized weight-two Hilbert cuspidal newform `f` over `K` at the exact
algorithmic conductor `W.algorithmicConductor (𝓞 K)` with rational coefficient field
`f.coeffField = ⊥` whose Hecke eigenvalues and ideal Fourier coefficients match the local
Frobenius traces of `W` at every finite place `v` (good and bad). -/
def IsStronglyHilbertModular (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (W : WeierstrassCurve K) [W.IsElliptic] : Prop :=
  ∃ f : _root_.HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)),
    f.coeffField = ⊥ ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
          (f.heckeEigenvalue v : f.coeffField) ∧
        fourierCoeff v.asIdeal v.ne_bot f.toCuspForm =
          (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
              (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℂ)

/-- Definitional unfolding of `PaperLib.HilbertModular.IsStronglyHilbertModular`. -/
theorem isStronglyHilbertModular_def (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (W : WeierstrassCurve K) [W.IsElliptic] :
    IsStronglyHilbertModular K W ↔
      ∃ f : _root_.HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)),
        f.coeffField = ⊥ ∧
          ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
            ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
              (f.heckeEigenvalue v : f.coeffField) ∧
            fourierCoeff v.asIdeal v.ne_bot f.toCuspForm =
              (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                  (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℂ) :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.HilbertModular.IsStronglyHilbertModular`. -/
@[grind =]
theorem isStronglyHilbertModular_iff (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (W : WeierstrassCurve K) [W.IsElliptic] :
    IsStronglyHilbertModular K W ↔
      ∃ f : _root_.HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)),
        f.coeffField = ⊥ ∧
          ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
            ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
              (f.heckeEigenvalue v : f.coeffField) ∧
            fourierCoeff v.asIdeal v.ne_bot f.toCuspForm =
              (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                  (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℂ) :=
  Iff.rfl

/-- Every strongly Hilbert modular elliptic curve over a totally real number field is Hilbert
modular in the good-prime Frobenius-trace sense `WeierstrassCurve.IsHilbertModular`. -/
theorem IsStronglyHilbertModular.isHilbertModular {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {W : WeierstrassCurve K} [W.IsElliptic]
    (h : IsStronglyHilbertModular K W) : W.IsHilbertModular K := by
  obtain ⟨f, hbot, hall⟩ := h
  rw [WeierstrassCurve.isHilbertModular_iff]
  refine ⟨f, hbot, fun v hvn ↦ ?_⟩
  have hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal) := by
    by_contra hbad
    exact hvn ((W.dvd_algorithmicConductor_iff v).mpr hbad)
  exact ⟨hgood, (hall v).1⟩

/-! ### 2. Rational Embedding and Ideal Helpers -/

private lemma rat_realEmbedding_unique (σ : ℚ →+* ℝ) : σ = Rat.castHom ℝ := by
  ext x
  simp

private lemma rat_algebraMap_ringOfIntegers (x : 𝓞 ℚ) :
    algebraMap (𝓞 ℚ) ℚ x = (Rat.ringOfIntegersEquiv x : ℚ) := by
  have hx : x = (Rat.ringOfIntegersEquiv x : 𝓞 ℚ) := by
    apply Rat.ringOfIntegersEquiv.injective
    simp
  conv_lhs => rw [hx]
  simp

private lemma rat_ideal_eq_span_absNorm (I : Ideal (𝓞 ℚ)) :
    I = Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv
  let J : Ideal ℤ := I.map e.toRingHom
  have hJ : Ideal.span {(Ideal.absNorm J : ℤ)} = J := Int.ideal_span_absNorm_eq_self J
  have hnorm : Ideal.absNorm J = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    have hq : (𝓞 ℚ ⧸ I) ≃+* (ℤ ⧸ J) := Ideal.quotientEquiv I J e rfl
    exact Nat.card_congr hq.symm.toEquiv
  have hI : I = J.map e.symm.toRingHom := by
    simp only [J, Ideal.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id (𝓞 ℚ) := by
      ext x; simp
    rw [hcomp, Ideal.map_id]
  have he : e.symm.toRingHom (Ideal.absNorm I : ℤ) = ((Ideal.absNorm I : ℕ) : 𝓞 ℚ) := by
    apply e.injective
    simp [e]
  calc
    I = J.map e.symm.toRingHom := hI
    _ = (Ideal.span {(Ideal.absNorm J : ℤ)}).map e.symm.toRingHom := by rw [hJ]
    _ = (Ideal.span {(Ideal.absNorm I : ℤ)}).map e.symm.toRingHom := by rw [hnorm]
    _ = Ideal.span {e.symm.toRingHom (Ideal.absNorm I : ℤ)} := by
      rw [Ideal.map_span, Set.image_singleton]
    _ = Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 ℚ)} := by rw [he]

private lemma rat_absNorm_span_nat (m : ℕ) :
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

private lemma rat_mem_one_iff (x : ℚ) :
    x ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ k : ℤ, x = (k : ℚ) := by
  rw [FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩
    rw [← ha, rat_algebraMap_ringOfIntegers]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), by simp⟩

private lemma rat_coeIdeal_eq_spanSingleton (I : Ideal (𝓞 ℚ)) :
    (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((Ideal.absNorm I : ℕ) : ℚ) := by
  conv_lhs => rw [rat_ideal_eq_span_absNorm I]
  rw [FractionalIdeal.coeIdeal_span_singleton]
  simp

private lemma rat_mem_coeIdeal_iff (I : Ideal (𝓞 ℚ)) (x : ℚ) :
    x ∈ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ k : ℤ, x = (Ideal.absNorm I : ℚ) * (k : ℚ) := by
  rw [rat_coeIdeal_eq_spanSingleton, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩
    rw [← ha, Algebra.smul_def, rat_algebraMap_ringOfIntegers, mul_comm]
  · rintro ⟨k, rfl⟩
    refine ⟨(k : 𝓞 ℚ), ?_⟩
    rw [Algebra.smul_def, mul_comm]
    simp

private lemma rat_fractionalIdeal_exists_pos_generator (𝔞 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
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
    exact mul_left_cancel₀ ((FractionalIdeal.spanSingleton_eq_zero_iff).not.mpr hd_ne) hmul
  have hq0_ne : q₀ ≠ 0 := fun h0 ↦ h𝔞 (by rw [h0, map_zero] at hspan_q0; exact hspan_q0.symm)
  rcases lt_or_gt_of_ne hq0_ne with hlt | hgt
  · refine ⟨-q₀, neg_pos.mpr hlt, ?_⟩
    have hneg : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (-q₀) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ :=
      FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩
    exact hneg.trans hspan_q0
  · exact ⟨q₀, hgt, hspan_q0⟩

private lemma rat_fractionalIdeal_pos_generator_unique {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₁ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₂) :
    q₁ = q₂ := by
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h
  have hu_int : algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) = 1 ∨ algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) = -1 := by
    have hunit : IsUnit (Rat.ringOfIntegersEquiv (u : 𝓞 ℚ)) :=
      (u.map Rat.ringOfIntegersEquiv.toMonoidHom).isUnit
    rcases Int.isUnit_iff.mp hunit with h1 | hm1
    · left; rw [rat_algebraMap_ringOfIntegers, h1]; simp
    · right; rw [rat_algebraMap_ringOfIntegers, hm1]; simp
  have hmul : algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) * q₁ = q₂ := by
    rwa [Units.smul_def, Algebra.smul_def] at hu
  rcases hu_int with h1 | hm1
  · rw [h1, one_mul] at hmul; exact hmul
  · rw [hm1, neg_one_mul] at hmul; linarith

/-! ### 3. Weight-Two Slash Identification, Restriction `ratToCuspForm`, and Lift `cuspFormToRat` -/

private lemma map_ratCast_det (g : GL (Fin 2) ℚ) :
    (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val =
      (Rat.castHom ℝ) (Matrix.det g.val) := by
  change ((Rat.castHom ℝ).mapMatrix g.val).det = (Rat.castHom ℝ) g.val.det
  rw [← RingHom.map_det]

/-- Over `ℚ`, the parallel weight-two Hilbert slash action coincides with Mathlib's classical
weight-two modular slash action. -/
theorem hilbertWeightTwoSlash_rat_eq_modularSlash
    (g : GL (Fin 2) ℚ) (hg : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val))
    (F : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    _root_.HilbertModular.hilbertWeightTwoSlash g hg (fun z ↦ F (z (Rat.castHom ℝ)))
        (fun _ ↦ τ) =
      (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g) τ := by
  have hdet_eq : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val =
      (Rat.castHom ℝ) (Matrix.det g.val) := map_ratCast_det g
  have hdet_pos : 0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val := by
    rw [hdet_eq]; exact hg (Rat.castHom ℝ)
  have hσ_id : UpperHalfPlane.σ (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left_iff]
    exact fun hnot ↦ absurd hdet_pos hnot
  have _ : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
  rw [_root_.HilbertModular.hilbertWeightTwoSlash_apply, ModularForm.slash_apply,
    Fintype.prod_unique, rat_realEmbedding_unique default, hσ_id, ContinuousAlgEquiv.refl_apply,
    abs_of_pos hdet_pos]
  have hdenom :
      (((Rat.castHom ℝ) (g.val 1 0) : ℂ) * (τ : ℂ) + ((Rat.castHom ℝ) (g.val 1 1) : ℂ))⁻¹ ^ 2 =
        (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g) τ : ℂ) ^
          (-2 : ℤ) := by
    simp [UpperHalfPlane.denom, _root_.zpow_neg, inv_pow]
  rw [hdet_eq, hdenom]
  simp only [show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
  ring

private lemma rat_slash_invariant_gamma0 {n : Ideal (𝓞 ℚ)}
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 (Ideal.absNorm n)) :
    (fun τ : UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ γ =
      fun τ : UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ) := by
  let γℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
  have hγℚ_det : Matrix.det γℚ.val = 1 := by
    rw [show γℚ = Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change ((Int.castRingHom ℚ).mapMatrix γ.val).det = 1
    rw [← RingHom.map_det, γ.det_coe, map_one]
  have hγℚ_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det γℚ.val) := fun σ ↦ by
    rw [hγℚ_det, map_one]; exact zero_lt_one
  have hmem_int : ∀ z : ℤ, (z : ℚ) ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := fun z ↦
    (rat_mem_one_iff (z : ℚ)).mpr ⟨z, rfl⟩
  have h00 : γℚ.val 0 0 ∈ (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}).val⁻¹ := by
    rw [inv_one]; simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 0 0)
  have h01 : γℚ.val 0 1 ∈ ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1)⁻¹ := by
    rw [mul_one, inv_one]
    simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 0 1)
  have h10 : γℚ.val 1 0 ∈ (n : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 := by
    rw [inv_one, mul_one, mul_one, rat_mem_coeIdeal_iff]
    have hdvd : ((Ideal.absNorm n : ℕ) : ℤ) ∣ γ 1 0 := by
      have h0 := Gamma0_mem.mp hγ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (Ideal.absNorm n)).mp h0
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : γℚ.val 1 0 = (γ 1 0 : ℚ) := by simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [this, hk]
    push_cast
    rfl
  have h11 : γℚ.val 1 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * 1⁻¹ := by
    rw [inv_one, mul_one, mul_one]
    simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 1 1)
  have hdet : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det γℚ.val) =
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * 1⁻¹ := by
    rw [hγℚ_det, map_one, inv_one, mul_one, mul_one, mul_one]
  ext τ
  have hinv := f.slash_invariant' ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩
    γℚ hγℚ_pos h00 h01 h10 h11 hdet (fun _ ↦ τ)
  have hmap : Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γℚ =
      Matrix.SpecialLinearGroup.mapGL ℝ γ := by
    ext i j
    simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hfun : (fun z : (ℚ →+* ℝ) → UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ z) =
      fun z ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ z (Rat.castHom ℝ)) := by
    funext z
    congr 1
    funext σ
    rw [rat_realEmbedding_unique σ]
  rw [← hmap, ← hilbertWeightTwoSlash_rat_eq_modularSlash γℚ hγℚ_pos
    (fun w ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ w)) τ, ← hfun]
  exact hinv.symm

/-- Restricts a parallel weight-two Hilbert cusp form over `ℚ` of nonzero level `n` to a classical
weight-two cusp form for `Γ₁(N)` (`N = Ideal.absNorm n`). -/
noncomputable def ratToCuspForm {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n) :
    CuspForm ((Gamma1 (Ideal.absNorm n)).map (mapGL ℝ)) 2 where
  toFun τ := f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    exact rat_slash_invariant_gamma0 f (Gamma0_mem.mpr ((Gamma1_mem _ _).mp hγ).2.2)
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    let constMap : ℂ →L[ℂ] ((ℚ →+* ℝ) → ℂ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    refine (f.holomorphic' ⟨1, one_ne_zero⟩).comp constMap.differentiable.differentiableOn ?_
    intro z hz
    rw [_root_.HilbertModular.mem_upperHalfProd_iff]
    intro σ
    simpa [constMap] using Set.mem_ofPred_eq.mp hz
  zero_at_cusps' := by
    have _ : NeZero (Ideal.absNorm n) := ⟨Ideal.absNorm_eq_zero_iff.not.mpr hn⟩
    intro c hc
    have hSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hSL
    rw [OnePoint.isZeroAt_iff
      (rfl : Matrix.SpecialLinearGroup.mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ) = _),
      UpperHalfPlane.isZeroAtImInfty_iff]
    intro ε hε
    let γℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
    have hγℚ_det : Matrix.det γℚ.val = 1 := by
      rw [show γℚ = Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      change ((Int.castRingHom ℚ).mapMatrix γ.val).det = 1
      rw [← RingHom.map_det, γ.det_coe, map_one]
    have hγℚ_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det γℚ.val) := fun σ ↦ by
      rw [hγℚ_det, map_one]; exact zero_lt_one
    obtain ⟨A, hA⟩ := f.cuspidal' ⟨1, one_ne_zero⟩ γℚ hγℚ_pos ε hε
    refine ⟨A, fun z hz ↦ ?_⟩
    have hmap : Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γℚ =
        Matrix.SpecialLinearGroup.mapGL ℝ γ := by
      ext i j
      simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    have hfun : (fun w : (ℚ →+* ℝ) → UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ w) =
        fun w ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ w (Rat.castHom ℝ)) := by
      funext w; congr 1; funext σ; rw [rat_realEmbedding_unique σ]
    have heq := hilbertWeightTwoSlash_rat_eq_modularSlash γℚ hγℚ_pos
      (fun w ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ w)) z
    rw [hmap] at heq
    rw [← heq, ← hfun]
    exact hA (fun _ ↦ z) (fun _ ↦ hz)

/-- Pointwise evaluation formula for `PaperLib.HilbertModular.ratToCuspForm`. -/
theorem ratToCuspForm_apply {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n) (τ : UpperHalfPlane) :
    ratToCuspForm hn f τ = f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ) := by
  rfl

/-- Every rational Hilbert cusp form restricts to a classical cusp form of trivial nebentypus. -/
theorem ratToCuspForm_mem_cuspFormCharSpace_one {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n) :
    ratToCuspForm hn f ∈ cuspFormCharSpace (N := Ideal.absNorm n) 2 (1 : (ZMod _)ˣ →* ℂˣ) := by
  rw [TauCeti.mem_cuspFormCharSpace_one_iff]
  rintro - ⟨γ, hγ, rfl⟩
  exact rat_slash_invariant_gamma0 f hγ

private noncomputable def diagBottom (q : ℚ) (hq : q ≠ 0) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, q] (by
    rw [Matrix.det_fin_two]; simp [hq])

private lemma diagBottom_det (q : ℚ) (hq : q ≠ 0) :
    Matrix.det (diagBottom q hq).val = q := by
  change Matrix.det !![(1 : ℚ), 0; 0, q] = q
  rw [Matrix.det_fin_two]
  simp

private lemma diagBottom_pos {q : ℚ} (hq : 0 < q) :
    ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det (diagBottom q hq.ne').val) := fun σ ↦ by
  rw [rat_realEmbedding_unique σ, diagBottom_det]
  simpa using hq

/-- Scaling law relating any fractional-ideal component of a rational weight-two Hilbert cusp form
to its unit component via the unique positive generator of the fractional ideal. -/
theorem rat_toFun_eq_pos_gen_mul {n : Ideal (𝓞 ℚ)}
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ n)
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) {q : ℚ} (hq : 0 < q)
    (hq_span : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞.val)
    (z : (ℚ →+* ℝ) → UpperHalfPlane) :
    f.toFun 𝔞 z = (q : ℂ) *
      f.toFun ⟨1, one_ne_zero⟩
        (fun _ ↦ UpperHalfPlane.mk ((q : ℂ) * (z (Rat.castHom ℝ) : ℂ)) (by
          rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos (by exact_mod_cast hq) (z (Rat.castHom ℝ)).im_pos)) := by
  have hq_ne : q ≠ 0 := hq.ne'
  let g := diagBottom q⁻¹ (inv_ne_zero hq_ne)
  have hg_det : Matrix.det g.val = q⁻¹ := diagBottom_det q⁻¹ (inv_ne_zero hq_ne)
  have hg_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val) := diagBottom_pos (inv_pos.mpr hq)
  have h00 : g.val 0 0 ∈ (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}).val⁻¹ := by
    change (1 : ℚ) ∈ _; rw [inv_one]; exact FractionalIdeal.one_mem_one _
  have h01 : g.val 0 1 ∈ ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val)⁻¹ :=
    FractionalIdeal.zero_mem _
  have h10 : g.val 1 0 ∈ (n : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 :=
    FractionalIdeal.zero_mem _
  have ha_inv : (𝔞.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q⁻¹ := by
    rw [← hq_span, map_inv₀]
  have h11 : g.val 1 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * (𝔞.val)⁻¹ := by
    change q⁻¹ ∈ _; rw [inv_one, one_mul, one_mul, ha_inv]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ q⁻¹
  have hdet : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det g.val) =
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * (𝔞.val)⁻¹ := by
    rw [inv_one, one_mul, one_mul, one_mul, hg_det, ha_inv]
  have hinv := f.slash_invariant' ⟨1, one_ne_zero⟩ 𝔞 ⟨1, one_ne_zero⟩
    g hg_pos h00 h01 h10 h11 hdet z
  have _ : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
  rw [hinv, _root_.HilbertModular.hilbertWeightTwoSlash_apply, Fintype.prod_unique,
    rat_realEmbedding_unique default, hg_det]
  have hcoeff : ((Rat.castHom ℝ q⁻¹ : ℂ) *
      (((Rat.castHom ℝ (g.val 1 0) : ℂ) * (z (Rat.castHom ℝ) : ℂ) +
        (Rat.castHom ℝ (g.val 1 1) : ℂ))⁻¹) ^ 2) = (q : ℂ) := by
    have h10' : g.val 1 0 = 0 := rfl
    have h11' : g.val 1 1 = q⁻¹ := rfl
    rw [h10', h11']
    simp only [map_zero, Complex.ofReal_zero, zero_mul, zero_add, map_inv₀, eq_ratCast,
      Complex.ofReal_inv, Complex.ofReal_ratCast, inv_inv]
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq_ne
    field_simp [hqc]
  rw [hcoeff]
  congr 1
  congr 1
  funext σ
  rw [rat_realEmbedding_unique σ]
  apply UpperHalfPlane.ext
  have hdet_g : 0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val := by
    rw [map_ratCast_det]; exact hg_pos (Rat.castHom ℝ)
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet_g]
  have h00' : g.val 0 0 = 1 := rfl
  have h01' : g.val 0 1 = 0 := rfl
  have h10' : g.val 1 0 = 0 := rfl
  have h11' : g.val 1 1 = q⁻¹ := rfl
  have hnum : (UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)
      (z (Rat.castHom ℝ)) : ℂ) = (z (Rat.castHom ℝ) : ℂ) := by
    simp [UpperHalfPlane.num, h00', h01']
  have hden : (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)
      (z (Rat.castHom ℝ)) : ℂ) = ((q : ℂ))⁻¹ := by
    simp [UpperHalfPlane.denom, h10', h11']
  rw [hnum, hden, div_inv_eq_mul, mul_comm]

/-- Restriction `ratToCuspForm` preserves non-vanishing. -/
theorem ratToCuspForm_ne_zero {n : Ideal (𝓞 ℚ)} (hn : n ≠ ⊥)
    {f : _root_.HilbertModular.WeightTwoCuspForm ℚ n} (hf : f ≠ 0) :
    ratToCuspForm hn f ≠ 0 := by
  intro h0
  apply hf
  ext 𝔞 z
  obtain ⟨q, hq_pos, hq_span⟩ := rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property
  rw [rat_toFun_eq_pos_gen_mul f 𝔞 hq_pos hq_span z]
  have hval := congrArg (fun F : CuspForm ((Gamma1 (Ideal.absNorm n)).map (mapGL ℝ)) 2 ↦
    F (UpperHalfPlane.mk ((q : ℂ) * (z (Rat.castHom ℝ) : ℂ)) (by
      rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (by exact_mod_cast hq_pos) (z (Rat.castHom ℝ)).im_pos))) h0
  change (q : ℂ) * ratToCuspForm hn f _ = 0
  rw [show ratToCuspForm hn f _ = 0 from hval, mul_zero]

private noncomputable def posGen (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) : ℚ :=
  (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property).choose

private lemma posGen_pos (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) : 0 < posGen 𝔞 :=
  (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property).choose_spec.1

private lemma posGen_span (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) :
    FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (posGen 𝔞) = 𝔞.val :=
  (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property).choose_spec.2

private lemma posGen_eq_of_span {𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}} {q : ℚ}
    (hq : 0 < q) (h : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞.val) :
    posGen 𝔞 = q :=
  rat_fractionalIdeal_pos_generator_unique (posGen_pos 𝔞) hq ((posGen_span 𝔞).trans h.symm)

private noncomputable def scaleUHP (q : ℚ) (hq : 0 < q) (τ : UpperHalfPlane) : UpperHalfPlane :=
  UpperHalfPlane.mk ((q : ℂ) * (τ : ℂ)) (by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hq) τ.im_pos)

private lemma diagBottom_inv_smul (q : ℚ) (hq : 0 < q) (τ : UpperHalfPlane) :
    Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (diagBottom q⁻¹ (inv_ne_zero hq.ne')) • τ =
      scaleUHP q hq τ := by
  apply UpperHalfPlane.ext
  have hdet : 0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom q⁻¹ (inv_ne_zero hq.ne'))).det.val := by
    rw [map_ratCast_det]; exact diagBottom_pos (inv_pos.mpr hq) (Rat.castHom ℝ)
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  have h00 : (diagBottom q⁻¹ (inv_ne_zero hq.ne')).val 0 0 = 1 := rfl
  have h01 : (diagBottom q⁻¹ (inv_ne_zero hq.ne')).val 0 1 = 0 := rfl
  have h10 : (diagBottom q⁻¹ (inv_ne_zero hq.ne')).val 1 0 = 0 := rfl
  have h11 : (diagBottom q⁻¹ (inv_ne_zero hq.ne')).val 1 1 = q⁻¹ := rfl
  have hnum : (UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom q⁻¹ (inv_ne_zero hq.ne'))) τ : ℂ) = (τ : ℂ) := by
    simp [UpperHalfPlane.num, h00, h01]
  have hden : (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom q⁻¹ (inv_ne_zero hq.ne'))) τ : ℂ) = ((q : ℂ))⁻¹ := by
    simp [UpperHalfPlane.denom, h10, h11]
  rw [hnum, hden, div_inv_eq_mul, mul_comm]
  rfl

private lemma modularSlash_diagBottom_inv (q : ℚ) (hq : 0 < q) (F : UpperHalfPlane → ℂ)
    (τ : UpperHalfPlane) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
        (diagBottom q⁻¹ (inv_ne_zero hq.ne'))) τ =
      (q : ℂ) * F (scaleUHP q hq τ) := by
  have hdet_val : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom q⁻¹ (inv_ne_zero hq.ne'))).det.val = (q⁻¹ : ℝ) := by
    rw [map_ratCast_det, diagBottom_det]; simp
  have hdet_pos : 0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom q⁻¹ (inv_ne_zero hq.ne'))).det.val := by
    rw [hdet_val]; exact inv_pos.mpr (by exact_mod_cast hq)
  have hσ_id : UpperHalfPlane.σ (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom q⁻¹ (inv_ne_zero hq.ne'))) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left_iff]
    exact fun hnot ↦ absurd hdet_pos hnot
  rw [ModularForm.slash_apply, hσ_id, ContinuousAlgEquiv.refl_apply, abs_of_pos hdet_pos,
    diagBottom_inv_smul q hq τ]
  have h10 : (diagBottom q⁻¹ (inv_ne_zero hq.ne')).val 1 0 = 0 := rfl
  have h11 : (diagBottom q⁻¹ (inv_ne_zero hq.ne')).val 1 1 = q⁻¹ := rfl
  have hdenom : (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (diagBottom q⁻¹ (inv_ne_zero hq.ne'))) τ : ℂ) = ((q : ℂ))⁻¹ := by
    simp [UpperHalfPlane.denom, h10, h11]
  rw [hdet_val, hdenom]
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow : ((q : ℂ)⁻¹) ^ (-2 : ℤ) = (q : ℂ) * (q : ℂ) := by
    rw [_root_.zpow_neg, _root_.inv_zpow, inv_inv]
    norm_cast
    ring
  rw [show (2 : ℤ) - 1 = 1 by rfl, zpow_one, hpow, Complex.ofReal_inv, Complex.ofReal_ratCast]
  field_simp [hqc]

/-- Lifts a classical weight-two cusp form of level `M` with trivial nebentypus to a parallel
weight-two Hilbert cusp form over `ℚ` of ideal level `Ideal.span {(M : 𝓞 ℚ)}`. -/
noncomputable def cuspFormToRat {M : ℕ} [NeZero M]
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hgχ : g ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ)) :
    _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(M : 𝓞 ℚ)}) where
  toFun 𝔞 z := (posGen 𝔞 : ℂ) * g (scaleUHP (posGen 𝔞) (posGen_pos 𝔞) (z (Rat.castHom ℝ)))
  holomorphic' 𝔞 := by
    let q := posGen 𝔞
    have hq : 0 < q := posGen_pos 𝔞
    let L : ((ℚ →+* ℝ) → ℂ) →L[ℂ] ℂ :=
      (q : ℂ) • ContinuousLinearMap.proj (Rat.castHom ℝ)
    have hhol : DifferentiableOn ℂ (g ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.mp g.holo'
    have hmaps : Set.MapsTo L (_root_.HilbertModular.upperHalfProd ℚ) {z : ℂ | 0 < z.im} := by
      intro w hw
      rw [_root_.HilbertModular.mem_upperHalfProd_iff] at hw
      change 0 < ((q : ℂ) * w (Rat.castHom ℝ)).im
      rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (by exact_mod_cast hq) (hw (Rat.castHom ℝ))
    have hcomp : DifferentiableOn ℂ (fun w ↦ (q : ℂ) * (g ∘ UpperHalfPlane.ofComplex) (L w))
        (_root_.HilbertModular.upperHalfProd ℚ) :=
      (differentiableOn_const (q : ℂ)).mul (hhol.comp L.differentiable.differentiableOn hmaps)
    refine hcomp.congr fun w hw ↦ ?_
    dsimp only [Function.comp_apply, L]
    congr 2
    apply UpperHalfPlane.ext
    have hw_pos : 0 < (w (Rat.castHom ℝ)).im :=
      (_root_.HilbertModular.mem_upperHalfProd_iff.mp hw) (Rat.castHom ℝ)
    have hqw_pos : 0 < ((q : ℂ) * w (Rat.castHom ℝ)).im := hmaps hw
    change (q : ℂ) * (UpperHalfPlane.ofComplex (w (Rat.castHom ℝ)) : ℂ) =
      (UpperHalfPlane.ofComplex ((q : ℂ) * w (Rat.castHom ℝ)) : ℂ)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw_pos,
      UpperHalfPlane.ofComplex_apply_of_im_pos hqw_pos]
  slash_invariant' := by
    intro 𝔞 𝔞' 𝔠 h hh h00 h01 h10 h11 hdet z
    let q := posGen 𝔞
    let q' := posGen 𝔞'
    let c := posGen 𝔠
    have hq : 0 < q := posGen_pos 𝔞
    have hq' : 0 < q' := posGen_pos 𝔞'
    have hc : 0 < c := posGen_pos 𝔠
    have hinv_a : (𝔞.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q⁻¹ := by
      rw [← posGen_span 𝔞, map_inv₀]
    have hinv_a' : (𝔞'.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (q')⁻¹ := by
      rw [← posGen_span 𝔞', map_inv₀]
    have hinv_c : (𝔠.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ c⁻¹ := by
      rw [← posGen_span 𝔠, map_inv₀]
    have hdet_span : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det h.val) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (c⁻¹ * c⁻¹ * q * (q')⁻¹) := by
      rw [hdet, hinv_c, ← posGen_span 𝔞, hinv_a', map_mul, map_mul, map_mul]
    have hdet_pos : 0 < Matrix.det h.val := by
      have hpos : (0 : ℝ) < ((Matrix.det h.val : ℚ) : ℝ) := hh (Rat.castHom ℝ)
      exact Rat.cast_pos.mp hpos
    have hdet_eq : Matrix.det h.val = c⁻¹ * c⁻¹ * q * (q')⁻¹ :=
      rat_fractionalIdeal_pos_generator_unique hdet_pos
        (mul_pos (mul_pos (mul_pos (inv_pos.mpr hc) (inv_pos.mpr hc)) hq) (inv_pos.mpr hq'))
        hdet_span
    have h00_mem : c * h.val 0 0 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
      rw [hinv_c, FractionalIdeal.mem_spanSingleton] at h00
      rcases h00 with ⟨a, ha⟩
      refine (rat_mem_one_iff _).mpr ⟨Rat.ringOfIntegersEquiv a, ?_⟩
      rw [Algebra.smul_def, rat_algebraMap_ringOfIntegers] at ha
      rw [← ha]; field_simp [hc.ne']
    have h01_mem : c * q' * h.val 0 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
      have hca' : (𝔠.val * 𝔞'.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (c * q')⁻¹ := by
        rw [← posGen_span 𝔠, ← posGen_span 𝔞', ← map_mul, map_inv₀]
      rw [hca', FractionalIdeal.mem_spanSingleton] at h01
      rcases h01 with ⟨a, ha⟩
      refine (rat_mem_one_iff _).mpr ⟨Rat.ringOfIntegersEquiv a, ?_⟩
      rw [Algebra.smul_def, rat_algebraMap_ringOfIntegers] at ha
      rw [← ha]; field_simp [hc.ne', hq'.ne']
    have h10_mem : c * q⁻¹ * h.val 1 0 ∈
        ((Ideal.span {(M : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
      have hspan : ((Ideal.span {(M : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
          (𝔠.val)⁻¹ * 𝔞.val =
          FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((M : ℚ) * c⁻¹ * q) := by
        rw [rat_coeIdeal_eq_spanSingleton, rat_absNorm_span_nat, hinv_c, ← posGen_span 𝔞,
          ← map_mul, ← map_mul]
      rw [hspan, FractionalIdeal.mem_spanSingleton] at h10
      rcases h10 with ⟨a, ha⟩
      rw [rat_mem_coeIdeal_iff, rat_absNorm_span_nat]
      refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩
      rw [Algebra.smul_def, rat_algebraMap_ringOfIntegers] at ha
      rw [← ha]; field_simp [hc.ne', hq.ne']
    have h11_mem : c * q⁻¹ * q' * h.val 1 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
      have hspan : (𝔠.val)⁻¹ * 𝔞.val * (𝔞'.val)⁻¹ =
          FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (c⁻¹ * q * (q')⁻¹) := by
        rw [hinv_c, ← posGen_span 𝔞, hinv_a', ← map_mul, ← map_mul]
      rw [hspan, FractionalIdeal.mem_spanSingleton] at h11
      rcases h11 with ⟨a, ha⟩
      refine (rat_mem_one_iff _).mpr ⟨Rat.ringOfIntegersEquiv a, ?_⟩
      rw [Algebra.smul_def, rat_algebraMap_ringOfIntegers] at ha
      rw [← ha]; field_simp [hc.ne', hq.ne', hq'.ne']
    obtain ⟨a00, ha00⟩ := (rat_mem_one_iff _).mp h00_mem
    obtain ⟨a01, ha01⟩ := (rat_mem_one_iff _).mp h01_mem
    obtain ⟨k10, hk10⟩ := (rat_mem_coeIdeal_iff _ _).mp h10_mem
    rw [rat_absNorm_span_nat] at hk10
    obtain ⟨a11, ha11⟩ := (rat_mem_one_iff _).mp h11_mem
    let a10 : ℤ := (M : ℤ) * k10
    have ha10 : c * q⁻¹ * h.val 1 0 = (a10 : ℚ) := by
      rw [hk10]; push_cast [a10]; rfl
    have hdet_int : a00 * a11 - a01 * a10 = 1 := by
      have hq_eq : ((a00 * a11 - a01 * a10 : ℤ) : ℚ) = 1 := by
        push_cast
        rw [← ha00, ← ha01, ← ha10, ← ha11]
        have hd : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = Matrix.det h.val :=
          (Matrix.det_fin_two h.val).symm
        calc
          c * h.val 0 0 * (c * q⁻¹ * q' * h.val 1 1) - c * q' * h.val 0 1 * (c * q⁻¹ * h.val 1 0)
            = c * c * q⁻¹ * q' * (h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0) := by ring
          _ = c * c * q⁻¹ * q' * (c⁻¹ * c⁻¹ * q * (q')⁻¹) := by rw [hd, hdet_eq]
          _ = 1 := by field_simp [hc.ne', hq.ne', hq'.ne']
      exact_mod_cast hq_eq
    let γ : SL(2, ℤ) := ⟨!![a00, a01; a10, a11], by rw [Matrix.det_fin_two]; exact hdet_int⟩
    have hγ_mem : γ ∈ Gamma0 M := by
      rw [Gamma0_mem]
      change ((a10 : ℤ) : ZMod M) = 0
      simp [a10]
    let Dq := diagBottom q⁻¹ (inv_ne_zero hq.ne')
    let Dq' := diagBottom (q')⁻¹ (inv_ne_zero hq'.ne')
    let Sc : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![c⁻¹, 0; 0, c⁻¹] (by rw [Matrix.det_fin_two]; simp [hc.ne'])
    have hfact : Dq * h = Sc * Matrix.SpecialLinearGroup.mapGL ℚ γ * Dq' := by
      apply Units.ext
      have hDq : (Dq : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, q⁻¹] := rfl
      have hDq' : (Dq' : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, (q')⁻¹] := rfl
      have hSc : (Sc : Matrix (Fin 2) (Fin 2) ℚ) = !![c⁻¹, 0; 0, c⁻¹] := rfl
      have hγM : ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
          !![(a00 : ℚ), (a01 : ℚ); (a10 : ℚ), (a11 : ℚ)] := by
        rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [γ]
      simp only [Units.val_mul, hDq, hDq', hSc, hγM]
      ext i j
      fin_cases i <;> fin_cases j
      · trans c⁻¹ * (a00 : ℚ)
        · have hL : (!![1, 0; 0, q⁻¹] * h.val : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = h.val 0 0 := by
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          exact hL.trans (by rw [← ha00]; field_simp [hc.ne'])
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · trans c⁻¹ * (a01 : ℚ) * (q')⁻¹
        · have hL : (!![1, 0; 0, q⁻¹] * h.val : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = h.val 0 1 := by
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          exact hL.trans (by rw [← ha01]; field_simp [hc.ne', hq'.ne'])
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · trans c⁻¹ * (a10 : ℚ)
        · have hL : (!![1, 0; 0, q⁻¹] * h.val : Matrix (Fin 2) (Fin 2) ℚ) 1 0 =
            q⁻¹ * h.val 1 0 := by
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          exact hL.trans (by rw [← ha10]; field_simp [hc.ne', hq.ne'])
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · trans c⁻¹ * (a11 : ℚ) * (q')⁻¹
        · have hL : (!![1, 0; 0, q⁻¹] * h.val : Matrix (Fin 2) (Fin 2) ℚ) 1 1 =
            q⁻¹ * h.val 1 1 := by
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          exact hL.trans (by rw [← ha11]; field_simp [hc.ne', hq.ne', hq'.ne'])
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hSc_slash : ∀ (F : UpperHalfPlane → ℂ),
        F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc = F := by
      intro F
      ext τ
      have hdetSc : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc).det.val =
          (c⁻¹ * c⁻¹ : ℝ) := by
        rw [map_ratCast_det]
        have hd : Matrix.det Sc.val = c⁻¹ * c⁻¹ := by
          change Matrix.det !![c⁻¹, 0; 0, c⁻¹] = c⁻¹ * c⁻¹
          rw [Matrix.det_fin_two]; simp
        rw [hd]; simp
      have hdetSc_pos : 0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc).det.val := by
        rw [hdetSc]; positivity
      have hσ_id : UpperHalfPlane.σ (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc) =
          ContinuousAlgEquiv.refl ℝ ℂ := by
        rw [UpperHalfPlane.σ, ite_eq_left_iff]
        exact fun hnot ↦ absurd hdetSc_pos hnot
      rw [ModularForm.slash_apply, hσ_id, ContinuousAlgEquiv.refl_apply, abs_of_pos hdetSc_pos,
        hdetSc]
      have hsmul_τ : Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc • τ = τ := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_smul_of_det_pos hdetSc_pos]
        have hcc : ((c : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hc.ne')
        have h00 : Sc.val 0 0 = c⁻¹ := rfl
        have h01 : Sc.val 0 1 = 0 := rfl
        have h10 : Sc.val 1 0 = 0 := rfl
        have h11 : Sc.val 1 1 = c⁻¹ := rfl
        have hnum : (UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc)
            τ : ℂ) = (c : ℂ)⁻¹ * (τ : ℂ) := by
          simp [UpperHalfPlane.num, h00, h01]
        have hden : (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc)
            τ : ℂ) = (c : ℂ)⁻¹ := by
          simp [UpperHalfPlane.denom, h10, h11]
        rw [hnum, hden, mul_div_cancel_left₀ _ hcc]
      rw [hsmul_τ]
      have h10 : Sc.val 1 0 = 0 := rfl
      have h11 : Sc.val 1 1 = c⁻¹ := rfl
      have hdenomSc : (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc)
          τ : ℂ) = ((c : ℂ)⁻¹) := by
        simp [UpperHalfPlane.denom, h10, h11]
      rw [hdenomSc]
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hpow : ((c : ℂ)⁻¹) ^ (-2 : ℤ) = (c : ℂ) * (c : ℂ) := by
        rw [_root_.zpow_neg, _root_.inv_zpow, inv_inv]
        norm_cast
        ring
      rw [show (2 : ℤ) - 1 = 1 by rfl, zpow_one, hpow]
      push_cast
      field_simp [hcc]
    have hγ_slash : (g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = g :=
      (TauCeti.mem_cuspFormCharSpace_one_iff g).mp hgχ _ (Subgroup.mem_map_of_mem _ hγ_mem)
    have hmap_fact :
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Dq *
          Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) h =
        Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Sc *
          Matrix.SpecialLinearGroup.mapGL ℝ γ *
          Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Dq' := by
      have := congrArg (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) hfact
      simp only [map_mul] at this
      have hγ_map : Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
          (Matrix.SpecialLinearGroup.mapGL ℚ γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
        ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      rwa [hγ_map] at this
    have hz : z = fun _ ↦ z (Rat.castHom ℝ) := by
      funext σ; rw [rat_realEmbedding_unique σ]
    rw [hz]
    have hleft :
        (posGen 𝔞' : ℂ) * g (scaleUHP (posGen 𝔞') (posGen_pos 𝔞') (z (Rat.castHom ℝ))) =
          ((g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
            Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Dq') (z (Rat.castHom ℝ)) :=
      (modularSlash_diagBottom_inv q' hq' g (z (Rat.castHom ℝ))).symm
    have hright :
        _root_.HilbertModular.hilbertWeightTwoSlash h hh
            (fun w ↦ (posGen 𝔞 : ℂ) * g (scaleUHP (posGen 𝔞) (posGen_pos 𝔞) (w (Rat.castHom ℝ))))
            (fun _ ↦ z (Rat.castHom ℝ)) =
          (((g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
              Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Dq) ∣[(2 : ℤ)]
            Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) h) (z (Rat.castHom ℝ)) := by
      rw [hilbertWeightTwoSlash_rat_eq_modularSlash h hh
        (fun τ ↦ (posGen 𝔞 : ℂ) * g (scaleUHP (posGen 𝔞) (posGen_pos 𝔞) τ)) (z (Rat.castHom ℝ))]
      have hfn : (fun τ ↦ (posGen 𝔞 : ℂ) * g (scaleUHP (posGen 𝔞) (posGen_pos 𝔞) τ)) =
          (g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
            Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Dq := by
        funext τ
        exact (modularSlash_diagBottom_inv q hq g τ).symm
      rw [hfn]
    rw [hleft, hright, ← SlashAction.slash_mul, hmap_fact, SlashAction.slash_mul,
      SlashAction.slash_mul, hSc_slash, hγ_slash]
  cuspidal' := by
    intro 𝔞 h hh ε hε
    let q := posGen 𝔞
    have hq : 0 < q := posGen_pos 𝔞
    let Dq := diagBottom q⁻¹ (inv_ne_zero hq.ne')
    have hc_infty : IsCusp (OnePoint.infty : OnePoint ℝ) ((Gamma1 M).map (mapGL ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z]
      exact isCusp_SL2Z_iff'.mpr ⟨1, by simp⟩
    have hcusp : IsCusp (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (Dq * h) •
        (OnePoint.infty : OnePoint ℝ)) ((Gamma1 M).map (mapGL ℝ)) :=
      hc_infty.smul_map_ratCast (Dq * h)
    have hzero := g.zero_at_cusps' hcusp
    rw [OnePoint.isZeroAt_iff (rfl : Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (Dq * h) •
        (OnePoint.infty : OnePoint ℝ) = _),
      UpperHalfPlane.isZeroAtImInfty_iff] at hzero
    obtain ⟨A, hA⟩ := hzero ε hε
    refine ⟨A, fun z hz ↦ ?_⟩
    have hz_eq : z = fun _ ↦ z (Rat.castHom ℝ) := by
      funext σ; rw [rat_realEmbedding_unique σ]
    rw [hz_eq, hilbertWeightTwoSlash_rat_eq_modularSlash h hh
      (fun τ ↦ (q : ℂ) * g (scaleUHP q hq τ)) (z (Rat.castHom ℝ))]
    have hfn : (fun τ ↦ (q : ℂ) * g (scaleUHP q hq τ)) =
        (g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) Dq := by
      funext τ; exact (modularSlash_diagBottom_inv q hq g τ).symm
    rw [hfn, ← SlashAction.slash_mul, ← map_mul]
    exact hA (z (Rat.castHom ℝ)) (hz (Rat.castHom ℝ))

/-- At the unit ideal class `⟨1, one_ne_zero⟩`, `cuspFormToRat g` recovers `g`. -/
theorem cuspFormToRat_apply_one {M : ℕ} [NeZero M]
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hgχ : g ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ))
    (z : (ℚ →+* ℝ) → UpperHalfPlane) :
    (cuspFormToRat g hgχ).toFun ⟨1, one_ne_zero⟩ z = g (z (Rat.castHom ℝ)) := by
  have h1 : posGen ⟨1, one_ne_zero⟩ = 1 :=
    posGen_eq_of_span one_pos (by simp)
  have hsc : scaleUHP (posGen ⟨1, one_ne_zero⟩) (posGen_pos ⟨1, one_ne_zero⟩)
      (z (Rat.castHom ℝ)) = z (Rat.castHom ℝ) := by
    apply UpperHalfPlane.ext
    change (posGen ⟨1, one_ne_zero⟩ : ℂ) * (z (Rat.castHom ℝ) : ℂ) = (z (Rat.castHom ℝ) : ℂ)
    rw [h1]
    simp
  change (posGen ⟨1, one_ne_zero⟩ : ℂ) *
      g (scaleUHP (posGen ⟨1, one_ne_zero⟩) (posGen_pos ⟨1, one_ne_zero⟩) (z (Rat.castHom ℝ))) =
    g (z (Rat.castHom ℝ))
  rw [hsc, h1]
  simp

/-- Lifting `cuspFormToRat` preserves non-vanishing. -/
theorem cuspFormToRat_ne_zero {M : ℕ} [NeZero M]
    {g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2}
    (hgχ : g ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ)) (hg0 : g ≠ 0) :
    cuspFormToRat g hgχ ≠ 0 := by
  intro h0
  apply hg0
  ext τ
  have hval := congrArg (fun F : _root_.HilbertModular.WeightTwoCuspForm ℚ _ ↦
    F.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) h0
  rw [cuspFormToRat_apply_one] at hval
  exact hval

end PaperLib.HilbertModular
