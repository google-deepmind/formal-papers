/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Real Mercer Spectral Diagonalization on Compact Abelian Groups

This module constructs an explicit real orthonormal character basis of `L²(G, μ; ℝ)` on any
compact topological abelian group `G` with Haar probability measure `μ`, and proves the
countable real Mercer spectral diagonalization theorem on second-countable compact abelian groups
for continuous positive-semidefinite translation-invariant kernels `k : G → G → ℝ`.

Splitting `PontryaginDual (Multiplicative G)` into self-conjugate characters (`χ = χ⁻¹`,
values `±1`) and unordered conjugate pairs `{χ, χ⁻¹}` (`√2 Re χ`, `√2 Im χ`) yields an
orthonormal basis `(e_i)_{i : RealCharIndex G}` with uniform bound `|e_i x| ≤ √2`. For
every continuous positive-semidefinite translation-invariant kernel `k`, each `e_i` is an exact
eigenfunction of the integral operator with nonnegative summable eigenvalue
`λ_i = ∫ u, k u 0 * Re(χ_i u) ∂μ`, trace `∑' i, λ_i = k 0 0`, and uniformly convergent
Mercer series `k x y = ∑' i, λ_i * e_i x * e_i y`.

## Main declarations

* `PontryaginDual.ConjPairClass`, `PontryaginDual.RealCharIndex`, `PontryaginDual.realCharFun`,
  `PontryaginDual.realCharLp`, `MeasureTheory.orthonormal_realCharLp`,
  `MeasureTheory.realCharHilbertBasis`: real character orthonormal basis of `L²(G, μ; ℝ)`.
* `MeasureTheory.integralKernelCLM`, `MeasureTheory.compactAbelianEigenvalue`,
  `MeasureTheory.integral_mul_realCharFun_eq`,
  `MeasureTheory.integralKernelCLM_realCharHilbertBasis`,
  `MeasureTheory.summable_compactAbelianEigenvalue`,
  `MeasureTheory.tsum_compactAbelianEigenvalue_eq`,
  `MeasureTheory.hasSum_compactAbelian_mercer`, `MeasureTheory.tsum_compactAbelian_mercer`,
  `MeasureTheory.hasSum_continuousMap_compactAbelian_mercer`,
  `MeasureTheory.exists_realMercer_compactAbelian`: real Mercer spectral diagonalization.
* `MeasureTheory.addCircleCosKernel`, `MeasureTheory.posSemidef_addCircleCosKernel`,
  `MeasureTheory.addCircleCosKernel_mercer_witness`,
  `MeasureTheory.not_posSemidef_neg_addCircleCosKernel`: witnesses on `AddCircle 1`.

## References

* Ingo Steinwart, *When does a Gaussian process have its paths in a reproducing kernel Hilbert
  space?*, arXiv:2407.11898 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Real

/-! ### 1. Real Character Hilbert Basis on Compact Abelian Groups -/

namespace PontryaginDual

section RealCharIndex

/-- Equivalence relation identifying conjugate pairs `{χ, χ⁻¹}` among non-self-conjugate
characters `χ ≠ χ⁻¹`. -/
@[expose] def nonSelfConjSetoid (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    Setoid {χ : PontryaginDual (Multiplicative G) // χ ≠ χ⁻¹} where
  r a b := a.val = b.val ∨ a.val = b.val⁻¹
  iseqv :=
    { refl _ := Or.inl rfl
      symm := by rintro a b (h | h); exacts [Or.inl h.symm, Or.inr (by rw [h, inv_inv])]
      trans := by
        rintro a b c (h₁ | h₁) (h₂ | h₂)
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inr (h₁.trans h₂)
        · exact Or.inr (by rw [h₁, h₂])
        · exact Or.inl (by rw [h₁, h₂, inv_inv]) }

/-- Equivalence classes of conjugate character pairs `{χ, χ⁻¹}` with `χ ≠ χ⁻¹`. -/
@[expose] def ConjPairClass (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Type _ :=
  Quotient (nonSelfConjSetoid G)

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- The canonical Pontryagin character representative chosen from a conjugate pair class. -/
@[expose] def ConjPairClass.rep (p : ConjPairClass G) : PontryaginDual (Multiplicative G) :=
  (Quotient.out p).val

/-- Definitional unfolding of `PontryaginDual.ConjPairClass.rep`. -/
theorem ConjPairClass.rep_def (p : ConjPairClass G) : p.rep = (Quotient.out p).val := by rfl

/-- The chosen representative of a conjugate pair class is never self-conjugate. -/
theorem ConjPairClass.rep_ne_inv (p : ConjPairClass G) : p.rep ≠ p.rep⁻¹ :=
    (Quotient.out p).property

/-- Every non-self-conjugate character `χ ≠ χ⁻¹` equals `p.rep` or `p.rep⁻¹` for
`p = ⟦χ⟧`. -/
theorem ConjPairClass.eq_rep_or_eq_inv {χ : PontryaginDual (Multiplicative G)}
    (hχ : χ ≠ χ⁻¹) :
    let p : ConjPairClass G := Quotient.mk (nonSelfConjSetoid G) ⟨χ, hχ⟩
    χ = p.rep ∨ χ = p.rep⁻¹ :=
  Quotient.exact
    (Quotient.out_eq (Quotient.mk (nonSelfConjSetoid G) ⟨χ, hχ⟩)).symm

/-- Two conjugate pair classes have equal representatives if and only if they are equal. -/
theorem ConjPairClass.rep_injective : Function.Injective (ConjPairClass.rep (G := G)) := by
  intro p q hpq
  rw [← Quotient.out_eq p, ← Quotient.out_eq q]
  exact Quotient.sound (Or.inl hpq)

/-- Distinct conjugate pair classes have disjoint representative pairs `{p.rep, p.rep⁻¹}` and
`{q.rep, q.rep⁻¹}`. -/
theorem ConjPairClass.rep_ne_of_ne {p q : ConjPairClass G} (hpq : p ≠ q) :
    p.rep ≠ q.rep ∧ p.rep ≠ q.rep⁻¹ := by
  refine ⟨fun h ↦ hpq (ConjPairClass.rep_injective h), fun h ↦ hpq ?_⟩
  rw [← Quotient.out_eq p, ← Quotient.out_eq q]
  exact Quotient.sound (Or.inr h)

variable (G) in
/-- Index type for the real Pontryagin character basis of `L²(G; ℝ)`, partitioning
`PontryaginDual (Multiplicative G)` into self-conjugate characters (`χ = χ⁻¹`) and cosine/sine
parts of conjugate pairs `{χ, χ⁻¹}`. -/
inductive RealCharIndex : Type _
  | selfConj (χ : {χ : PontryaginDual (Multiplicative G) // χ = χ⁻¹})
  | cosPart (p : ConjPairClass G)
  | sinPart (p : ConjPairClass G)

instance instCountablePontryaginDual [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    Countable (PontryaginDual (Multiplicative G)) := by
  have : LocallyCompactSpace (Multiplicative G) := inferInstanceAs (LocallyCompactSpace G)
  have : SecondCountableTopology (Multiplicative G) := inferInstanceAs (SecondCountableTopology G)
  have : PolishSpace (PontryaginDual (Multiplicative G)) := TauCeti.instPolishSpacePontryaginDual
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

instance instCountableConjPairClass [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    Countable (ConjPairClass G) := Quotient.countable

instance instCountableRealCharIndex [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    Countable (RealCharIndex G) :=
  Function.Injective.countable (f := fun i : RealCharIndex G ↦ match i with
    | .selfConj χ => Sum.inl χ
    | .cosPart p => Sum.inr (Sum.inl p)
    | .sinPart p => Sum.inr (Sum.inr p)) fun a b hab ↦ by cases a <;> cases b <;> simp_all

/-- Underlying Pontryagin character associated to a `RealCharIndex`. -/
@[expose] def RealCharIndex.toPontryaginDual :
    RealCharIndex G → PontryaginDual (Multiplicative G)
  | .selfConj χ => χ.val
  | .cosPart p => p.rep
  | .sinPart p => p.rep

@[simp] theorem RealCharIndex.toPontryaginDual_selfConj
    (χ : {χ : PontryaginDual (Multiplicative G) // χ = χ⁻¹}) :
    (RealCharIndex.selfConj χ).toPontryaginDual = χ.val := rfl

@[simp] theorem RealCharIndex.toPontryaginDual_cosPart (p : ConjPairClass G) :
    (RealCharIndex.cosPart p).toPontryaginDual = p.rep := rfl

@[simp] theorem RealCharIndex.toPontryaginDual_sinPart (p : ConjPairClass G) :
    (RealCharIndex.sinPart p).toPontryaginDual = p.rep := rfl

/-- The continuous real-valued character function attached to `i : RealCharIndex G`. -/
@[expose] def realCharFun (i : RealCharIndex G) : C(G, ℝ) where
  toFun x := match i with
    | .selfConj χ => (χ.val (Multiplicative.ofAdd x) : ℂ).re
    | .cosPart p => Real.sqrt 2 * (p.rep (Multiplicative.ofAdd x) : ℂ).re
    | .sinPart p => Real.sqrt 2 * (p.rep (Multiplicative.ofAdd x) : ℂ).im
  continuous_toFun := by
    cases i
    · exact Complex.continuous_re.comp (continuous_subtypeVal.comp (map_continuous _))
    · exact continuous_const.mul
        (Complex.continuous_re.comp (continuous_subtypeVal.comp (map_continuous _)))
    · exact continuous_const.mul
        (Complex.continuous_im.comp (continuous_subtypeVal.comp (map_continuous _)))

/-- Definitional formula for `PontryaginDual.realCharFun`. -/
theorem realCharFun_def (i : RealCharIndex G) (x : G) :
    realCharFun i x = match i with
      | .selfConj χ => (χ.val (Multiplicative.ofAdd x) : ℂ).re
      | .cosPart p => Real.sqrt 2 * (p.rep (Multiplicative.ofAdd x) : ℂ).re
      | .sinPart p => Real.sqrt 2 * (p.rep (Multiplicative.ofAdd x) : ℂ).im := by
  cases i <;> rfl

@[simp] theorem realCharFun_selfConj (χ : {χ : PontryaginDual (Multiplicative G) // χ = χ⁻¹})
    (x : G) : realCharFun (.selfConj χ) x = (χ.val (Multiplicative.ofAdd x) : ℂ).re := rfl

@[simp] theorem realCharFun_cosPart (p : ConjPairClass G) (x : G) :
    realCharFun (.cosPart p) x = Real.sqrt 2 * (p.rep (Multiplicative.ofAdd x) : ℂ).re := rfl

@[simp] theorem realCharFun_sinPart (p : ConjPairClass G) (x : G) :
    realCharFun (.sinPart p) x = Real.sqrt 2 * (p.rep (Multiplicative.ofAdd x) : ℂ).im := rfl

/-- Uniform pointwise bound `|realCharFun i x| ≤ √2` for all `i : RealCharIndex G` and
`x : G`. -/
theorem abs_realCharFun_le_sqrt_two (i : RealCharIndex G) (x : G) :
    |realCharFun i x| ≤ Real.sqrt 2 := by
  have hle1 : ∀ χ : PontryaginDual (Multiplicative G),
      |(χ (Multiplicative.ofAdd x) : ℂ).re| ≤ 1 ∧
        |(χ (Multiplicative.ofAdd x) : ℂ).im| ≤ 1 := fun χ ↦ by
    have hn : ‖(χ (Multiplicative.ofAdd x) : ℂ)‖ = 1 := Circle.norm_coe _
    exact ⟨(Complex.abs_re_le_norm _).trans_eq hn, (Complex.abs_im_le_norm _).trans_eq hn⟩
  have h1sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  cases i with
  | selfConj χ => exact (hle1 χ.val).1.trans h1sq2
  | cosPart p =>
    rw [realCharFun_cosPart, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (hle1 p.rep).1
  | sinPart p =>
    rw [realCharFun_sinPart, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (hle1 p.rep).2

/-- The `L²` class of `realCharFun i` in `Lp ℝ 2 μ`. -/
def realCharLp [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (i : RealCharIndex G) : Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ (realCharFun i)

/-- Almost-everywhere evaluation of `realCharLp μ i`. -/
theorem coeFn_realCharLp [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (i : RealCharIndex G) :
    (realCharLp μ i : G → ℝ) =ᵐ[μ] realCharFun i :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (realCharFun i)

end RealCharIndex

end PontryaginDual

namespace MeasureTheory

section CompactAbelianBasis

open PontryaginDual

private lemma continuous_integrable {X F : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → F} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private def charMapMult {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual (Multiplicative G)) : C(Multiplicative G, ℂ) :=
  ⟨fun g ↦ (χ g : ℂ), continuous_subtypeVal.comp (map_continuous χ)⟩

private def charMap {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual (Multiplicative G)) : C(G, ℂ) :=
  ⟨fun x ↦ (χ (Multiplicative.ofAdd x) : ℂ),
    continuous_subtypeVal.comp (map_continuous χ)⟩

private lemma charMap_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual (Multiplicative G)) (x : G) :
    charMap χ x = (χ (Multiplicative.ofAdd x) : ℂ) := rfl

private lemma charMap_inv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual (Multiplicative G)) (x : G) : charMap χ⁻¹ x = star (charMap χ x) := by
  rw [charMap_apply, charMap_apply, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
    Complex.star_def]

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] in
private lemma integral_charMap (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) [Decidable (χ = 1)] :
    ∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ = if χ = 1 then 1 else 0 := by
  split_ifs with h1; · subst h1; simp
  obtain ⟨g, hg⟩ : ∃ g : G, (χ (Multiplicative.ofAdd g) : ℂ) ≠ 1 := by
    by_contra h; push Not at h
    exact h1 (PontryaginDual.ext fun g ↦ Circle.ext (h (Multiplicative.toAdd g)))
  have hshift : ∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ =
      (χ (Multiplicative.ofAdd g) : ℂ) *
        ∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ := by
    calc ∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ
        = ∫ x : G, (χ (Multiplicative.ofAdd (g + x)) : ℂ) ∂μ := by
          simpa using (integral_add_left_eq_self (μ := μ)
            (fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ)) g).symm
      _ = ∫ x : G,
            (χ (Multiplicative.ofAdd g) : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) ∂μ :=
          integral_congr_ae (.of_forall fun x ↦ by simp [ofAdd_add, _root_.map_mul])
      _ = _ := integral_const_mul _ _
  have hmul : ((χ (Multiplicative.ofAdd g) : ℂ) - 1) *
      ∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg)

private def realCharCoeff : RealCharIndex G → ℂ
  | .selfConj _ => (1 / 2 : ℂ)
  | .cosPart _ => ((Real.sqrt 2 : ℂ) / 2)
  | .sinPart _ => (-(Complex.I * (Real.sqrt 2 : ℂ)) / 2)

omit [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma realCharFun_eq_coeff (i : RealCharIndex G) (x : G) :
    (realCharFun i x : ℂ) = realCharCoeff i * charMap i.toPontryaginDual x +
        star (realCharCoeff i) * charMap i.toPontryaginDual⁻¹ x := by
  cases i <;> (rw [charMap_inv]; apply Complex.ext <;>
    simp [realCharCoeff, charMap_apply, Complex.mul_re, Complex.mul_im] <;> ring)

private lemma integral_realCharFun_mul (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] (i j : RealCharIndex G) [Decidable (i = j)] :
    ∫ x : G, realCharFun i x * realCharFun j x ∂μ = if i = j then 1 else 0 := by
  classical
  have hint (χ ψ : PontryaginDual (Multiplicative G)) (c : ℂ) :
      Integrable (fun x : G ↦ c * (charMap χ x * charMap ψ x)) μ :=
    continuous_integrable μ
      (continuous_const.mul ((charMap χ).continuous.mul (charMap ψ).continuous))
  have hprod (χ ψ : PontryaginDual (Multiplicative G)) :
      ∫ x : G, charMap χ x * charMap ψ x ∂μ = if χ * ψ = 1 then 1 else 0 := by
    rw [show (fun x : G ↦ charMap χ x * charMap ψ x) =
      fun x ↦ ((χ * ψ) (Multiplicative.ofAdd x) : ℂ) by ext x; simp [charMap_apply],
      integral_charMap]
  let χ₁ := i.toPontryaginDual; let χ₂ := j.toPontryaginDual
  let c₁ := realCharCoeff i; let c₂ := realCharCoeff j
  let s1 : ℂ := if χ₁ * χ₂ = 1 then 1 else 0; let s2 : ℂ := if χ₁ = χ₂ then 1 else 0
  let sum4 := (c₁ * c₂ * s1 + c₁ * star c₂ * s2) +
    (star c₁ * c₂ * s2 + star c₁ * star c₂ * s1)
  have hInt : (∫ x : G, ((realCharFun i x * realCharFun j x : ℝ) : ℂ) ∂μ) = sum4 := by
    have h12 : Integrable (fun x : G ↦ c₁ * c₂ * (charMap χ₁ x * charMap χ₂ x) +
        c₁ * star c₂ * (charMap χ₁ x * charMap χ₂⁻¹ x)) μ :=
      (hint _ _ _).add (hint _ _ _)
    have h34 : Integrable (fun x : G ↦
        star c₁ * c₂ * (charMap χ₁⁻¹ x * charMap χ₂ x) +
        star c₁ * star c₂ * (charMap χ₁⁻¹ x * charMap χ₂⁻¹ x)) μ :=
      (hint _ _ _).add (hint _ _ _)
    have hexp : (fun x : G ↦ ((realCharFun i x * realCharFun j x : ℝ) : ℂ)) = fun x ↦
        (c₁ * c₂ * (charMap χ₁ x * charMap χ₂ x) +
          c₁ * star c₂ * (charMap χ₁ x * charMap χ₂⁻¹ x)) +
        (star c₁ * c₂ * (charMap χ₁⁻¹ x * charMap χ₂ x) +
          star c₁ * star c₂ * (charMap χ₁⁻¹ x * charMap χ₂⁻¹ x)) := by
      ext x; rw [Complex.ofReal_mul, realCharFun_eq_coeff i x, realCharFun_eq_coeff j x]; ring
    rw [hexp, integral_add h12 h34, integral_add (hint _ _ _) (hint _ _ _),
      integral_add (hint _ _ _) (hint _ _ _)]
    have hinv : χ₁⁻¹ * χ₂⁻¹ = 1 ↔ χ₁ * χ₂ = 1 := by
      rw [← mul_inv_rev, inv_eq_one, mul_comm]
    simp only [sum4, integral_const_mul, hprod, mul_inv_eq_one, inv_mul_eq_one, s1, s2, hinv]
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal, hInt]
  have hsq2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  have hdisj_sc (χ : {χ : PontryaginDual (Multiplicative G) // χ = χ⁻¹})
      (q : ConjPairClass G) : χ.val ≠ q.rep ∧ χ.val * q.rep ≠ 1 :=
    ⟨fun h1 ↦ q.rep_ne_inv (by rw [← h1]; exact χ.property), fun h1 ↦ q.rep_ne_inv <| by
      have hinv := eq_inv_of_mul_eq_one_left h1
      exact (((hinv.symm.trans χ.property).trans (congrArg Inv.inv hinv)).trans
          (inv_inv q.rep)).symm⟩
  have hoff (hij : i ≠ j) (hne : χ₁ ≠ χ₂) (hmul : χ₁ * χ₂ ≠ 1) :
      sum4 = ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    simp only [sum4, s1, s2, hmul, hne, hij, ↓reduceIte]; norm_num
  have hdiag_pair (p : ConjPairClass G) (h1 : χ₁ = χ₂) (h2 : χ₁ * χ₂ = p.rep * p.rep) :
      sum4 = c₁ * star c₂ + star c₁ * c₂ := by
    have hmul : p.rep * p.rep ≠ 1 := fun h ↦ p.rep_ne_inv (eq_inv_of_mul_eq_one_left h)
    simp only [sum4, s1, s2, h2, hmul, ↓reduceIte]; simp only [h1, ↓reduceIte]; ring
  have hmul_ne (p q : ConjPairClass G) (h : p ≠ q) : p.rep * q.rep ≠ 1 := fun h1 ↦
    (ConjPairClass.rep_ne_of_ne h).2 (eq_inv_of_mul_eq_one_left h1)
  have hstar_cos : star ((Real.sqrt 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, map_ofNat]
  have hstar_sin : star (-(Complex.I * (Real.sqrt 2 : ℂ)) / 2) =
      Complex.I * (Real.sqrt 2 : ℂ) / 2 := by
    rw [Complex.star_def, map_div₀, map_neg, _root_.map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]; ring
  rcases i with χ | p | p <;> rcases j with ψ | q | q
  · by_cases h : χ = ψ
    · subst h
      have hmul : χ₂ * χ₂ = 1 := by
        dsimp only [χ₂, RealCharIndex.toPontryaginDual_selfConj]
        nth_rw 2 [χ.property]; exact mul_inv_cancel χ.val
      simp only [sum4, s1, s2, show χ₁ = χ₂ from rfl, hmul, ↓reduceIte, Complex.ofReal_one]
      dsimp only [c₁, c₂, realCharCoeff]
      rw [Complex.star_def, map_div₀, _root_.map_one, map_ofNat]; norm_num
    · have hne : χ₁ ≠ ψ.val := fun h1 ↦ h (Subtype.ext h1)
      exact hoff (by simp [h]) hne fun h1 ↦ hne (by
        have h1' : χ.val * ψ.val = 1 := h1
        change χ.val = ψ.val; rw [mul_eq_one_iff_eq_inv.mp h1', ← ψ.property])
  · obtain ⟨hne, hmul⟩ := hdisj_sc χ q; exact hoff (by simp) hne hmul
  · obtain ⟨hne, hmul⟩ := hdisj_sc χ q; exact hoff (by simp) hne hmul
  · obtain ⟨hne, hmul⟩ := hdisj_sc ψ p; exact hoff (by simp) hne.symm (by rwa [mul_comm])
  · by_cases h : p = q
    · subst h; simp only [↓reduceIte, Complex.ofReal_one, hdiag_pair p rfl rfl]
      dsimp only [c₁, c₂, realCharCoeff]; rw [hstar_cos]
      linear_combination (1 / 2 : ℂ) * hsq2
    · exact hoff (by simp [h]) (ConjPairClass.rep_ne_of_ne h).1 (hmul_ne p q h)
  · by_cases h : p = q
    · subst h; simp only [reduceCtorEq, ↓reduceIte, Complex.ofReal_zero, hdiag_pair p rfl rfl]
      dsimp only [c₁, c₂, realCharCoeff]; rw [hstar_cos, hstar_sin]; ring
    · exact hoff (by simp) (ConjPairClass.rep_ne_of_ne h).1 (hmul_ne p q h)
  · obtain ⟨hne, hmul⟩ := hdisj_sc ψ p; exact hoff (by simp) hne.symm (by rwa [mul_comm])
  · by_cases h : p = q
    · subst h; simp only [reduceCtorEq, ↓reduceIte, Complex.ofReal_zero, hdiag_pair p rfl rfl]
      dsimp only [c₁, c₂, realCharCoeff]; rw [hstar_cos, hstar_sin]; ring
    · exact hoff (by simp) (ConjPairClass.rep_ne_of_ne h).1 (hmul_ne p q h)
  · by_cases h : p = q
    · subst h; simp only [↓reduceIte, Complex.ofReal_one, hdiag_pair p rfl rfl]
      dsimp only [c₁, c₂, realCharCoeff]; rw [hstar_sin]
      ring_nf; rw [Complex.I_sq, show (Real.sqrt 2 : ℂ) ^ 2 = 2 from by rw [sq]; exact hsq2]
      norm_num
    · exact hoff (by simp [h]) (ConjPairClass.rep_ne_of_ne h).1 (hmul_ne p q h)

/-- The real character family `realCharLp μ` is orthonormal in `Lp ℝ 2 μ`. -/
theorem orthonormal_realCharLp (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    Orthonormal ℝ (realCharLp μ) := by
  classical
  rw [orthonormal_iff_ite]; intro i j
  rw [realCharLp, realCharLp, ContinuousMap.inner_toLp]
  simpa [mul_comm] using integral_realCharFun_mul μ i j

omit [IsTopologicalAddGroup G] in
private lemma charMap_mem_span_realCharFun (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    ContinuousMap.toLp 2 μ ℂ (charMap χ) ∈
      Submodule.span ℂ (Set.range fun i : RealCharIndex G ↦
        Complex.ofRealCLM.compLp (realCharLp μ i)) := by
  by_cases hsc : χ = χ⁻¹
  · let idx : RealCharIndex G := .selfConj ⟨χ, hsc⟩
    have hsplit : ContinuousMap.toLp 2 μ ℂ (charMap χ) =
        Complex.ofRealCLM.compLp (realCharLp μ idx) := by
      refine Lp.ext ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (charMap χ),
        Complex.ofRealCLM.coeFn_compLp (realCharLp μ idx), coeFn_realCharLp μ idx] with x h1 h2 h3
      rw [h1, h2, Complex.ofRealCLM_apply, h3, realCharFun_selfConj]
      have him : (charMap χ x).im = 0 := by
        have hinv := charMap_inv χ x; rw [← hsc] at hinv
        have := congrArg Complex.im hinv; simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by simpa [charMap] using him)
    exact hsplit ▸ Submodule.subset_span ⟨idx, rfl⟩
  · let p : ConjPairClass G := Quotient.mk (nonSelfConjSetoid G) ⟨χ, hsc⟩
    have hrep : χ = p.rep ∨ χ = p.rep⁻¹ := ConjPairClass.eq_rep_or_eq_inv hsc
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    let eC := Complex.ofRealCLM.compLp (realCharLp μ (.cosPart p))
    let eS := Complex.ofRealCLM.compLp (realCharLp μ (.sinPart p))
    have hcomb (s : ℂ) (hs : ∀ x : G, (charMap χ x : ℂ) =
        ((Real.sqrt 2)⁻¹ : ℂ) * (realCharFun (.cosPart p) x : ℂ) +
          s * (realCharFun (.sinPart p) x : ℂ)) : ContinuousMap.toLp 2 μ ℂ (charMap χ) =
        ((Real.sqrt 2)⁻¹ : ℂ) • eC + s • eS := by
      refine Lp.ext ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (charMap χ),
        Lp.coeFn_add (((Real.sqrt 2)⁻¹ : ℂ) • eC) (s • eS),
        Lp.coeFn_smul ((Real.sqrt 2)⁻¹ : ℂ) eC, Lp.coeFn_smul s eS,
        Complex.ofRealCLM.coeFn_compLp (realCharLp μ (.cosPart p)),
        Complex.ofRealCLM.coeFn_compLp (realCharLp μ (.sinPart p)),
        coeFn_realCharLp μ (.cosPart p), coeFn_realCharLp μ (.sinPart p)]
        with x h0 hadd hs1 hs2 hc1 hc2 hr1 hr2
      rw [h0, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hc1, hc2, hr1, hr2]
      simpa [Complex.ofRealCLM_apply, smul_eq_mul] using hs x
    have hmem (s : ℂ) : ((Real.sqrt 2)⁻¹ : ℂ) • eC + s • eS ∈ Submodule.span ℂ
        (Set.range fun i : RealCharIndex G ↦ Complex.ofRealCLM.compLp (realCharLp μ i)) :=
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.cosPart p, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.sinPart p, rfl⟩))
    rcases hrep with hp | hp
    · rw [hcomb (Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)) fun x ↦ by
        simp only [charMap_apply, hp, realCharFun_cosPart, realCharFun_sinPart, Complex.ofReal_mul]
        rw [← Complex.ofReal_inv]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        field_simp [hsq2]; rw [hsq]]
      exact hmem _
    · rw [hcomb (-(Complex.I * ((Real.sqrt 2)⁻¹ : ℂ))) fun x ↦ by
        simp only [charMap_apply, hp, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
          realCharFun_cosPart, realCharFun_sinPart, Complex.ofReal_mul]
        rw [← Complex.ofReal_inv]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        field_simp [hsq2]; rw [hsq]]
      exact hmem _

omit [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma irrepModel_matrixCoeff_mem_span_charMapMult
    (m : TauCeti.IrrepModel ℂ (Multiplicative G)) (v w : EuclideanSpace ℂ (Fin m.dim)) :
    ContRepresentation.matrixCoeff m.rep m.continuous_rep v w ∈
      Submodule.span ℂ (Set.range (charMapMult :
        PontryaginDual (Multiplicative G) → C(Multiplicative G, ℂ))) := by
  have : m.rep.toRepresentation.IsIrreducible := m.isIrreducible
  have : Nontrivial (EuclideanSpace ℂ (Fin m.dim)) := m.isIrreducible.nontrivial
  have hscalar (g : Multiplicative G) : ∃ c : ℂ, ∀ u, m.rep g u = c • u := by
    refine Representation.IsIrreducible.exists_forall_apply_eq_smul
      (ρ := m.rep.toRepresentation) (m.rep g).toLinearMap fun h u ↦ ?_
    change m.rep g (m.rep h u) = m.rep h (m.rep g u)
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
    change (m.rep g * m.rep h) u = (m.rep h * m.rep g) u
    rw [← _root_.map_mul, ← _root_.map_mul, mul_comm]
  choose c hc using hscalar
  let v₀ : EuclideanSpace ℂ (Fin m.dim) := m.basis ⟨0, m.dim_pos⟩
  have hv₀ : ‖v₀‖ = 1 := m.basis.orthonormal.1 ⟨0, m.dim_pos⟩
  have hv₀_in : ⟪v₀, v₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀]; norm_num
  have hc_inner (g) : c g = ⟪v₀, m.rep g v₀⟫_ℂ := by rw [hc g v₀, inner_smul_right, hv₀_in, mul_one]
  have hc_cont : Continuous c := by
    rw [show c = fun g ↦ ⟪v₀, m.rep g v₀⟫_ℂ from funext hc_inner]
    exact continuous_const.inner
      ((ContinuousLinearMap.apply ℂ _ v₀).continuous.comp m.continuous_rep)
  have hc_norm (g) : ‖c g‖ = 1 := by
    have h1 := congrArg norm (hc g v₀); rw [norm_smul, hv₀, mul_one] at h1
    rw [← h1, m.isUnitary.norm_map g v₀, hv₀]
  have hc_one : c 1 = 1 := by rw [hc_inner 1, _root_.map_one]; exact hv₀_in
  have hc_mul (g h) : c (g * h) = c g * c h := by
    rw [hc_inner, _root_.map_mul]; change ⟪v₀, m.rep g (m.rep h v₀)⟫_ℂ = _
    rw [hc h v₀, hc g (c h • v₀), smul_smul, inner_smul_right, hv₀_in, mul_one]
  let χ : PontryaginDual (Multiplicative G) :=
    { toFun := fun g ↦ ⟨c g, mem_sphere_zero_iff_norm.mpr (hc_norm g)⟩
      map_one' := Circle.ext hc_one, map_mul' := fun g h ↦ Circle.ext (hc_mul g h)
      continuous_toFun := hc_cont.subtype_mk _ }
  have hmc : ContRepresentation.matrixCoeff m.rep m.continuous_rep v w =
      ⟪v, w⟫_ℂ • charMapMult χ⁻¹ := by
    ext g; rw [ContRepresentation.matrixCoeff_apply, hc g v, inner_smul_left,
      smul_apply, smul_eq_mul]
    change _ = _ * (χ⁻¹ g : ℂ); rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, mul_comm]; rfl
  exact hmc ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ⁻¹, rfl⟩)

private lemma orthogonal_span_realCharLp_eq_bot (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] : (Submodule.span ℝ (Set.range (realCharLp μ)))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_orthogonal] at hf
  let fc : Lp ℂ 2 μ := Complex.ofRealCLM.compLp f
  have hchar_orth (χ : PontryaginDual (Multiplicative G)) :
      ⟪ContinuousMap.toLp 2 μ ℂ (charMap χ), fc⟫_ℂ = 0 := by
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, fc⟫_ℂ = 0) (fun _ hx ↦ ?_)
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero])
      (charMap_mem_span_realCharFun μ χ)
    obtain ⟨i, rfl⟩ := hx
    have hre : ⟪Complex.ofRealCLM.compLp (realCharLp μ i), fc⟫_ℂ =
        ((⟪realCharLp μ i, f⟫_ℝ : ℝ) : ℂ) := by
      rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]; refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (realCharLp μ i),
        Complex.ofRealCLM.coeFn_compLp f] with x h1 h2; simp [fc, h1, h2]
    rw [hre, hf _ (Submodule.subset_span ⟨i, rfl⟩), Complex.ofReal_zero]
  let ν : Measure (Multiplicative G) := TauCeti.haarProb (Multiplicative G)
  let μ' : Measure (Multiplicative G) := μ
  have : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ
  have : IsProbabilityMeasure μ' := ‹IsProbabilityMeasure μ›
  have hμ : μ' = ν := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ' ν
  let toAddME : Multiplicative G ≃ᵐ G := ⟨Multiplicative.toAdd, measurable_id, measurable_id⟩
  have hmp : MeasurePreserving toAddME ν μ :=
    ⟨measurable_id, by change Measure.map id ν = μ; rw [Measure.map_id, ← hμ]⟩
  let fc' : Lp ℂ 2 ν := ((Lp.memLp fc).comp_measurePreserving hmp).toLp (fc ∘ toAddME)
  have hchar_orth' (χ : PontryaginDual (Multiplicative G)) :
      ⟪ContinuousMap.toLp 2 ν ℂ (charMapMult χ), fc'⟫_ℂ = 0 := by
    rw [← hchar_orth χ, L2.inner_def, L2.inner_def]
    have h_ae : (fun g : Multiplicative G ↦
          ⟪(ContinuousMap.toLp 2 ν ℂ (charMapMult χ) : Multiplicative G → ℂ) g, fc' g⟫_ℂ) =ᵐ[ν]
        fun g : Multiplicative G ↦ ⟪(ContinuousMap.toLp 2 μ ℂ (charMap χ) : G → ℂ)
          (toAddME g), fc (toAddME g)⟫_ℂ := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (charMapMult χ),
        hmp.quasiMeasurePreserving.ae_eq_comp
          (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (charMap χ)),
        ((Lp.memLp fc).comp_measurePreserving hmp).coeFn_toLp] with g h1 h2 h3
      dsimp only [Function.comp_apply] at h2 ⊢; rw [h1, h3]
      change ⟪charMap χ (toAddME g), fc (toAddME g)⟫_ℂ = _; rw [← h2]
    rw [integral_congr_ae h_ae]
    exact hmp.integral_comp' fun x : G ↦ ⟪(ContinuousMap.toLp 2 μ ℂ (charMap χ) : G → ℂ) x, fc x⟫_ℂ
  have hpw_orth (x) : ⟪TauCeti.stdPeterWeylBasis ℂ (Multiplicative G) x, fc'⟫_ℂ = 0 := by
    rw [TauCeti.coe_stdPeterWeylBasis, TauCeti.peterWeylFamily_eq_toLp]
    set m := TauCeti.IrrepClass.model x.1
    set mc := (Real.sqrt m.dim : ℂ) •
      ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis x.2.1) (m.basis x.2.2)
    have hmemLp : ContinuousMap.toLp 2 ν ℂ mc ∈ Submodule.span ℂ
        (Set.range fun χ : PontryaginDual (Multiplicative G) ↦
          ContinuousMap.toLp 2 ν ℂ (charMapMult χ)) :=
      Submodule.span_induction (p := fun y _ ↦ ContinuousMap.toLp 2 ν ℂ y ∈ _)
        (fun _ hx ↦ by obtain ⟨χ, rfl⟩ := hx; exact Submodule.subset_span ⟨χ, rfl⟩)
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
        (Submodule.smul_mem _ _ (irrepModel_matrixCoeff_mem_span_charMapMult _ _ _))
    exact Submodule.span_induction (p := fun y _ ↦ ⟪y, fc'⟫_ℂ = 0)
      (fun _ hx ↦ by obtain ⟨χ, rfl⟩ := hx; exact hchar_orth' χ) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmemLp
  have hfc'_zero : fc' = 0 := by
    apply (TauCeti.stdPeterWeylBasis ℂ (Multiplicative G)).repr.injective; ext x
    rw [(TauCeti.stdPeterWeylBasis ℂ (Multiplicative G)).repr_apply_apply, hpw_orth x, map_zero,
      FunLike.coe_zero, Pi.zero_apply]
  have hnorm_fc : ‖fc‖ = 0 := by
    have h0 : ‖fc'‖ = 0 := by rw [hfc'_zero, norm_zero]
    rw [Lp.norm_def] at h0 ⊢; convert h0 using 2
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable fc) hmp]
    exact (eLpNorm_congr_ae (((Lp.memLp fc).comp_measurePreserving hmp).coeFn_toLp)).symm
  have hnorm_f : ‖f‖ = 0 := by
    rw [Lp.norm_def] at hnorm_fc ⊢; convert hnorm_fc using 2
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [fc, hx]
  exact (Submodule.mem_bot ℝ).2 (norm_eq_zero.mp hnorm_f)

/-- **The real character Hilbert basis of `L²(G, μ; ℝ)`** for a compact topological abelian
group `G` with Haar probability measure `μ`. -/
def realCharHilbertBasis (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] : HilbertBasis (RealCharIndex G) ℝ (Lp ℝ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_realCharLp μ)
    (orthogonal_span_realCharLp_eq_bot μ)

/-- Every element of `realCharHilbertBasis μ` equals `realCharLp μ i`. -/
@[simp]
theorem coe_realCharHilbertBasis (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] :
    ⇑(realCharHilbertBasis μ) = realCharLp μ := by
  rw [realCharHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end CompactAbelianBasis

/-! ### 2. Real Mercer Spectral Diagonalization for Continuous Translation-Invariant Kernels -/

section CompactAbelianMercer

open PontryaginDual

private def scalarKernelOp {G : Type*} [TopologicalSpace G] (k : C(G × G, ℝ)) (x y : G) :
    ℝ →L[ℝ] ℝ :=
  k (x, y) • ContinuousLinearMap.id ℝ ℝ

private lemma aestronglyMeasurable_scalarKernelOp {G : Type*} [TopologicalSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    (k : C(G × G, ℝ)) :
    AEStronglyMeasurable (Function.uncurry (scalarKernelOp k)) (μ.prod μ) :=
  (k.continuous.smul continuous_const).aestronglyMeasurable

private lemma continuousMap_norm_bound {G : Type*} [TopologicalSpace G] [CompactSpace G]
    (k : C(G × G, ℝ)) : ∃ M : NNReal, ∀ p : G × G, ‖k p‖ ≤ M := by
  rcases isEmpty_or_nonempty (G × G) with h | h
  · exact ⟨0, fun p ↦ (IsEmpty.false p).elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      k.continuous.norm.continuousOn
    exact ⟨⟨‖k p₀‖, norm_nonneg _⟩, fun p ↦ hp₀ (Set.mem_univ p)⟩

private lemma integrable_lp_mul_kernel_mul_lp {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (k : C(G × G, ℝ)) (u v : Lp ℝ 2 μ) :
    Integrable (fun p : G × G ↦ u p.1 * k p * v p.2) (μ.prod μ) := by
  obtain ⟨M, hM⟩ := continuousMap_norm_bound k
  have hu : Integrable (fun x ↦ |u x|) μ := ((Lp.memLp u).integrable one_le_two).norm
  have hv : Integrable (fun y ↦ |v y|) μ := ((Lp.memLp v).integrable one_le_two).norm
  refine ((hu.mul_prod hv).const_mul (M : ℝ)).mono'
    (((Lp.memLp u).aestronglyMeasurable.comp_fst.mul k.continuous.aestronglyMeasurable).mul
      (Lp.memLp v).aestronglyMeasurable.comp_snd) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |u p.1| * |k p| * |v p.2| = |k p| * (|u p.1| * |v p.2|) := by ring
    _ ≤ (M : ℝ) * (|u p.1| * |v p.2|) := mul_le_mul_of_nonneg_right (hM p) (by positivity)

/-- The `L²(G, μ; ℝ)` integral operator associated to a continuous kernel
`k : C(G × G, ℝ)`. -/
def integralKernelCLM {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (k : C(G × G, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let M : NNReal := (continuousMap_norm_bound k).choose
  have hM : ∀ p : G × G, ‖k p‖ ≤ M := (continuousMap_norm_bound k).choose_spec
  have hbound (x y : G) : eNorm (scalarKernelOp k x y) ≤ (M : ℝ≥0∞) := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact (norm_smul_le (k (x, y)) (ContinuousLinearMap.id ℝ ℝ)).trans
      (by rw [ContinuousLinearMap.norm_id, mul_one]; exact hM (x, y))
  TauCeti.integralOperatorLp (scalarKernelOp k) 2 (aestronglyMeasurable_scalarKernelOp μ k)
    (A := M) (B := M)
    (.of_forall fun x ↦ (lintegral_mono fun y ↦ hbound x y).trans_eq (by simp))
    (.of_forall fun y ↦ (lintegral_mono fun x ↦ hbound x y).trans_eq (by simp))

/-- Almost-everywhere evaluation formula for `MeasureTheory.integralKernelCLM`. -/
theorem coeFn_integralKernelCLM {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (k : C(G × G, ℝ)) (u : Lp ℝ 2 μ) :
    (integralKernelCLM μ k u : G → ℝ) =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * u y ∂μ := by
  simpa [integralKernelCLM, scalarKernelOp] using
    TauCeti.coeFn_integralOperatorLp (K := scalarKernelOp k) (p := 2) (μ := μ) u

/-- Inner-product pairing for `MeasureTheory.integralKernelCLM`. -/
theorem inner_integralKernelCLM {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (k : C(G × G, ℝ)) (u v : Lp ℝ 2 μ) :
    ⟪u, integralKernelCLM μ k v⟫_ℝ =
      ∫ p : G × G, u p.1 * k p * v p.2 ∂(μ.prod μ) := by
  have hk_int := integrable_lp_mul_kernel_mul_lp μ k u v
  obtain ⟨M, hM⟩ := continuousMap_norm_bound k
  have hv_int : Integrable (fun y ↦ |v y|) μ := ((Lp.memLp v).integrable one_le_two).norm
  have hae : ∀ᵐ x ∂μ, Integrable (fun y ↦ k (x, y) * v y) μ := .of_forall fun x ↦
    (hv_int.const_mul (M : ℝ)).mono'
      ((k.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        (Lp.memLp v).aestronglyMeasurable) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM (x, y)) (abs_nonneg _))
  rw [L2.inner_def]
  calc ∫ x : G, ⟪u x, (integralKernelCLM μ k v) x⟫_ℝ ∂μ
      = ∫ x : G, u x * ∫ y : G, k (x, y) * v y ∂μ ∂μ := integral_congr_ae <| by
        filter_upwards [coeFn_integralKernelCLM μ k v] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∫ x : G, ∫ y : G, u x * k (x, y) * v y ∂μ ∂μ := integral_congr_ae <| by
        filter_upwards [hae] with x hx
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
    _ = ∫ p : G × G, u p.1 * k p * v p.2 ∂(μ.prod μ) :=
        (integral_prod (fun p : G × G ↦ u p.1 * k p * v p.2) hk_int).symm

private lemma isSelfAdjoint_integralKernelCLM {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] {k : C(G × G, ℝ)} (hk_symm : ∀ x y : G, k (x, y) = k (y, x)) :
    IsSelfAdjoint (integralKernelCLM μ k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪integralKernelCLM μ k u, v⟫_ℝ = ⟪u, integralKernelCLM μ k v⟫_ℝ
  rw [real_inner_comm, inner_integralKernelCLM, inner_integralKernelCLM, ← integral_prod_swap]
  exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show p.swap = (p.2, p.1) from rfl, hk_symm p.2 p.1]; ring)

/-- The Mercer eigenvalue attached to the real character index `i : RealCharIndex G` for a
translation-invariant kernel `k : G → G → ℝ`: `λ_i = ∫ u, k u 0 * Re(χ_i u) ∂μ`. -/
@[expose] def compactAbelianEigenvalue {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) (k : G → G → ℝ) (i : RealCharIndex G) : ℝ :=
  ∫ u : G, k u 0 * (i.toPontryaginDual (Multiplicative.ofAdd u) : ℂ).re ∂μ

/-- Definitional formula for `MeasureTheory.compactAbelianEigenvalue`. -/
theorem compactAbelianEigenvalue_def {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) (k : G → G → ℝ) (i : RealCharIndex G) :
    compactAbelianEigenvalue μ k i =
      ∫ u : G, k u 0 * (i.toPontryaginDual (Multiplicative.ofAdd u) : ℂ).re ∂μ := rfl

private lemma kernel_eq_sub_zero {G : Type*} [AddCommGroup G] {k : G → G → ℝ}
    (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y) (x y : G) : k x y = k (x - y) 0 := by
  have h := (hk_trans x y (-y)).symm; rwa [add_neg_cancel, ← sub_eq_add_neg] at h

section KernelSpectral

universe u
variable {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] [T2Space G] in
private lemma integral_kernel_mul_char_eq (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y)
    (χ : PontryaginDual (Multiplicative G)) (x : G) :
    ∫ y : G, (k x y : ℂ) * (χ (Multiplicative.ofAdd y) : ℂ) ∂μ =
      ((∫ u : G, k u 0 * (χ (Multiplicative.ofAdd u) : ℂ).re ∂μ : ℝ) : ℂ) *
        (χ (Multiplicative.ofAdd x) : ℂ) := by
  have hsymm (u : G) : k (-u) 0 = k u 0 := by
    rw [← zero_sub u, ← kernel_eq_sub_zero hk_trans 0 u]
    simpa using (hk_psd.isHermitian.apply 0 u).symm
  have hInv : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddHaarMeasure_of_isFiniteMeasure μ
  have h_im_zero :
      (∫ u : G, (k u 0 : ℂ) * star (χ (Multiplicative.ofAdd u) : ℂ) ∂μ) =
        ((∫ u : G, k u 0 * (χ (Multiplicative.ofAdd u) : ℂ).re ∂μ : ℝ) : ℂ) := by
    have hconj : (∫ u : G, (k u 0 : ℂ) * star (χ (Multiplicative.ofAdd u) : ℂ) ∂μ) =
        ∫ u : G, (k u 0 : ℂ) * (χ (Multiplicative.ofAdd u) : ℂ) ∂μ := by
      rw [← integral_neg_eq_self _ μ]; refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only; rw [hsymm u, ofAdd_neg, _root_.map_inv, Circle.coe_inv_eq_conj,
        Complex.star_def, starRingEnd_self_apply]
    have hkc : Continuous fun u : G ↦ (k u 0 : ℂ) :=
      Complex.continuous_ofReal.comp (hk_cont.comp (continuous_id.prodMk continuous_const))
    have hχc : Continuous fun u : G ↦ (χ (Multiplicative.ofAdd u) : ℂ) :=
      continuous_subtypeVal.comp (map_continuous χ)
    have h1 : Integrable
        (fun u : G ↦ (k u 0 : ℂ) * star (χ (Multiplicative.ofAdd u) : ℂ)) μ :=
      continuous_integrable μ (hkc.mul hχc.star)
    have h2 : Integrable (fun u : G ↦ (k u 0 : ℂ) * (χ (Multiplicative.ofAdd u) : ℂ)) μ :=
      continuous_integrable μ (hkc.mul hχc)
    rw [show (∫ u : G, (k u 0 : ℂ) * star (χ (Multiplicative.ofAdd u) : ℂ) ∂μ) =
        (1 / 2 : ℂ) * ((∫ u : G, (k u 0 : ℂ) * star (χ (Multiplicative.ofAdd u) : ℂ) ∂μ) +
          ∫ u : G, (k u 0 : ℂ) * (χ (Multiplicative.ofAdd u) : ℂ) ∂μ) by rw [← hconj]; ring,
      ← integral_add h1 h2, ← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
    rw [Complex.ofReal_mul]; apply Complex.ext <;> simp; ring
  calc ∫ y : G, (k x y : ℂ) * (χ (Multiplicative.ofAdd y) : ℂ) ∂μ
      = ∫ y : G, (k x (x + y) : ℂ) * (χ (Multiplicative.ofAdd (x + y)) : ℂ) ∂μ :=
        (integral_add_left_eq_self (μ := μ)
          (fun y : G ↦ (k x y : ℂ) * (χ (Multiplicative.ofAdd y) : ℂ)) x).symm
    _ = ∫ u : G, (k x (x - u) : ℂ) * (χ (Multiplicative.ofAdd (x - u)) : ℂ) ∂μ := by
        simpa [sub_eq_add_neg] using (integral_neg_eq_self
          (fun y : G ↦ (k x (x + y) : ℂ) * (χ (Multiplicative.ofAdd (x + y)) : ℂ)) μ).symm
    _ = ∫ u : G, ((k u 0 : ℂ) * star (χ (Multiplicative.ofAdd u) : ℂ)) *
          (χ (Multiplicative.ofAdd x) : ℂ) ∂μ := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
        rw [kernel_eq_sub_zero hk_trans x (x - u), sub_sub_cancel, sub_eq_add_neg, ofAdd_add,
          ofAdd_neg, _root_.map_mul, _root_.map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
          Complex.star_def]; ring
    _ = _ := by rw [integral_mul_const, h_im_zero]

omit [SecondCountableTopology G] [T2Space G] in
/-- Pointwise eigenfunction equation: every real character `realCharFun i` is an exact pointwise
eigenfunction of `k` with eigenvalue `compactAbelianEigenvalue μ k i`. -/
theorem integral_mul_realCharFun_eq (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k)) (hk_psd : Matrix.PosSemidef k)
    (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y) (i : RealCharIndex G) (x : G) :
    ∫ y : G, k x y * realCharFun i y ∂μ =
      compactAbelianEigenvalue μ k i * realCharFun i x := by
  have heig := integral_kernel_mul_char_eq μ hk_cont hk_psd hk_trans i.toPontryaginDual x
  have hint : Integrable (fun y : G ↦
      (k x y : ℂ) * (i.toPontryaginDual (Multiplicative.ofAdd y) : ℂ)) μ :=
    continuous_integrable μ ((Complex.continuous_ofReal.comp
      (hk_cont.comp (continuous_const.prodMk continuous_id))).mul
      (continuous_subtypeVal.comp (map_continuous i.toPontryaginDual)))
  have hre_int : ∫ y : G, k x y * (i.toPontryaginDual (Multiplicative.ofAdd y) : ℂ).re ∂μ =
      compactAbelianEigenvalue μ k i *
        (i.toPontryaginDual (Multiplicative.ofAdd x) : ℂ).re := by
    have h := congrArg Complex.re heig
    change (Complex.reCLM (∫ y : G, (k x y : ℂ) *
        (i.toPontryaginDual (Multiplicative.ofAdd y) : ℂ) ∂μ)) = _ at h
    rw [← Complex.reCLM.integral_comp_comm hint] at h
    simpa [Complex.reCLM_apply, compactAbelianEigenvalue_def] using h
  have him_int : ∫ y : G, k x y * (i.toPontryaginDual (Multiplicative.ofAdd y) : ℂ).im ∂μ =
      compactAbelianEigenvalue μ k i *
        (i.toPontryaginDual (Multiplicative.ofAdd x) : ℂ).im := by
    have h := congrArg Complex.im heig
    change (Complex.imCLM (∫ y : G, (k x y : ℂ) *
        (i.toPontryaginDual (Multiplicative.ofAdd y) : ℂ) ∂μ)) = _ at h
    rw [← Complex.imCLM.integral_comp_comm hint] at h
    simpa [Complex.imCLM_apply, compactAbelianEigenvalue_def] using h
  cases i with
  | selfConj χ => simpa [realCharFun_selfConj] using hre_int
  | cosPart p =>
    simp only [realCharFun_cosPart, RealCharIndex.toPontryaginDual_cosPart] at hre_int ⊢
    rw [show (fun y : G ↦ k x y * (Real.sqrt 2 * (p.rep (Multiplicative.ofAdd y) : ℂ).re)) =
        fun y ↦ Real.sqrt 2 * (k x y * (p.rep (Multiplicative.ofAdd y) : ℂ).re) by ext y; ring,
      integral_const_mul, hre_int]; ring
  | sinPart p =>
    simp only [realCharFun_sinPart, RealCharIndex.toPontryaginDual_sinPart] at him_int ⊢
    rw [show (fun y : G ↦ k x y * (Real.sqrt 2 * (p.rep (Multiplicative.ofAdd y) : ℂ).im)) =
        fun y ↦ Real.sqrt 2 * (k x y * (p.rep (Multiplicative.ofAdd y) : ℂ).im) by ext y; ring,
      integral_const_mul, him_int]; ring

omit [T2Space G] in
/-- Operator eigenfunction equation: `integralKernelCLM μ k` acts diagonally on
`realCharHilbertBasis μ` with eigenvalues `compactAbelianEigenvalue μ k`. -/
theorem integralKernelCLM_realCharHilbertBasis (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y)
    (i : RealCharIndex G) :
    integralKernelCLM μ ⟨Function.uncurry k, hk_cont⟩ (realCharHilbertBasis μ i) =
      compactAbelianEigenvalue μ k i • realCharHilbertBasis μ i := by
  rw [coe_realCharHilbertBasis]; refine Lp.ext ?_
  filter_upwards [coeFn_integralKernelCLM μ ⟨Function.uncurry k, hk_cont⟩ (realCharLp μ i),
    Lp.coeFn_smul (compactAbelianEigenvalue μ k i) (realCharLp μ i),
    coeFn_realCharLp μ i] with x hx hsmul hchar
  rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, hchar]
  have hint : ∫ y : G, k x y * (realCharLp μ i : G → ℝ) y ∂μ =
      ∫ y : G, k x y * realCharFun i y ∂μ :=
    integral_congr_ae ((coeFn_realCharLp μ i).mono fun y hy ↦ by dsimp only; rw [hy])
  simpa [Function.uncurry] using
    hint.trans (integral_mul_realCharFun_eq μ hk_cont hk_psd hk_trans i x)

private lemma continuous_ball_nhds_prod {X : Type*} [TopologicalSpace X] (k : C(X × X, ℝ))
    {δ : ℝ} (hδ : 0 < δ) (p : X × X) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧
      ∀ y₁ ∈ U, ∀ y₂ ∈ V, |k (y₁, y₂) - k p| < δ := by
  rcases mem_nhds_prod_iff.mp (k.continuous.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hδ)) with ⟨U', hU', V', hV', hUV⟩
  obtain ⟨U, hUU', hUo, hp1⟩ := mem_nhds_iff.mp hU'
  obtain ⟨V, hVV', hVo, hp2⟩ := mem_nhds_iff.mp hV'
  exact ⟨U, V, hUo, hVo, hp1, hp2, fun y₁ hy₁ y₂ hy₂ ↦ by
    simpa [Real.dist_eq] using hUV (Set.mk_mem_prod (hUU' hy₁) (hVV' hy₂))⟩

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] [SecondCountableTopology G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_continuous_feature_of_posSemidef {k : G → G → ℝ}
    (hk_cont : Continuous (Function.uncurry k)) (hk_psd : Matrix.PosSemidef k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : G → H), Continuous Φ ∧ ∀ x y : G, ⟪Φ x, Φ y⟫_ℝ = k x y := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk_psd⟩
  let H_k := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k)
  let Φ : G → H_k := fun x ↦ RKHS.kerFun H_k x 1
  have hk_eq (x y : G) : RKHS.kernel H_k x y 1 = k x y := by
    rw [RKHS.OfKernel.kernel_ofKernel]; simp
  have hΦ_inn (x y : G) : ⟪Φ x, Φ y⟫_ℝ = k x y :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk_eq).2 x y
  have hk_symm (x y : G) : k x y = k y x := hk_psd.isHermitian.apply y x
  refine ⟨H_k, inferInstance, inferInstance, inferInstance, Φ, ?_, hΦ_inn⟩
  rw [continuous_iff_continuousAt]; intro x₀
  have hsq : Tendsto (fun x : G ↦ ‖Φ x - Φ x₀‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
    rw [show (fun x : G ↦ ‖Φ x - Φ x₀‖ ^ 2) = fun x ↦ k x x - 2 * k x x₀ + k x₀ x₀ from
      funext fun x ↦ by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          hΦ_inn x x, hΦ_inn x₀ x, hΦ_inn x x₀, hΦ_inn x₀ x₀, hk_symm x₀ x]; ring]
    have hc : Continuous fun x : G ↦ k x x - 2 * k x x₀ + k x₀ x₀ :=
      ((hk_cont.comp (continuous_id.prodMk continuous_id)).sub
        (continuous_const.mul (hk_cont.comp (continuous_id.prodMk continuous_const)))).add
        continuous_const
    simpa only [show k x₀ x₀ - 2 * k x₀ x₀ + k x₀ x₀ = 0 by ring] using
      (hc.continuousAt (x := x₀)).tendsto
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero,
    show (fun x : G ↦ ‖Φ x - Φ x₀‖) = Real.sqrt ∘ (fun x ↦ ‖Φ x - Φ x₀‖ ^ 2) from
      funext fun x ↦ (Real.sqrt_sq (norm_nonneg _)).symm, ← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp hsq

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [BorelSpace G] in
private lemma norm_sq_integral_eq_iterated_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (μ : Measure G) {F : G → H}
    (hF_int : Integrable F μ) :
    ‖∫ x : G, F x ∂μ‖ ^ 2 = ∫ x : G, ∫ y : G, ⟪F x, F y⟫_ℝ ∂μ ∂μ := by
  set v : H := ∫ y : G, F y ∂μ
  rw [← real_inner_self_eq_norm_sq, real_inner_comm]
  calc ⟪v, ∫ x : G, F x ∂μ⟫_ℝ
      = (innerSL ℝ v) (∫ x : G, F x ∂μ) := rfl
    _ = ∫ x : G, (innerSL ℝ v) (F x) ∂μ := (ContinuousLinearMap.integral_comp_comm _ hF_int).symm
    _ = ∫ x : G, ∫ y : G, ⟪F x, F y⟫_ℝ ∂μ ∂μ := integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [innerSL_apply_apply]; rw [real_inner_comm]
        exact (ContinuousLinearMap.integral_comp_comm (innerSL ℝ (F x)) hF_int).symm)

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] in
/-- If `k : C(G × G, ℝ)` is symmetric and positive semidefinite, then
`integralKernelCLM μ k` is a positive operator on `Lp ℝ 2 μ`. -/
theorem isPositive_integralKernelCLM_of_posSemidef (μ : Measure G) [IsProbabilityMeasure μ]
    {k : C(G × G, ℝ)} (hk_psd : Matrix.PosSemidef fun x y ↦ k (x, y)) :
    (integralKernelCLM μ k).IsPositive := by
  have hk_symm (x y : G) : k (x, y) = k (y, x) := hk_psd.isHermitian.apply y x
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_integralKernelCLM μ hk_symm, fun u ↦ ?_⟩; rw [real_inner_comm]
  obtain ⟨H, _, _, _, Φ, hΦ_cont, hΦ_inn⟩ :=
    exists_continuous_feature_of_posSemidef (show Continuous (Function.uncurry fun x y ↦ k (x, y))
      from k.continuous) hk_psd
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ_cont.continuousOn
  have hu_int : Integrable (fun x : G ↦ |u x|) μ := ((Lp.memLp u).integrable one_le_two).norm
  let F : G → H := fun x ↦ u x • Φ x
  have hF_int : Integrable F μ := (hu_int.mul_const M).mono'
    ((Lp.memLp u).aestronglyMeasurable.smul hΦ_cont.aestronglyMeasurable) (.of_forall fun x ↦ by
      dsimp only [F]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x (Set.mem_univ x)) (abs_nonneg _))
  have heq : ‖∫ x : G, F x ∂μ‖ ^ 2 = ⟪u, integralKernelCLM μ k u⟫_ℝ := by
    rw [norm_sq_integral_eq_iterated_inner μ hF_int, inner_integralKernelCLM,
      integral_prod _ (integrable_lp_mul_kernel_mul_lp μ k u u)]
    refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
    dsimp only [F]; rw [real_inner_smul_left, real_inner_smul_right, hΦ_inn x y]; ring
  exact heq ▸ sq_nonneg _

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] in
private lemma inner_indicator_prod_kernel (μ : Measure G) [IsProbabilityMeasure μ]
    (k : C(G × G, ℝ)) {U V : Set G} (hUo : IsOpen U) (hVo : IsOpen V) (c d : ℝ) :
    ⟪indicatorConstLp 2 hUo.measurableSet (measure_ne_top μ U) c, integralKernelCLM μ k
        (indicatorConstLp 2 hVo.measurableSet (measure_ne_top μ V) d)⟫_ℝ =
      c * d * ∫ p in U ×ˢ V, k p ∂(μ.prod μ) := by
  rw [inner_integralKernelCLM]
  have hint_eq : (fun p : G × G ↦
      indicatorConstLp 2 hUo.measurableSet (measure_ne_top μ U) c p.1 * k p *
        indicatorConstLp 2 hVo.measurableSet (measure_ne_top μ V) d p.2) =ᵐ[μ.prod μ]
      (U ×ˢ V).indicator (fun q ↦ c * d * k q) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (indicatorConstLp_coeFn
        (p := 2) (μ := μ) (hs := hUo.measurableSet) (hμs := measure_ne_top μ U) (c := c)),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (μ := μ)
        (hs := hVo.measurableSet) (hμs := measure_ne_top μ V) (c := d))] with p hp1 hp2
    dsimp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2]
    by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ V
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_mem (Set.mk_mem_prod h1 h2)]; ring
    · simp [h1, h2, show p ∉ U ×ˢ V from fun h ↦ h2 h.2]
    · simp [h1, h2, show p ∉ U ×ˢ V from fun h ↦ h1 h.1]
    · simp [h1, h2, show p ∉ U ×ˢ V from fun h ↦ h1 h.1]
  rw [integral_congr_ae hint_eq, integral_indicator (hUo.measurableSet.prod hVo.measurableSet),
    integral_const_mul]

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] in
/-- If `integralKernelCLM μ k` is a positive operator for a symmetric continuous kernel `k` and
open-positive measure `μ`, then `k` is positive semidefinite. -/
theorem posSemidef_of_isPositive_integralKernelCLM (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {k : C(G × G, ℝ)} (hk_symm : ∀ x y : G, k (x, y) = k (y, x))
    (hpos : (integralKernelCLM μ k).IsPositive) :
    Matrix.PosSemidef fun x y : G ↦ k (x, y) := by
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ by simp [hk_symm a b],
    fun {ι : Type} _ v c ↦ ?_⟩
  let n := Fintype.card ι; let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  rw [show (∑ i : ι, ∑ j : ι, star (c i) * k (v i, v j) * c j) =
      ∑ i : Fin n, ∑ j : Fin n, c (e i) * c (e j) * k (v (e i), v (e j)) by
    rw [← Fintype.sum_equiv e]; intro i; rw [← Fintype.sum_equiv e]; intro j
    simp [star_trivial]; ring]
  set x := fun i : Fin n ↦ v (e i); set d := fun i : Fin n ↦ c (e i)
  suffices h_le : -(∑ i : Fin n, ∑ j : Fin n, d i * d j * k (x i, x j)) ≤ 0 by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  set S : ℝ := ∑ i : Fin n, |d i|; have hS_pos : 0 < S ^ 2 + 1 := by positivity
  choose U_ij V_ij hUo_ij hVo_ij hxi_ij hxj_ij hosc_ij using
    fun i j : Fin n ↦ continuous_ball_nhds_prod k (div_pos hε hS_pos) (x i, x j)
  let B (i : Fin n) : Set G := (⋂ j : Fin n, U_ij i j) ∩ (⋂ j : Fin n, V_ij j i)
  have hBo (i : Fin n) : IsOpen (B i) :=
    (isOpen_iInter_of_finite fun j ↦ hUo_ij i j).inter
      (isOpen_iInter_of_finite fun j ↦ hVo_ij j i)
  have hB_pos (i : Fin n) : 0 < μ.real (B i) := ENNReal.toReal_pos
    ((hBo i).measure_pos μ ⟨x i, Set.mem_iInter.mpr fun j ↦ hxi_ij i j,
      Set.mem_iInter.mpr fun j ↦ hxj_ij j i⟩).ne' (measure_ne_top μ _)
  let b (i : Fin n) : Lp ℝ 2 μ := indicatorConstLp 2 (hBo i).measurableSet
    (measure_ne_top μ (B i)) (d i / μ.real (B i))
  have hu_pos : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪b i, integralKernelCLM μ k (b j)⟫_ℝ := by
    have h0 := hpos.inner_nonneg_right (∑ i : Fin n, b i)
    rw [map_sum, sum_inner] at h0; simpa only [inner_sum] using h0
  have hterm_diff (i j : Fin n) :
      ⟪b i, integralKernelCLM μ k (b j)⟫_ℝ - d i * d j * k (x i, x j) ≤
        |d i| * |d j| * (ε / (S ^ 2 + 1)) := by
    let B_ij : Set (G × G) := B i ×ˢ B j
    have hB_real : (μ.prod μ).real B_ij = μ.real (B i) * μ.real (B j) := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
    have hB_pos' : 0 < (μ.prod μ).real B_ij := hB_real ▸ mul_pos (hB_pos i) (hB_pos j)
    have hK_int : IntegrableOn k B_ij (μ.prod μ) :=
      (continuous_integrable (μ.prod μ) k.continuous).integrableOn
    have hrewrite : ⟪b i, integralKernelCLM μ k (b j)⟫_ℝ - d i * d j * k (x i, x j) =
        ((d i * d j) / (μ.prod μ).real B_ij) *
          ∫ p in B_ij, (k p - k (x i, x j)) ∂(μ.prod μ) := by
      rw [inner_indicator_prod_kernel μ k (hBo i) (hBo j)]
      change _ = ((d i * d j) / (μ.prod μ).real (B i ×ˢ B j)) *
        ∫ p in B i ×ˢ B j, (k p - k (x i, x j)) ∂(μ.prod μ)
      rw [integral_sub hK_int (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
        smul_eq_mul, ← show B_ij = B i ×ˢ B j from rfl, hB_real]
      have h1 := (hB_pos i).ne'; have h2 := (hB_pos j).ne'; field_simp
    have hint_abs : |∫ p in B_ij, (k p - k (x i, x j)) ∂(μ.prod μ)| ≤
        (μ.prod μ).real B_ij * (ε / (S ^ 2 + 1)) := by
      refine (Real.norm_eq_abs _).symm ▸ (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on (f := fun p ↦ ‖k p - k (x i, x j)‖)
          (g := fun _ ↦ ε / (S ^ 2 + 1))
          (hK_int.sub (integrableOn_const (measure_ne_top _ _))).norm
          (integrableOn_const (C := ε / (S ^ 2 + 1)) (measure_ne_top _ _))
          ((hBo i).measurableSet.prod (hBo j).measurableSet) fun p hp ↦ ?_).trans_eq
          (by rw [setIntegral_const, smul_eq_mul]))
      rw [Real.norm_eq_abs]
      exact (hosc_ij i j p.1 (Set.mem_iInter.mp hp.1.1 j) p.2 (Set.mem_iInter.mp hp.2.2 i)).le
    calc ⟪b i, integralKernelCLM μ k (b j)⟫_ℝ - d i * d j * k (x i, x j)
        ≤ |⟪b i, integralKernelCLM μ k (b j)⟫_ℝ - d i * d j * k (x i, x j)| := le_abs_self _
      _ = (|d i| * |d j| / (μ.prod μ).real B_ij) *
            |∫ p in B_ij, (k p - k (x i, x j)) ∂(μ.prod μ)| := by
          rw [hrewrite, abs_mul, abs_div, abs_mul, abs_of_pos hB_pos']
      _ ≤ (|d i| * |d j| / (μ.prod μ).real B_ij) *
            ((μ.prod μ).real B_ij * (ε / (S ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hint_abs (by positivity)
      _ = |d i| * |d j| * (ε / (S ^ 2 + 1)) := by have hne := hB_pos'.ne'; field_simp
  have hsum_diff : (∑ i : Fin n, ∑ j : Fin n, ⟪b i, integralKernelCLM μ k (b j)⟫_ℝ) -
      ∑ i : Fin n, ∑ j : Fin n, d i * d j * k (x i, x j) ≤ S ^ 2 * (ε / (S ^ 2 + 1)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_diff i j).trans_eq ?_
    have hsq : S ^ 2 = ∑ i, ∑ j, |d i| * |d j| := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hsq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hS : S ^ 2 * (ε / (S ^ 2 + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hS_pos]; nlinarith
  linarith

omit [SecondCountableTopology G] [T2Space G] in
/-- Every eigenvalue `compactAbelianEigenvalue μ k i` of a continuous positive-semidefinite
translation-invariant kernel is nonnegative. -/
theorem compactAbelianEigenvalue_nonneg (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y)
    (i : RealCharIndex G) : 0 ≤ compactAbelianEigenvalue μ k i := by
  classical
  obtain ⟨H_k, _, _, _, Φ, hΦ_cont, hΦ_inn⟩ :=
    exists_continuous_feature_of_posSemidef hk_cont hk_psd
  let F : G → H_k := fun x ↦ realCharFun i x • Φ x
  have hF_int : Integrable F μ := continuous_integrable μ ((realCharFun i).continuous.smul hΦ_cont)
  have heq : ‖∫ x : G, F x ∂μ‖ ^ 2 = compactAbelianEigenvalue μ k i := by
    rw [norm_sq_integral_eq_iterated_inner μ hF_int]
    calc ∫ x : G, ∫ y : G, ⟪F x, F y⟫_ℝ ∂μ ∂μ
        = ∫ x : G, realCharFun i x * ∫ y : G, k x y * realCharFun i y ∂μ ∂μ :=
            integral_congr_ae (.of_forall fun x ↦ by
              dsimp only; rw [← integral_const_mul]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only [F]; rw [real_inner_smul_left, real_inner_smul_right, hΦ_inn x y]; ring)
      _ = ∫ x : G, compactAbelianEigenvalue μ k i * (realCharFun i x * realCharFun i x) ∂μ :=
          integral_congr_ae (.of_forall fun x ↦ by
            dsimp only; rw [integral_mul_realCharFun_eq μ hk_cont hk_psd hk_trans i x]; ring)
      _ = compactAbelianEigenvalue μ k i := by
          rw [integral_const_mul]; simp [integral_realCharFun_mul μ i i]
  exact heq ▸ sq_nonneg _

omit [T2Space G] in
private lemma posSemidef_remainder_kernel (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y)
    (F : Finset (RealCharIndex G)) :
    Matrix.PosSemidef (fun x y : G ↦ k x y -
        ∑ i ∈ F, compactAbelianEigenvalue μ k i * realCharFun i x * realCharFun i y) := by
  let lam := compactAbelianEigenvalue μ k
  let rFun : C(G × G, ℝ) := ⟨fun p ↦ k p.1 p.2 -
    ∑ i ∈ F, lam i * realCharFun i p.1 * realCharFun i p.2, by fun_prop⟩
  have hr_symm (x y : G) : rFun (x, y) = rFun (y, x) := by
    simp only [rFun, ContinuousMap.coe_mk]; congr 1
    exacts [hk_psd.isHermitian.apply y x, Finset.sum_congr rfl fun i _ ↦ by ring]
  let kC : C(G × G, ℝ) := ⟨Function.uncurry k, hk_cont⟩
  have hkC_pos := isPositive_integralKernelCLM_of_posSemidef μ hk_psd (k := kC)
  refine posSemidef_of_isPositive_integralKernelCLM μ hr_symm ?_
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_integralKernelCLM μ hr_symm, fun u ↦ ?_⟩; rw [real_inner_comm]
  have hinner_diff :
      ⟪u, integralKernelCLM μ rFun u⟫_ℝ = ⟪u, integralKernelCLM μ kC u⟫_ℝ -
        ∑ i ∈ F, lam i * ⟪u, realCharHilbertBasis μ i⟫_ℝ ^ 2 := by
    rw [inner_integralKernelCLM, inner_integralKernelCLM]
    have hint2 (i) (_ : i ∈ F) : Integrable (fun p : G × G ↦ u p.1 *
        (lam i * realCharFun i p.1 * realCharFun i p.2) * u p.2) (μ.prod μ) :=
      integrable_lp_mul_kernel_mul_lp μ
        ⟨fun p ↦ lam i * realCharFun i p.1 * realCharFun i p.2, by fun_prop⟩ u u
    have hrew : (fun p : G × G ↦ u p.1 * rFun p * u p.2) = fun p ↦ u p.1 * kC p * u p.2 -
        ∑ i ∈ F, u p.1 * (lam i * realCharFun i p.1 * realCharFun i p.2) * u p.2 := by
      ext p; simp only [rFun, kC, ContinuousMap.coe_mk, Function.uncurry, mul_sub, sub_mul,
        Finset.sum_mul, Finset.mul_sum]
    rw [hrew, integral_sub (integrable_lp_mul_kernel_mul_lp μ kC u u)
      (integrable_finsetSum F hint2), integral_finsetSum F hint2]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun p : G × G ↦ u p.1 * (lam i * realCharFun i p.1 * realCharFun i p.2) * u p.2) =
        fun p ↦ (lam i * (u p.1 * realCharFun i p.1)) * (u p.2 * realCharFun i p.2) by
          ext p; ring, integral_prod_mul (fun x ↦ lam i * (u x * realCharFun i x))
        (fun y ↦ u y * realCharFun i y), integral_const_mul]
    have hcoord : ∫ x : G, u x * realCharFun i x ∂μ =
        ⟪u, realCharHilbertBasis μ i⟫_ℝ := by
      rw [coe_realCharHilbertBasis, PontryaginDual.realCharLp, real_inner_comm, L2.inner_def]
      exact integral_congr_ae <| (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)
        (realCharFun i)).mono fun x hx ↦ by dsimp only; rw [hx, RCLike.inner_apply, conj_trivial]
    rw [hcoord, sq]; ring
  rw [hinner_diff]; let b := realCharHilbertBasis μ
  let uF : Lp ℝ 2 μ := ∑ i ∈ F, ⟪b i, u⟫_ℝ • b i; let uPerp : Lp ℝ 2 μ := u - uF
  have hTuF : integralKernelCLM μ kC uF = ∑ i ∈ F, (lam i * ⟪b i, u⟫_ℝ) • b i := by
    simp only [uF, map_sum, map_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [b, lam]
    rw [integralKernelCLM_realCharHilbertBasis μ hk_cont hk_psd hk_trans i, smul_smul]; ring_nf
  have h_orth (i) (hi : i ∈ F) : ⟪b i, uPerp⟫_ℝ = 0 := by
    simp only [uPerp, inner_sub_right, uF, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [b.orthonormal.2 hj.symm, mul_zero])
      (fun h ↦ absurd hi h), inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
  have hadj := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hkC_pos.isSelfAdjoint)
    uF uPerp
  have h1 : ⟪uF, integralKernelCLM μ kC uPerp⟫_ℝ = 0 := by
    change ⟪integralKernelCLM μ kC uF, uPerp⟫_ℝ =
      ⟪uF, integralKernelCLM μ kC uPerp⟫_ℝ at hadj
    rw [← hadj, hTuF, sum_inner]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, conj_trivial, h_orth i hi, mul_zero]
  have h2 : ⟪uPerp, integralKernelCLM μ kC uF⟫_ℝ = 0 := by
    rw [hTuF, inner_sum]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_right, real_inner_comm (b i) uPerp, h_orth i hi, mul_zero]
  have h3 : ⟪uF, integralKernelCLM μ kC uF⟫_ℝ =
      ∑ i ∈ F, lam i * ⟪u, b i⟫_ℝ ^ 2 := by
    rw [hTuF, inner_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_smul_right, sum_inner]; simp_rw [inner_smul_left, conj_trivial]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [b.orthonormal.2 hj, mul_zero])
      (fun h ↦ absurd hi h), inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
    rw [real_inner_comm u (b i), sq]; ring
  rw [show ⟪u, integralKernelCLM μ kC u⟫_ℝ =
      ⟪uF, integralKernelCLM μ kC uF⟫_ℝ + ⟪uPerp, integralKernelCLM μ kC uPerp⟫_ℝ by
    conv_lhs => rw [show u = uF + uPerp by simp [uPerp]]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]; ring,
    h3, add_sub_cancel_left]
  exact hkC_pos.inner_nonneg_right uPerp

omit [T2Space G] in
/-- Summability of the Mercer eigenvalues `compactAbelianEigenvalue μ k` for any continuous
positive-semidefinite translation-invariant kernel `k : G → G → ℝ`. -/
theorem summable_compactAbelianEigenvalue (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y) :
    Summable (compactAbelianEigenvalue μ k) := by
  refine summable_of_sum_le (c := k 0 0)
    (fun i ↦ compactAbelianEigenvalue_nonneg μ hk_cont hk_psd hk_trans i) (fun F ↦ ?_)
  have hdiag (x : G) : ∑ i ∈ F,
      compactAbelianEigenvalue μ k i * realCharFun i x * realCharFun i x ≤ k 0 0 := by
    have h0 := (posSemidef_remainder_kernel μ hk_cont hk_psd hk_trans F).diag_nonneg (i := x)
    have hkx : k x x = k 0 0 := by have h := hk_trans x x (-x); simpa using h.symm
    linarith
  have hmono := integral_mono (continuous_integrable μ (by fun_prop : Continuous fun x : G ↦
    ∑ i ∈ F, compactAbelianEigenvalue μ k i * realCharFun i x * realCharFun i x))
    (integrable_const _) hdiag
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    integral_finsetSum F fun i _ ↦ continuous_integrable μ (by fun_prop)] at hmono
  have hterm (i : RealCharIndex G) (_ : i ∈ F) :
      ∫ x : G, compactAbelianEigenvalue μ k i * realCharFun i x * realCharFun i x ∂μ =
        compactAbelianEigenvalue μ k i := by
    classical
    rw [show (fun x : G ↦ compactAbelianEigenvalue μ k i * realCharFun i x * realCharFun i x) =
        fun x ↦ compactAbelianEigenvalue μ k i * (realCharFun i x * realCharFun i x) by
          ext x; ring, integral_const_mul]
    simp [integral_realCharFun_mul μ i i]
  rwa [Finset.sum_congr rfl hterm] at hmono

/-- Uniform (norm) convergence in `C(G × G, ℝ)` of the Mercer eigenfunction series to
`ContinuousMap.uncurry k`. -/
theorem hasSum_continuousMap_compactAbelian_mercer (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y) :
    HasSum (fun i : RealCharIndex G ↦
        compactAbelianEigenvalue μ k i •
          ((realCharFun i).comp ContinuousMap.fst * (realCharFun i).comp ContinuousMap.snd))
      ⟨Function.uncurry k, hk_cont⟩ := by
  classical
  let term : RealCharIndex G → C(G × G, ℝ) := fun i ↦ compactAbelianEigenvalue μ k i •
    ((realCharFun i).comp ContinuousMap.fst * (realCharFun i).comp ContinuousMap.snd)
  have hsum_lam := summable_compactAbelianEigenvalue μ hk_cont hk_psd hk_trans
  have hnorm_le (i : RealCharIndex G) : ‖term i‖ ≤ 2 * compactAbelianEigenvalue μ k i := by
    have hlam := compactAbelianEigenvalue_nonneg μ hk_cont hk_psd hk_trans i
    rw [ContinuousMap.norm_le _ (mul_nonneg zero_le_two hlam)]; intro p
    simp only [term, smul_apply, _root_.mul_apply, ContinuousMap.comp_apply,
      ContinuousMap.fst_apply, ContinuousMap.snd_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hlam]
    calc compactAbelianEigenvalue μ k i * (|realCharFun i p.1| * |realCharFun i p.2|)
        ≤ compactAbelianEigenvalue μ k i * (Real.sqrt 2 * Real.sqrt 2) := by
          gcongr; exacts [abs_realCharFun_le_sqrt_two i p.1, abs_realCharFun_le_sqrt_two i p.2]
      _ = 2 * compactAbelianEigenvalue μ k i := by rw [Real.mul_self_sqrt zero_le_two]; ring
  have hs := (Summable.of_norm_bounded (hsum_lam.mul_left 2) hnorm_le).hasSum
  set S : C(G × G, ℝ) := ∑' i, term i
  let kC : C(G × G, ℝ) := ⟨Function.uncurry k, hk_cont⟩
  suffices hSk : S = kC by simpa [kC, ← hSk] using hs
  have hS_op : integralKernelCLM μ S = integralKernelCLM μ kC := by
    have h1 (j : RealCharIndex G) : integralKernelCLM μ S (realCharHilbertBasis μ j) =
        integralKernelCLM μ kC (realCharHilbertBasis μ j) := by
      rw [integralKernelCLM_realCharHilbertBasis μ hk_cont hk_psd hk_trans j,
        coe_realCharHilbertBasis]; refine Lp.ext ?_
      filter_upwards [coeFn_integralKernelCLM μ S (realCharLp μ j),
        Lp.coeFn_smul (compactAbelianEigenvalue μ k j) (realCharLp μ j),
        coeFn_realCharLp μ j] with x hx hsmul hchar
      rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, hchar]
      have hterm_int (i : RealCharIndex G) :
          Integrable (fun y : G ↦ term i (x, y) * realCharFun j y) μ :=
        continuous_integrable μ (((term i).continuous.comp
          (continuous_const.prodMk continuous_id)).mul (realCharFun j).continuous)
      have hS_val : (fun y : G ↦ S (x, y) * realCharFun j y) =
          fun y ↦ ∑' i, term i (x, y) * realCharFun j y := by
        ext y; have hev := hs.map (ContinuousMap.evalCLM ℝ (x, y))
          (ContinuousMap.evalCLM ℝ (x, y)).continuous
        change (ContinuousMap.evalCLM ℝ (x, y)) S * realCharFun j y = _
        rw [← hev.tsum_eq, ← hev.summable.tsum_mul_right]; rfl
      have hdom : Summable (fun i ↦ ∫ y : G, ‖term i (x, y) * realCharFun j y‖ ∂μ) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun i ↦ ?_) (hsum_lam.mul_left (2 * Real.sqrt 2))
        have hlam := compactAbelianEigenvalue_nonneg μ hk_cont hk_psd hk_trans i
        refine (integral_mono (hterm_int i).norm (integrable_const (2 *
            compactAbelianEigenvalue μ k i * Real.sqrt 2)) fun y ↦ ?_).trans_eq (by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]; ring)
        rw [norm_mul]
        exact mul_le_mul ((ContinuousMap.norm_coe_le_norm (term i) (x, y)).trans (hnorm_le i))
          (abs_realCharFun_le_sqrt_two j y) (norm_nonneg _) (by positivity)
      have hS_int : ∫ y : G, S (x, y) * (realCharLp μ j : G → ℝ) y ∂μ =
          ∫ y : G, S (x, y) * realCharFun j y ∂μ :=
        integral_congr_ae ((coeFn_realCharLp μ j).mono fun y hy ↦ by dsimp only; rw [hy])
      rw [hS_int, hS_val, ← integral_tsum_of_summable_integral_norm hterm_int hdom]
      have heval_i (i : RealCharIndex G) : ∫ y : G, term i (x, y) * realCharFun j y ∂μ =
          if i = j then compactAbelianEigenvalue μ k j * realCharFun j x else 0 := by
        rw [show (fun y : G ↦ term i (x, y) * realCharFun j y) = fun y : G ↦
            (compactAbelianEigenvalue μ k i * realCharFun i x) *
              (realCharFun i y * realCharFun j y) by ext y; simp [term]; ring,
          integral_const_mul, integral_realCharFun_mul μ i j]
        split_ifs with h <;> simp_all [mul_comm]
      simp_rw [heval_i, tsum_ite_eq]
    exact ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (realCharHilbertBasis μ).dense_span) fun u hu ↦ by obtain ⟨j, rfl⟩ := hu; exact h1 j
  clear hs
  have hpos_imp (A B : C(G × G, ℝ)) (hAB : integralKernelCLM μ A = integralKernelCLM μ B)
      (x y : G) (hpos : 0 < A (x, y) - B (x, y)) : False := by
    rcases mem_nhds_prod_iff.mp ((A.continuous.sub B.continuous).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hpos)) with ⟨U', hU', V', hV', hUV⟩
    obtain ⟨U, hUU', hUo, hxU⟩ := mem_nhds_iff.mp hU'
    obtain ⟨V, hVV', hVo, hyV⟩ := mem_nhds_iff.mp hV'
    let indU := indicatorConstLp 2 hUo.measurableSet (measure_ne_top μ U) (1 : ℝ)
    let indV := indicatorConstLp 2 hVo.measurableSet (measure_ne_top μ V) (1 : ℝ)
    have hinner_eq : ⟪indU, integralKernelCLM μ A indV⟫_ℝ -
        ⟪indU, integralKernelCLM μ B indV⟫_ℝ = 0 := by rw [hAB, sub_self]
    rw [inner_indicator_prod_kernel μ A hUo hVo, inner_indicator_prod_kernel μ B hUo hVo,
      one_mul, one_mul, one_mul, ← integral_sub
        (continuous_integrable (μ.prod μ) A.continuous).integrableOn
        (continuous_integrable (μ.prod μ) B.continuous).integrableOn] at hinner_eq
    have h_pos_int : 0 < ∫ p in U ×ˢ V, (A p - B p) ∂(μ.prod μ) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (f := fun p ↦ A p - B p)
        ((ae_restrict_mem (hUo.measurableSet.prod hVo.measurableSet)).mono fun p hp ↦
          (hUV (Set.mk_mem_prod (hUU' hp.1) (hVV' hp.2))).le)
        (continuous_integrable (μ.prod μ) (A.continuous.sub B.continuous)).integrableOn]
      have hpos_m : 0 < (μ.prod μ) (U ×ˢ V) := by
        rw [Measure.prod_prod]; exact ENNReal.mul_pos (hUo.measure_pos μ ⟨x, hxU⟩).ne'
          (hVo.measure_pos μ ⟨y, hyV⟩).ne'
      exact lt_of_lt_of_le hpos_m (measure_mono fun p hp ↦ ⟨Function.mem_support.mpr
        (ne_of_gt (hUV (Set.mk_mem_prod (hUU' hp.1) (hVV' hp.2)))), hp⟩)
    linarith
  ext ⟨x, y⟩
  rcases lt_trichotomy (S (x, y)) (kC (x, y)) with hlt | heq | hgt
  · exact (hpos_imp kC S hS_op.symm x y (sub_pos.mpr hlt)).elim
  · exact heq
  · exact (hpos_imp S kC hS_op x y (sub_pos.mpr hgt)).elim

/-- Pointwise Mercer series convergence for continuous translation-invariant positive-semidefinite
kernels on a compact abelian group. -/
theorem hasSum_compactAbelian_mercer (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y)
    (x y : G) :
    HasSum (fun i : RealCharIndex G ↦
        compactAbelianEigenvalue μ k i * realCharFun i x * realCharFun i y) (k x y) := by
  have hs := (hasSum_continuousMap_compactAbelian_mercer μ hk_cont hk_psd hk_trans).map
    (ContinuousMap.evalCLM ℝ (x, y)) (ContinuousMap.evalCLM ℝ (x, y)).continuous
  simpa [Function.comp_def, ContinuousMap.evalCLM_apply, smul_eq_mul, mul_assoc] using hs

/-- Pointwise Mercer expansion `k x y = ∑' i, λ_i * e_i x * e_i y`. -/
theorem tsum_compactAbelian_mercer (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y)
    (x y : G) :
    k x y = ∑' i : RealCharIndex G,
      compactAbelianEigenvalue μ k i * realCharFun i x * realCharFun i y :=
  (hasSum_compactAbelian_mercer μ hk_cont hk_psd hk_trans x y).tsum_eq.symm

/-- Trace identity `∑' i, λ_i = k 0 0` for the Mercer eigenvalues of a continuous
translation-invariant positive-semidefinite kernel on a compact abelian group. -/
theorem tsum_compactAbelianEigenvalue_eq (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y) :
    ∑' i : RealCharIndex G, compactAbelianEigenvalue μ k i = k 0 0 := by
  let lam := compactAbelianEigenvalue μ k
  have hsum_lam := summable_compactAbelianEigenvalue μ hk_cont hk_psd hk_trans
  have hint_i (i : RealCharIndex G) :
      Integrable (fun x : G ↦ lam i * realCharFun i x * realCharFun i x) μ :=
    continuous_integrable μ
      ((continuous_const.mul (realCharFun i).continuous).mul (realCharFun i).continuous)
  have hdom : Summable fun i : RealCharIndex G ↦
      ∫ x : G, ‖lam i * realCharFun i x * realCharFun i x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (hsum_lam.mul_left 2)
    have hlam := compactAbelianEigenvalue_nonneg μ hk_cont hk_psd hk_trans i
    refine (integral_mono (hint_i i).norm (integrable_const (2 * lam i)) fun x ↦ ?_).trans_eq
      (by simp [smul_eq_mul]; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hlam, mul_assoc]
    calc lam i * (|realCharFun i x| * |realCharFun i x|)
        ≤ lam i * (Real.sqrt 2 * Real.sqrt 2) := by
          gcongr <;> exact abs_realCharFun_le_sqrt_two i x
      _ = 2 * lam i := by rw [Real.mul_self_sqrt zero_le_two]; ring
  calc ∑' i : RealCharIndex G, lam i
      = ∑' i : RealCharIndex G, ∫ x : G, lam i * realCharFun i x * realCharFun i x ∂μ := by
        refine tsum_congr fun i ↦ ?_; classical
        rw [show (fun x : G ↦ lam i * realCharFun i x * realCharFun i x) =
            fun x ↦ lam i * (realCharFun i x * realCharFun i x) by ext x; ring,
          integral_const_mul]; simp [integral_realCharFun_mul μ i i]
    _ = ∫ x : G, ∑' i : RealCharIndex G, lam i * realCharFun i x * realCharFun i x ∂μ :=
        integral_tsum_of_summable_integral_norm hint_i hdom
    _ = ∫ _ : G, k 0 0 ∂μ := integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← tsum_compactAbelian_mercer μ hk_cont hk_psd hk_trans x x]
        have h := hk_trans x x (-x); simpa using h.symm)
    _ = k 0 0 := by simp [smul_eq_mul]

/-- **Real Mercer spectral diagonalization theorem on compact abelian groups**: for any
second-countable compact Hausdorff topological abelian group `G` with Haar probability measure
`μ` and any continuous positive-semidefinite translation-invariant kernel `k : G → G → ℝ`,
there exist a countable index type `ι`, nonnegative summable eigenvalues `λ : ι → ℝ`,
continuous real eigenfunctions `e : ι → G → ℝ` forming an orthonormal Hilbert basis of
`Lp ℝ 2 μ` with uniform bound `|e i x| ≤ √2`, operator and pointwise eigenvalue equations,
trace `∑' i, λ i = k 0 0`, and Mercer expansion `k x y = ∑' i, λ i * e i x * e i y`. -/
theorem exists_realMercer_compactAbelian (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y) :
    ∃ (ι : Type u) (_ : Countable ι) (lam : ι → ℝ) (e : ι → C(G, ℝ))
      (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)),
      (∀ i, 0 ≤ lam i) ∧ Summable lam ∧ (∑' i, lam i = k 0 0) ∧
      (∀ i x, |e i x| ≤ Real.sqrt 2) ∧ (∀ i, (b i : G → ℝ) =ᵐ[μ] e i) ∧
      (∀ i, integralKernelCLM μ ⟨Function.uncurry k, hk_cont⟩ (b i) = lam i • b i) ∧
      (∀ i x, ∫ y : G, k x y * e i y ∂μ = lam i * e i x) ∧
      (∀ x y : G, HasSum (fun i ↦ lam i * e i x * e i y) (k x y)) :=
  ⟨RealCharIndex G, inferInstance, compactAbelianEigenvalue μ k, realCharFun,
    realCharHilbertBasis μ,
    compactAbelianEigenvalue_nonneg μ hk_cont hk_psd hk_trans,
    summable_compactAbelianEigenvalue μ hk_cont hk_psd hk_trans,
    tsum_compactAbelianEigenvalue_eq μ hk_cont hk_psd hk_trans,
    abs_realCharFun_le_sqrt_two,
    fun i ↦ by rw [coe_realCharHilbertBasis]; exact coeFn_realCharLp μ i,
    integralKernelCLM_realCharHilbertBasis μ hk_cont hk_psd hk_trans,
    integral_mul_realCharFun_eq μ hk_cont hk_psd hk_trans,
    hasSum_compactAbelian_mercer μ hk_cont hk_psd hk_trans⟩

end KernelSpectral

end CompactAbelianMercer

/-! ### 3. Concrete Witnesses on `AddCircle 1` -/

section AddCircleWitnesses

open AddCircle PontryaginDual

/-- The cosine translation-invariant kernel `k(x, y) = cos(2π (x - y))` on `AddCircle 1`. -/
@[expose] def addCircleCosKernel (x y : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.fourier (T := 1) 1 (x - y) : ℂ).re

/-- Explicit formula for `MeasureTheory.addCircleCosKernel` on real representatives. -/
theorem addCircleCosKernel_coe (x y : ℝ) :
    addCircleCosKernel (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) =
      Real.cos (2 * π * (x - y)) := by
  rw [addCircleCosKernel, ← QuotientAddGroup.mk_sub]
  change (AddCircle.fourier (T := 1) 1 ((x - y : ℝ) : AddCircle (1 : ℝ)) : ℂ).re = _
  rw [TauCeti.fourier_coe_apply_eq_cos_add_sin, Complex.add_re, Complex.mul_re]
  simp only [Int.cast_one, mul_one, div_one, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- `MeasureTheory.addCircleCosKernel` is jointly continuous on `AddCircle 1 × AddCircle 1`. -/
theorem continuous_addCircleCosKernel : Continuous (Function.uncurry addCircleCosKernel) :=
  Complex.continuous_re.comp
    ((AddCircle.fourier (T := 1) 1).continuous.comp (continuous_fst.sub continuous_snd))

/-- `MeasureTheory.addCircleCosKernel` is translation-invariant. -/
theorem addCircleCosKernel_trans (x y z : AddCircle (1 : ℝ)) :
    addCircleCosKernel (x + z) (y + z) = addCircleCosKernel x y := by simp [addCircleCosKernel]

/-- `MeasureTheory.addCircleCosKernel` is positive semidefinite on `AddCircle 1`. -/
theorem posSemidef_addCircleCosKernel : Matrix.PosSemidef addCircleCosKernel := by
  have hgram : addCircleCosKernel = fun x y : AddCircle (1 : ℝ) ↦
      (AddCircle.fourier (T := 1) 1 x : ℂ).re * (AddCircle.fourier (T := 1) 1 y : ℂ).re +
      (AddCircle.fourier (T := 1) 1 x : ℂ).im * (AddCircle.fourier (T := 1) 1 y : ℂ).im := by
    ext x y
    rw [addCircleCosKernel, AddCircle.fourier_apply, AddCircle.fourier_apply,
      AddCircle.fourier_apply, one_smul, one_smul, one_smul, sub_eq_add_neg, toCircle_add,
      toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hgram]
  exact
    (Matrix.posSemidef_vecMulVec_self
      fun x : AddCircle (1 : ℝ) ↦ (AddCircle.fourier (T := 1) 1 x : ℂ).re).add
    (Matrix.posSemidef_vecMulVec_self
      fun x : AddCircle (1 : ℝ) ↦ (AddCircle.fourier (T := 1) 1 x : ℂ).im)

/-- On `AddCircle 1`, `addCircleCosKernel` satisfies the full real Mercer diagonalization with
trace `1 = addCircleCosKernel 0 0`. -/
theorem addCircleCosKernel_mercer_witness :
    Summable (compactAbelianEigenvalue (AddCircle.haarAddCircle (T := 1)) addCircleCosKernel) ∧
      (∑' i : RealCharIndex (AddCircle (1 : ℝ)),
        compactAbelianEigenvalue (AddCircle.haarAddCircle (T := 1)) addCircleCosKernel i = 1) :=
  ⟨summable_compactAbelianEigenvalue AddCircle.haarAddCircle continuous_addCircleCosKernel
      posSemidef_addCircleCosKernel addCircleCosKernel_trans, by
    rw [tsum_compactAbelianEigenvalue_eq AddCircle.haarAddCircle continuous_addCircleCosKernel
      posSemidef_addCircleCosKernel addCircleCosKernel_trans]; simp [addCircleCosKernel]⟩

/-- Sharpness witness: `-addCircleCosKernel` is continuous and translation-invariant, yet fails
positive semidefiniteness (its diagonal value at `0` is `-1 < 0`). -/
theorem not_posSemidef_neg_addCircleCosKernel :
    ¬ Matrix.PosSemidef (fun x y : AddCircle (1 : ℝ) ↦ -addCircleCosKernel x y) := by
  intro hpsd; have h0 := hpsd.diag_nonneg (i := 0); simp [addCircleCosKernel] at h0; linarith

end AddCircleWitnesses

end MeasureTheory
