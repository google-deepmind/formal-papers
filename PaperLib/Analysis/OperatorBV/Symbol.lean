/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FirstOrderElliptic.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Complexified Symbols, $\mathbb{C}$-Ellipticity, and Cancellation

This module develops $\mathbb{C}$-elliptic and cancelling symbols for first-order homogeneous
constant-coefficient operators `A : E →L[ℝ] (V →L[ℝ] W)` between real normed spaces.
`complexSymbol A` extends `ξ ↦ A ξ` $\mathbb{C}$-linearly to `Complexification E`; `A` is
$\mathbb{C}$-elliptic (`IsCEllipticSymbol A`) when `complexSymbol A ξ` is injective for `ξ ≠ 0`,
and cancelling (`IsCancellingSymbol A`) when `⋂_{ξ ≠ 0} LinearMap.range (A ξ).toLinearMap = {0}`.

Every $\mathbb{C}$-elliptic symbol is elliptic, the two coincide in dimension `1`, and in
dimension `≥ 2` every $\mathbb{C}$-elliptic symbol between finite-dimensional spaces is cancelling
(via `ℂ[t]`, multivariate polynomial density away from `0`, Bezout's identity, adjugates, and top
coefficients). We verify $\mathbb{C}$-ellipticity for `fullGradSymbol`, `symmGradSymbol`, and
`traceFreeSymmGradSymbol` (`dim E ≥ 3`), with sharpness counterexamples in dimension `2` and via
`dbarSymbol`.

## Main declarations

* `OperatorBV.complexSymbol`, `OperatorBV.complexSymbol_def`, `OperatorBV.complexSymbol_ofReal`,
  `OperatorBV.complexSymbol_apply_re`, `OperatorBV.complexSymbol_apply_im`,
  `OperatorBV.complexSymbol_smul`, `OperatorBV.complexSymbol_add`,
  `OperatorBV.complexSymbol_sum_smul`, `OperatorBV.complexSymbol_sum_smul_ofReal`:
  complexified symbol and evaluation API.
* `OperatorBV.IsCEllipticSymbol`, `OperatorBV.isCEllipticSymbol_def`,
  `OperatorBV.isCEllipticSymbol_iff`, `OperatorBV.IsCEllipticSymbol.isEllipticSymbol`,
  `OperatorBV.IsEllipticSymbol.isCEllipticSymbol_of_finrank_eq_one`,
  `OperatorBV.complexSymbol_eq_sum_orthonormalBasis`,
  `OperatorBV.isCEllipticSymbol_iff_orthonormalBasis`,
  `OperatorBV.isCEllipticSymbol_iff_matrix_mulVec_injective`,
  `OperatorBV.isCEllipticSymbol_iff_exists_det_submatrix_ne_zero`:
  $\mathbb{C}$-ellipticity, real comparison, and orthonormal-basis characterizations.
* `OperatorBV.IsCancellingSymbol`, `OperatorBV.isCancellingSymbol_def`,
  `OperatorBV.isCancellingSymbol_iff`, `OperatorBV.IsCEllipticSymbol.isCancellingSymbol`:
  cancellation and Gmeineder--Raiţă cancellation for $\mathbb{C}$-elliptic symbols (`dim E ≥ 2`).
* `OperatorBV.isCEllipticSymbol_fullGradSymbol`, `OperatorBV.isCEllipticSymbol_symmGradSymbol`,
  `OperatorBV.isCEllipticSymbol_traceFreeSymmGradSymbol`,
  `OperatorBV.not_isCEllipticSymbol_traceFreeSymmGradSymbol_two`,
  `OperatorBV.isCancellingSymbol_fullGradSymbol`, `OperatorBV.isCancellingSymbol_symmGradSymbol`,
  `OperatorBV.isCancellingSymbol_traceFreeSymmGradSymbol`, `OperatorBV.dbarSymbol`,
  `OperatorBV.isEllipticSymbol_dbarSymbol`, `OperatorBV.not_isCEllipticSymbol_dbarSymbol`,
  `OperatorBV.not_isCancellingSymbol_dbarSymbol`, `OperatorBV.not_isCEllipticSymbol_zero`:
  canonical witnesses and sharpness counterexamples.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti
open scoped InnerProductSpace Matrix

namespace OperatorBV

/-! ### Section 1: Complexified Symbol -/

section ComplexSymbol

variable {E V W : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

private theorem complexification_sum_re {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum ({ toFun := Complexification.re, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Complexification M →+ M) f s

private theorem complexification_sum_im {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum ({ toFun := Complexification.im, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Complexification M →+ M) f s

private theorem complexify_add (S T : V →L[ℝ] W) :
    (S + T).complexify = S.complexify + T.complexify :=
  by simpa only [ContinuousLinearMap.complexifyₗᵢ_apply] using
    (ContinuousLinearMap.complexifyₗᵢ V W).map_add S T

private theorem complexify_sub (S T : V →L[ℝ] W) :
    (S - T).complexify = S.complexify - T.complexify :=
  by simpa only [ContinuousLinearMap.complexifyₗᵢ_apply] using
    (ContinuousLinearMap.complexifyₗᵢ V W).map_sub S T

private theorem complexify_smul (r : ℝ) (T : V →L[ℝ] W) :
    (r • T).complexify = r • T.complexify :=
  by simpa only [ContinuousLinearMap.complexifyₗᵢ_apply] using
    (ContinuousLinearMap.complexifyₗᵢ V W).map_smul r T

private theorem injective_complexify_of_injective {T : V →L[ℝ] W}
    (hT : Function.Injective T) : Function.Injective T.complexify := by
  refine (injective_iff_map_eq_zero T.complexify).2 fun v hv ↦ ?_; ext
  · exact (injective_iff_map_eq_zero T).1 hT v.re (by simpa using congrArg Complexification.re hv)
  · exact (injective_iff_map_eq_zero T).1 hT v.im (by simpa using congrArg Complexification.im hv)

/-- The complexified symbol of a first-order constant-coefficient symbol `A : E →L[ℝ] (V →L[ℝ] W)`,
sending `ξ : Complexification E` to `(A ξ.re).complexify + Complex.I • (A ξ.im).complexify`. -/
def complexSymbol (A : E →L[ℝ] (V →L[ℝ] W)) :
    Complexification E →L[ℂ] (Complexification V →L[ℂ] Complexification W) where
  toFun ξ := (A ξ.re).complexify + Complex.I • (A ξ.im).complexify
  map_add' ξ₁ ξ₂ := by
    simp only [Complexification.add_re, Complexification.add_im, map_add, complexify_add, smul_add]
    abel
  map_smul' c ξ := by
    ext v <;>
      simp only [add_apply, smul_apply, Complexification.smul_re, Complexification.smul_im,
        map_sub, map_add, map_smul, complexify_sub, complexify_add, complexify_smul,
        sub_apply, Complexification.add_re, Complexification.add_im, Complexification.sub_re,
        Complexification.sub_im, Complexification.real_smul_re, Complexification.real_smul_im,
        ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
        Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub, add_zero, RingHom.id_apply] <;>
      module
  cont := by
    let L := (ContinuousLinearMap.complexifyₗᵢ V W).toContinuousLinearMap.comp A
    exact ((L.continuous.comp (Complexification.reCLM E).continuous).add
      ((L.continuous.comp (Complexification.imCLM E).continuous).const_smul Complex.I)).congr
      fun ξ ↦ by simp [L]

/-- Definitional expansion of `complexSymbol`. -/
theorem complexSymbol_def (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : Complexification E) :
    complexSymbol A ξ = (A ξ.re).complexify + Complex.I • (A ξ.im).complexify := by rfl

/-- Evaluating `complexSymbol A` on a real frequency gives `(A ξ).complexify`. -/
@[simp, grind =]
theorem complexSymbol_ofReal (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) :
    complexSymbol A (Complexification.ofReal ξ) = (A ξ).complexify := by
  ext v <;> simp [complexSymbol_def]

/-- Real part of `complexSymbol A ξ v`. -/
@[simp, grind =]
theorem complexSymbol_apply_re (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : Complexification E)
    (v : Complexification V) : (complexSymbol A ξ v).re = A ξ.re v.re - A ξ.im v.im := by
  simp [complexSymbol_def, sub_eq_add_neg]

/-- Imaginary part of `complexSymbol A ξ v`. -/
@[simp, grind =]
theorem complexSymbol_apply_im (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : Complexification E)
    (v : Complexification V) : (complexSymbol A ξ v).im = A ξ.re v.im + A ξ.im v.re := by
  simp [complexSymbol_def]

/-- `complexSymbol A` respects complex scalar multiplication in the frequency argument. -/
theorem complexSymbol_smul (A : E →L[ℝ] (V →L[ℝ] W)) (c : ℂ) (ξ : Complexification E) :
    complexSymbol A (c • ξ) = c • complexSymbol A ξ := map_smul (complexSymbol A) c ξ

/-- `complexSymbol A` is additive in the frequency argument. -/
theorem complexSymbol_add (A : E →L[ℝ] (V →L[ℝ] W)) (ξ₁ ξ₂ : Complexification E) :
    complexSymbol A (ξ₁ + ξ₂) = complexSymbol A ξ₁ + complexSymbol A ξ₂ :=
  map_add (complexSymbol A) ξ₁ ξ₂

/-- `complexSymbol A` expands finite `ℂ`-linear combinations of frequencies. -/
theorem complexSymbol_sum_smul {ι : Type*} (s : Finset ι) (A : E →L[ℝ] (V →L[ℝ] W))
    (c : ι → ℂ) (ξ : ι → Complexification E) :
    complexSymbol A (∑ i ∈ s, c i • ξ i) = ∑ i ∈ s, c i • complexSymbol A (ξ i) := by
  simp only [map_sum, map_smul]

/-- `complexSymbol A` expands finite `ℂ`-linear combinations of real frequencies. -/
theorem complexSymbol_sum_smul_ofReal {ι : Type*} (s : Finset ι) (A : E →L[ℝ] (V →L[ℝ] W))
    (c : ι → ℂ) (x : ι → E) :
    complexSymbol A (∑ i ∈ s, c i • Complexification.ofReal (x i)) =
      ∑ i ∈ s, c i • (A (x i)).complexify := by
  simp only [map_sum, map_smul, complexSymbol_ofReal]

end ComplexSymbol

/-! ### Section 2: $\mathbb{C}$-Elliptic Symbols -/

section CElliptic

variable {E V W : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- A symbol `A : E →L[ℝ] (V →L[ℝ] W)` is $\mathbb{C}$-elliptic if `complexSymbol A ξ` is
injective for every nonzero complexified frequency `ξ ≠ 0`. -/
def IsCEllipticSymbol (A : E →L[ℝ] (V →L[ℝ] W)) : Prop :=
  ∀ ξ : Complexification E, ξ ≠ 0 → Function.Injective (complexSymbol A ξ)

/-- Definitional unfolding of `IsCEllipticSymbol`. -/
theorem isCEllipticSymbol_def (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsCEllipticSymbol A ↔
      ∀ ξ : Complexification E, ξ ≠ 0 → Function.Injective (complexSymbol A ξ) := Iff.rfl

/-- Characterization of `IsCEllipticSymbol` by injectivity of `complexSymbol A ξ` away from `0`. -/
@[simp, grind =]
theorem isCEllipticSymbol_iff (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsCEllipticSymbol A ↔
      ∀ ξ : Complexification E, ξ ≠ 0 → Function.Injective (complexSymbol A ξ) := Iff.rfl

/-- The zero symbol is not $\mathbb{C}$-elliptic when both `E` and `V` are nontrivial. -/
theorem not_isCEllipticSymbol_zero [Nontrivial E] [Nontrivial V] :
    ¬ IsCEllipticSymbol (0 : E →L[ℝ] (V →L[ℝ] W)) := by
  intro h; obtain ⟨ξ, hξ⟩ := exists_ne (0 : E); obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have heq : complexSymbol (0 : E →L[ℝ] (V →L[ℝ] W)) (Complexification.ofReal ξ)
      (Complexification.ofReal v) =
      complexSymbol (0 : E →L[ℝ] (V →L[ℝ] W)) (Complexification.ofReal ξ) 0 := by ext <;> simp
  have hv0 := h (Complexification.ofReal ξ)
    (fun h0 ↦ hξ (by simpa using congrArg Complexification.re h0)) heq
  exact hv (by simpa using congrArg Complexification.re hv0)

end CElliptic

section CEllipticNormed

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every $\mathbb{C}$-elliptic symbol is elliptic. -/
theorem IsCEllipticSymbol.isEllipticSymbol {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsCEllipticSymbol A) : IsEllipticSymbol A := by
  rw [isEllipticSymbol_iff]; intro ξ hξ v₁ v₂ hv
  have hinj := hA (Complexification.ofReal ξ)
    fun h0 ↦ hξ (by simpa using congrArg Complexification.re h0)
  simpa using congrArg Complexification.re <| hinj <| show
      complexSymbol A (Complexification.ofReal ξ) (Complexification.ofReal v₁) =
        complexSymbol A (Complexification.ofReal ξ) (Complexification.ofReal v₂) by
    simp only [complexSymbol_ofReal, ContinuousLinearMap.complexify_ofReal, hv]

/-- In dimension `1`, real ellipticity implies $\mathbb{C}$-ellipticity. -/
theorem IsEllipticSymbol.isCEllipticSymbol_of_finrank_eq_one {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) (hE : Module.finrank ℝ E = 1) : IsCEllipticSymbol A := by
  obtain ⟨e, he, hspan⟩ := finrank_eq_one_iff'.1 hE
  intro ξ hξ; obtain ⟨a, ha⟩ := hspan ξ.re; obtain ⟨b, hb⟩ := hspan ξ.im
  let c : ℂ := ⟨a, b⟩
  have hξ_eq : ξ = c • Complexification.ofReal e := by ext <;> simp [c, ha, hb]
  have hc : c ≠ 0 := fun hc0 ↦ hξ (by simp [hξ_eq, hc0])
  rw [hξ_eq, complexSymbol_smul, complexSymbol_ofReal]
  have hinj := injective_complexify_of_injective ((isEllipticSymbol_iff A).1 hA e he)
  exact fun v₁ v₂ hv ↦
    hinj (smul_right_injective (Complexification W) hc (by simpa only [smul_apply] using hv))

end CEllipticNormed

section BasisCoords

private theorem finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ι →₀ ℝ) (j : ι) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private def basisComplexEquiv {M ι : Type*} [AddCommGroup M] [Module ℝ M] [Fintype ι]
    (b : Module.Basis ι ℝ M) : Complexification M ≃ₗ[ℂ] (ι → ℂ) where
  toFun v i := ⟨b.repr v.re i, b.repr v.im i⟩
  invFun z := ∑ i : ι, z i • Complexification.ofReal (b i)
  map_add' u v := by ext i; apply Complex.ext <;> simp
  map_smul' c v := by
    ext i; apply Complex.ext <;> simp [Complexification.smul_re, Complexification.smul_im]; ring
  left_inv v := by ext <;> simp [complexification_sum_re, complexification_sum_im, b.sum_repr]
  right_inv z := by
    ext i; apply Complex.ext
    · simp only [complexification_sum_re, Complexification.smul_re, Complexification.ofReal_re,
        Complexification.ofReal_im, smul_zero, sub_zero, map_sum, map_smul, b.repr_self]
      rw [finsupp_sum_apply, Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (by simp)]; simp
    · simp only [complexification_sum_im, Complexification.smul_im, Complexification.ofReal_re,
        Complexification.ofReal_im, smul_zero, add_zero, map_sum, map_smul, b.repr_self]
      rw [finsupp_sum_apply, Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (by simp)]; simp

private theorem basisComplexEquiv_complexify {V W ιV ιW : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ιV] [Fintype ιW] [DecidableEq ιV]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W)
    (T : V →L[ℝ] W) (v : Complexification V) :
    basisComplexEquiv bW (T.complexify v) =
      ((LinearMap.toMatrix bV bW T.toLinearMap).map Complex.ofRealHom) *ᵥ
        basisComplexEquiv bV v := by
  ext j; apply Complex.ext
  · simp only [basisComplexEquiv, LinearEquiv.coe_mk, Matrix.mulVec, dotProduct, Complex.re_sum,
      Complex.mul_re]
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (LinearMap.toMatrix_mulVec_repr bV bW T.toLinearMap v.re).symm j
  · simp only [basisComplexEquiv, LinearEquiv.coe_mk, Matrix.mulVec, dotProduct, Complex.im_sum,
      Complex.mul_im]
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (LinearMap.toMatrix_mulVec_repr bV bW T.toLinearMap v.im).symm j

private theorem injective_mulVec_of_comm {V W ιV ιW : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ιV]
    (eV : Complexification V ≃ₗ[ℂ] (ιV → ℂ)) (eW : Complexification W ≃ₗ[ℂ] (ιW → ℂ))
    {T : Complexification V →L[ℂ] Complexification W} {M : Matrix ιW ιV ℂ}
    (hcomm : ∀ v, eW (T v) = M *ᵥ eV v) :
    Function.Injective T ↔ Function.Injective M.mulVec :=
  ⟨fun hT u₁ u₂ hu ↦ eV.symm.injective (hT (eW.injective (by simp [hcomm, hu]))),
    fun hM v₁ v₂ hv ↦ eV.injective (hM (by rw [← hcomm, ← hcomm, hv]))⟩

end BasisCoords

section OrthonormalCoords

variable {E V W ιE ιV ιW : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype ιE]

/-- Expansion of `complexSymbol A ξ` in an orthonormal basis of `E`. -/
theorem complexSymbol_eq_sum_orthonormalBasis (bE : OrthonormalBasis ιE ℝ E)
    (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : Complexification E) :
    complexSymbol A ξ =
      ∑ i : ιE, (⟨⟪bE i, ξ.re⟫_ℝ, ⟪bE i, ξ.im⟫_ℝ⟩ : ℂ) • (A (bE i)).complexify := by
  have hξ : ξ = ∑ i : ιE, (⟨⟪bE i, ξ.re⟫_ℝ, ⟪bE i, ξ.im⟫_ℝ⟩ : ℂ) •
      Complexification.ofReal (bE i) := by
    simpa [basisComplexEquiv, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis] using
      ((basisComplexEquiv bE.toBasis).left_inv ξ).symm
  conv_lhs => rw [hξ, complexSymbol_sum_smul_ofReal]

/-- Characterization of $\mathbb{C}$-ellipticity via complex linear combinations over an
orthonormal basis of `E`. -/
theorem isCEllipticSymbol_iff_orthonormalBasis (bE : OrthonormalBasis ιE ℝ E)
    (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsCEllipticSymbol A ↔
      ∀ z : ιE → ℂ, z ≠ 0 →
        Function.Injective ⇑(∑ i : ιE, z i • (A (bE i)).complexify) := by
  let eE := basisComplexEquiv bE.toBasis
  constructor
  · intro hA z hz
    have hsym : complexSymbol A (eE.symm z) = ∑ i : ιE, z i • (A (bE i)).complexify := by
      simp [eE, basisComplexEquiv, OrthonormalBasis.coe_toBasis]
    rw [← hsym]; exact hA (eE.symm z) (by simp [eE, hz])
  · intro h ξ hξ
    rw [complexSymbol_eq_sum_orthonormalBasis bE A ξ]
    refine h (fun i ↦ ⟨⟪bE i, ξ.re⟫_ℝ, ⟪bE i, ξ.im⟫_ℝ⟩) fun h0 ↦ hξ <| eE.injective <|
      funext fun i ↦ by
        simpa [eE, basisComplexEquiv, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply] using Complex.ext_iff.1 (congrFun h0 i)

variable [Fintype ιV] [Fintype ιW]

private theorem complexOrthonormal_complexSymbol (bE : OrthonormalBasis ιE ℝ E)
    (bV : OrthonormalBasis ιV ℝ V) (bW : OrthonormalBasis ιW ℝ W)
    (A : E →L[ℝ] (V →L[ℝ] W)) (z : ιE → ℂ) (v : Complexification V) :
    basisComplexEquiv bW.toBasis ((∑ i : ιE, z i • (A (bE i)).complexify) v) =
      (Matrix.of fun j k ↦ ∑ i : ιE, z i * (⟪bW j, A (bE i) (bV k)⟫_ℝ : ℂ)) *ᵥ
        basisComplexEquiv bV.toBasis v := by
  classical
  have hstep : basisComplexEquiv bW.toBasis ((∑ i : ιE, z i • (A (bE i)).complexify) v) =
      (∑ i : ιE, z i • ((LinearMap.toMatrix bV.toBasis bW.toBasis
        (A (bE i)).toLinearMap).map Complex.ofRealHom)) *ᵥ
        basisComplexEquiv bV.toBasis v := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_sum,
      map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (z i • ·) (basisComplexEquiv_complexify bV.toBasis bW.toBasis (A (bE i)) v)
  rw [hstep]; congr 1; ext j k
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

/-- Orthonormal-basis coordinate characterization of $\mathbb{C}$-ellipticity via matrix-vector
injectivity over `ℂ`. -/
theorem isCEllipticSymbol_iff_matrix_mulVec_injective
    (bE : OrthonormalBasis ιE ℝ E) (bV : OrthonormalBasis ιV ℝ V)
    (bW : OrthonormalBasis ιW ℝ W) (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsCEllipticSymbol A ↔
      ∀ z : ιE → ℂ, z ≠ 0 →
        Function.Injective
          (Matrix.of fun j k ↦ ∑ i : ιE, z i * (⟪bW j, A (bE i) (bV k)⟫_ℝ : ℂ)).mulVec := by
  rw [isCEllipticSymbol_iff_orthonormalBasis bE A]
  exact forall₂_congr fun z _ ↦
    injective_mulVec_of_comm (basisComplexEquiv bV.toBasis) (basisComplexEquiv bW.toBasis)
      (complexOrthonormal_complexSymbol bE bV bW A z)

/-- Orthonormal-basis coordinate characterization of $\mathbb{C}$-ellipticity via nonvanishing of
at least one maximal `|V| × |V|` minor at every nonzero complex frequency. -/
theorem isCEllipticSymbol_iff_exists_det_submatrix_ne_zero [DecidableEq ιV]
    (bE : OrthonormalBasis ιE ℝ E) (bV : OrthonormalBasis ιV ℝ V)
    (bW : OrthonormalBasis ιW ℝ W) (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsCEllipticSymbol A ↔
      ∀ z : ιE → ℂ, z ≠ 0 → ∃ σ : ιV ↪ ιW,
        ((Matrix.of fun j k ↦ ∑ i : ιE, z i * (⟪bW j, A (bE i) (bV k)⟫_ℝ : ℂ)).submatrix
          σ id).det ≠ 0 := by
  rw [isCEllipticSymbol_iff_matrix_mulVec_injective bE bV bW A]
  refine forall₂_congr fun z _ ↦ ?_; rw [Matrix.mulVec_injective_iff]
  change LinearIndependent ℂ
    ((Matrix.of fun j k ↦ ∑ i : ιE, z i * (⟪bW j, A (bE i) (bV k)⟫_ℝ : ℂ))ᵀ).row ↔ _
  rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  exact exists_congr fun σ ↦ by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]

end OrthonormalCoords

/-! ### Section 3: Cancelling Symbols and $\mathbb{C}$-Elliptic Cancellation -/

section CancellingDef

variable {E V W : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- A symbol `A : E →L[ℝ] (V →L[ℝ] W)` is cancelling if the intersection of the ranges
`LinearMap.range (A ξ).toLinearMap` over all nonzero frequencies `ξ ≠ 0` is trivial (`{0}`). -/
def IsCancellingSymbol (A : E →L[ℝ] (V →L[ℝ] W)) : Prop :=
  ∀ w : W, (∀ ξ : E, ξ ≠ 0 → w ∈ LinearMap.range (A ξ).toLinearMap) → w = 0

/-- Definitional unfolding of `IsCancellingSymbol`. -/
theorem isCancellingSymbol_def (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsCancellingSymbol A ↔
      ∀ w : W, (∀ ξ : E, ξ ≠ 0 → w ∈ LinearMap.range (A ξ).toLinearMap) → w = 0 := Iff.rfl

/-- Characterization of `IsCancellingSymbol` by triviality of the common range across nonzero
frequencies. -/
@[simp, grind =]
theorem isCancellingSymbol_iff (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsCancellingSymbol A ↔
      ∀ w : W, (∀ ξ : E, ξ ≠ 0 → w ∈ LinearMap.range (A ξ).toLinearMap) → w = 0 := Iff.rfl

end CancellingDef

section Cancellation

private def augMatrix {R : Type*} {k N : ℕ} (M : Matrix (Fin k) (Fin N) R) (w : Fin k → R) :
    Matrix (Fin k) (Fin N ⊕ Unit) R :=
  Matrix.of fun i ↦ Sum.elim (M i) (fun _ ↦ w i)

private theorem augMatrix_det_submatrix_eq_zero_of_mem_range {K : Type*} [Field K] {k N : ℕ}
    (M : Matrix (Fin k) (Fin N) K) (w : Fin k → K) (hw : w ∈ LinearMap.range M.mulVecLin)
    (r : Fin (N + 1) ↪ Fin k) (c : Fin (N + 1) ↪ Fin N ⊕ Unit) :
    ((augMatrix M w).submatrix r c).det = 0 := by
  obtain ⟨v, hv⟩ := hw
  have hle : LinearMap.range (augMatrix M w).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨z, rfl⟩; refine ⟨fun j ↦ z (Sum.inl j) + z (Sum.inr ()) * v j, ?_⟩; ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, augMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    have hwi : w i = ∑ j : Fin N, M i j * v j := (congrFun hv i).symm
    rw [hwi, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrank : (augMatrix M w).rank ≤ N := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono hle).trans
      (by rw [Matrix.finrank_range_mulVecLin]; simpa using M.rank_le_card_width)
  exact (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.1 hrank) r c

private theorem mem_range_of_mulVec_injective_of_augMatrix_det_eq_zero {K : Type*} [Field K]
    {k N : ℕ} (M : Matrix (Fin k) (Fin N) K) (w : Fin k → K)
    (hM : Function.Injective M.mulVec)
    (hdet : ∀ (r : Fin (N + 1) ↪ Fin k) (c : Fin (N + 1) ↪ Fin N ⊕ Unit),
      ((augMatrix M w).submatrix r c).det = 0) :
    w ∈ LinearMap.range M.mulVecLin := by
  have haug := Matrix.rank_le_iff_forall_det_submatrix_eq_zero.2 hdet
  have hM_rank : M.rank = N := by simpa using (Matrix.rank_eq_card_iff_mulVec_injective M).2 hM
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.range (augMatrix M w).mulVecLin := by
    rintro _ ⟨v, rfl⟩; refine ⟨Sum.elim v 0, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, augMatrix, Fintype.sum_sum_type]
  have hfin : Module.finrank K (LinearMap.range (augMatrix M w).mulVecLin) ≤
      Module.finrank K (LinearMap.range M.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    exact haug.trans hM_rank.ge
  rw [Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) hfin)]
  exact ⟨Sum.elim 0 (fun _ ↦ 1),
    by ext i; simp [Matrix.mulVec, dotProduct, augMatrix, Fintype.sum_sum_type]⟩

private theorem bezout_poly_left_inv {k N : ℕ}
    (M : Matrix (Fin k) (Fin N) (Polynomial ℂ))
    (hM : ∀ t : ℂ, Function.Injective (M.map (Polynomial.evalRingHom t)).mulVec) :
    ∃ Q : Matrix (Fin N) (Fin k) (Polynomial ℂ), Q * M = 1 := by
  let Δ : (Fin N ↪ Fin k) → Polynomial ℂ := fun σ ↦ (M.submatrix σ id).det
  have hnonzero : ∀ t : ℂ, ∃ σ : Fin N ↪ Fin k, Polynomial.eval t (Δ σ) ≠ 0 := fun t ↦ by
    obtain ⟨σ, hσ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.1
      (Matrix.mulVec_injective_iff.1 (hM t))
    refine ⟨σ, ?_⟩
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose] at hσ
    change Polynomial.evalRingHom t (Δ σ) ≠ 0
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
  let I : Ideal (Polynomial ℂ) := Ideal.span (Set.range Δ)
  have hI : I = ⊤ := by
    let d := Submodule.IsPrincipal.generator I
    have hd_span : I = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    rcases eq_or_ne d 0 with hd0 | hd0
    · obtain ⟨σ, hσ⟩ := hnonzero 0
      have hmem : Δ σ ∈ Ideal.span {(0 : Polynomial ℂ)} := by
        rw [← hd0, ← hd_span]; exact Ideal.subset_span (Set.mem_range_self σ)
      rw [Ideal.span_singleton_zero, Submodule.mem_bot] at hmem; exact absurd (by simp [hmem]) hσ
    · by_cases hdeg : d.degree = 0
      · have hc := Polynomial.eq_C_of_degree_eq_zero hdeg
        have hc0 : d.coeff 0 ≠ 0 := fun hc0 ↦ hd0 (by rw [hc, hc0, Polynomial.C_0])
        rw [hd_span, Ideal.span_singleton_eq_top.2 (hc ▸ Polynomial.isUnit_C.2 (Ne.isUnit hc0))]
      · obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root d hdeg; obtain ⟨σ, hσ⟩ := hnonzero t₀
        obtain ⟨q, hq⟩ := show d ∣ Δ σ by
          rw [← Ideal.mem_span_singleton, ← hd_span]; exact Ideal.subset_span (Set.mem_range_self σ)
        rw [Polynomial.IsRoot] at ht₀
        exact absurd (by rw [hq, Polynomial.eval_mul, ht₀, zero_mul]) hσ
  obtain ⟨b, hb⟩ :=
    (Ideal.mem_span_range_iff_exists_fun).1 (hI ▸ Submodule.mem_top : (1 : Polynomial ℂ) ∈ I)
  let E : (Fin N ↪ Fin k) → Matrix (Fin N) (Fin k) (Polynomial ℂ) :=
    fun σ ↦ (1 : Matrix (Fin k) (Fin k) (Polynomial ℂ)).submatrix σ id
  have hEM : ∀ σ : Fin N ↪ Fin k, E σ * M = M.submatrix σ id := fun σ ↦ by
    ext i j; simp [E, Matrix.mul_apply, Matrix.one_apply]
  refine ⟨∑ σ : Fin N ↪ Fin k, b σ • ((M.submatrix σ id).adjugate * E σ), ?_⟩
  rw [Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, Matrix.mul_assoc, hEM, Matrix.adjugate_mul, smul_smul]
  rw [← Finset.sum_smul, show ∑ σ, b σ * Δ σ = 1 by simpa [smul_eq_mul] using hb, one_smul]

private theorem poly_matrix_mulVec_eq_of_eval {k N : ℕ}
    (M : Matrix (Fin k) (Fin N) (Polynomial ℂ)) (w : Fin k → ℂ)
    (hM : ∀ t : ℂ, Function.Injective (M.map (Polynomial.evalRingHom t)).mulVec)
    (hminor : ∀ (r : Fin (N + 1) ↪ Fin k) (c : Fin (N + 1) ↪ Fin N ⊕ Unit),
      ((augMatrix M (fun j ↦ Polynomial.C (w j))).submatrix r c).det = 0) :
    ∃ v : Fin N → Polynomial ℂ, M *ᵥ v = fun j ↦ Polynomial.C (w j) := by
  obtain ⟨Q, hQM⟩ := bezout_poly_left_inv M hM
  let w_poly : Fin k → Polynomial ℂ := fun j ↦ Polynomial.C (w j)
  let v : Fin N → Polynomial ℂ := Q *ᵥ w_poly
  refine ⟨v, funext fun i ↦ Polynomial.funext fun t ↦ ?_⟩
  let φ := Polynomial.evalRingHom t
  obtain ⟨u, hu⟩ := mem_range_of_mulVec_injective_of_augMatrix_det_eq_zero (M.map φ) w (hM t)
    fun r c ↦ by
      have haug : (augMatrix M w_poly).map φ = augMatrix (M.map φ) w := by
        ext p q; cases q <;> simp [augMatrix, w_poly, φ]
      have h0 := congrArg φ (hminor r c)
      rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, haug, map_zero] at h0
  rw [Matrix.mulVecLin_apply] at hu
  have hQM_t : Q.map φ * M.map φ = 1 := by simpa [Matrix.map_mul] using congrArg (·.map φ) hQM
  have hv_t : φ ∘ v = u := by
    have hcomp : φ ∘ w_poly = w := funext fun j ↦ by simp [w_poly, φ]
    have hv_eval : φ ∘ v = (Q.map φ) *ᵥ w := by
      ext j; simpa only [Function.comp_apply, v, hcomp] using RingHom.map_mulVec φ Q w_poly j
    rw [hv_eval, ← hu, Matrix.mulVec_mulVec, hQM_t, Matrix.one_mulVec]
  change φ ((M *ᵥ v) i) = φ (w_poly i); rw [RingHom.map_mulVec, hv_t, hu]; simp [w_poly, φ]

private theorem poly_top_coeff_mulVec_eq_zero {k N : ℕ}
    (A₀ A₁ : Matrix (Fin k) (Fin N) ℂ) (w : Fin k → ℂ) (v : Fin N → Polynomial ℂ) (hv0 : v ≠ 0)
    (hv_eq : (A₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • A₁.map Polynomial.C) *ᵥ v =
      fun j ↦ Polynomial.C (w j)) :
    ∃ u : Fin N → ℂ, u ≠ 0 ∧ A₁ *ᵥ u = 0 := by
  let D : ℕ := Finset.univ.sup (fun j : Fin N ↦ (v j).natDegree)
  let u : Fin N → ℂ := fun j ↦ (v j).coeff D
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨j', hj'⟩ : ∃ j', v j' ≠ 0 := Function.ne_iff.1 hv0
    by_cases hD : D = 0
    · have hdeg0 : (v j').natDegree = 0 := Nat.eq_zero_of_le_zero
        (hD ▸ Finset.le_sup (f := fun j ↦ (v j).natDegree) (Finset.mem_univ j'))
      refine fun hu0 ↦ hj' (by
        have hc : (v j').coeff 0 = 0 := by simpa [u, hD] using congrFun hu0 j'
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, Polynomial.C_0])
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N))
        ⟨j', Finset.mem_univ j'⟩ (fun j ↦ (v j).natDegree)
      have hvj₀ : v j₀ ≠ 0 := fun h0 ↦ hD (by rw [h0, Polynomial.natDegree_zero] at hj₀; exact hj₀)
      exact fun hu0 ↦ Polynomial.leadingCoeff_ne_zero.2 hvj₀
        (show (v j₀).coeff (v j₀).natDegree = 0 by simpa [u, ← hj₀] using congrFun hu0 j₀)
  · ext i
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (D + 1)) (congrFun hv_eq i)
    have hL : (((A₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • A₁.map Polynomial.C) *ᵥ v)
        i).coeff (D + 1) = (A₁ *ᵥ u) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, add_mul, Finset.sum_add_distrib]
      rw [Polynomial.coeff_add, ← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply,
        map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      have hzero : ∑ j : Fin N, (Polynomial.C (A₀ i j) * v j).coeff (D + 1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hlt := Nat.lt_succ_of_le
            (Finset.le_sup (f := fun j ↦ (v j).natDegree) (Finset.mem_univ j))
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      have hX : ∑ j : Fin N, ((Polynomial.X : Polynomial ℂ) * Polynomial.C (A₁ i j) * v j).coeff
          (D + 1) = ∑ j : Fin N, A₁ i j * u j := Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hzero, zero_add, hX]
    simpa [hL] using hcoeff

private theorem aug_mv_minor_eq_zero {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hE : 1 ≤ Module.finrank ℝ E)
    {w : W} (hw : ∀ ξ : E, ξ ≠ 0 → w ∈ LinearMap.range (A ξ).toLinearMap) :
    let bE := Module.finBasis ℝ E; let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ W
    let M_mv : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ V))
        (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) :=
      ∑ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) •
        (LinearMap.toMatrix bV bW (A (bE i)).toLinearMap).map MvPolynomial.C
    ∀ (r : Fin (Module.finrank ℝ V + 1) ↪ Fin (Module.finrank ℝ W))
      (c : Fin (Module.finrank ℝ V + 1) ↪ Fin (Module.finrank ℝ V) ⊕ Unit),
      ((augMatrix M_mv (fun j ↦ MvPolynomial.C (bW.repr w j))).submatrix r c).det = 0 := by
  classical
  intro bE bV bW M_mv r c; by_contra hne
  have hne_set : ({x : Fin (Module.finrank ℝ E) → ℝ | x ≠ 0}).Nonempty :=
    ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hE⟩)⟩
  obtain ⟨x, hx0, hx_eval⟩ := (MvPolynomial.dense_setOf_eval_ne_zero _ hne).inter_open_nonempty
    _ isOpen_compl_singleton hne_set
  have hξ : ∑ i, x i • bE i ≠ 0 := fun h0 ↦ hx0 (funext fun i ↦ by
    have hr := congrArg (fun u ↦ bE.repr u i) h0
    simp only [map_sum, map_smul, bE.repr_self, map_zero, FunLike.coe_zero, Pi.zero_apply] at hr
    rw [finsupp_sum_apply, Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc]) (by simp)] at hr
    simpa using hr)
  obtain ⟨v, hv⟩ := hw (∑ i, x i • bE i) hξ
  have hM_eval : M_mv.map (MvPolynomial.eval x) =
      LinearMap.toMatrix bV bW (A (∑ i, x i • bE i)).toLinearMap := by
    rw [show (A (∑ i, x i • bE i)).toLinearMap = ∑ i, x i • (A (bE i)).toLinearMap from by
      ext u; simp [map_sum, map_smul], map_sum]
    simp_rw [map_smul]; refine Matrix.ext fun p q ↦ ?_
    simp only [M_mv, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hw_range : (fun j ↦ bW.repr w j) ∈
      LinearMap.range (M_mv.map (MvPolynomial.eval x)).mulVecLin :=
    ⟨fun j ↦ bV.repr v j, funext fun j ↦ by
      rw [Matrix.mulVecLin_apply, hM_eval]
      exact (congrFun (LinearMap.toMatrix_mulVec_repr bV bW
        (A (∑ i, x i • bE i)).toLinearMap v) j).trans (congrArg (fun u ↦ bW.repr u j) hv)⟩
  have hdet0 := augMatrix_det_submatrix_eq_zero_of_mem_range
    (M_mv.map (MvPolynomial.eval x)) (fun j ↦ bW.repr w j) hw_range r c
  have haug_eval : (augMatrix M_mv (fun j ↦ MvPolynomial.C (bW.repr w j))).map
      (MvPolynomial.eval x) = augMatrix (M_mv.map (MvPolynomial.eval x)) (fun j ↦ bW.repr w j) :=
    by ext p q; cases q <;> simp [augMatrix]
  exact hx_eval (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, haug_eval, hdet0])

/-- **Gmeineder--Raiţă cancellation for $\mathbb{C}$-elliptic symbols**: in ambient dimension
`≥ 2`, every $\mathbb{C}$-elliptic symbol between finite-dimensional real normed spaces is
cancelling. -/
theorem IsCEllipticSymbol.isCancellingSymbol
    {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) (hE : 2 ≤ Module.finrank ℝ E) :
    IsCancellingSymbol A := by
  classical
  let d := Module.finrank ℝ E; let N := Module.finrank ℝ V; let k := Module.finrank ℝ W
  let bE := Module.finBasis ℝ E; let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ W
  intro w hw
  by_cases hN : N = 0
  · have hV : Subsingleton V := Module.finrank_zero_iff.1 hN
    obtain ⟨v, hv⟩ := hw (bE ⟨0, by omega⟩) (bE.ne_zero ⟨0, by omega⟩)
    simpa [Subsingleton.elim v 0] using hv.symm
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let A_mat := fun i ↦ LinearMap.toMatrix bV bW (A (bE i)).toLinearMap
  let A₀ := (A_mat i₀).map Complex.ofRealHom; let A₁ := (A_mat i₁).map Complex.ofRealHom
  let w_vec : Fin k → ℝ := fun j ↦ bW.repr w j; let w_C : Fin k → ℂ := fun j ↦ (w_vec j : ℂ)
  let M_mv : Matrix (Fin k) (Fin N) (MvPolynomial (Fin d) ℝ) :=
    ∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) • (A_mat i).map MvPolynomial.C
  have hminor_mv := aug_mv_minor_eq_zero (A := A) (by omega) hw
  let ev : MvPolynomial (Fin d) ℝ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
      (fun i ↦ (if i = i₀ then 1 else 0) + (if i = i₁ then Polynomial.X else 0))
  let M_t := A₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • A₁.map Polynomial.C
  have hMt_eq : M_mv.map ev = M_t := by
    refine Matrix.ext fun p q ↦ ?_
    simp only [M_mv, M_t, A₀, A₁, ev, Matrix.map_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hminor_t : ∀ (r : Fin (N + 1) ↪ Fin k) (c : Fin (N + 1) ↪ Fin N ⊕ Unit),
      ((augMatrix M_t (fun j ↦ Polynomial.C (w_C j))).submatrix r c).det = 0 := fun r c ↦ by
    have h := congrArg ev (hminor_mv r c)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, map_zero] at h
    have haug : (augMatrix M_mv (fun j ↦ MvPolynomial.C (w_vec j))).map ev =
        augMatrix M_t (fun j ↦ Polynomial.C (w_C j)) := by
      rw [← hMt_eq]; ext p q; cases q <;> simp [augMatrix, w_C, w_vec, ev]
    rwa [haug] at h
  have hMt_inj : ∀ t : ℂ, Function.Injective (M_t.map (Polynomial.evalRingHom t)).mulVec :=
    fun t ↦ by
      let ξt := Complexification.ofReal (bE i₀) + t • Complexification.ofReal (bE i₁)
      have hξt : ξt ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun u ↦ bE.repr u i₀)
          (by simpa [ξt] using congrArg Complexification.re h0 : bE i₀ + t.re • bE i₁ = 0)
        simp [bE.repr_self, hi₀₁.symm] at hc
      refine (injective_mulVec_of_comm (basisComplexEquiv bV) (basisComplexEquiv bW) fun v ↦ ?_).1
        (hA ξt hξt)
      have hsym : complexSymbol A ξt v = (A (bE i₀)).complexify v + t • (A (bE i₁)).complexify v :=
        by dsimp only [ξt]; rw [complexSymbol_add, complexSymbol_smul, complexSymbol_ofReal,
          complexSymbol_ofReal, add_apply, smul_apply]
      have hmap : M_t.map (Polynomial.evalRingHom t) = A₀ + t • A₁ := Matrix.ext fun p q ↦ by
        simp only [M_t, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
      rw [hsym, map_add, map_smul, basisComplexEquiv_complexify bV bW (A (bE i₀)) v,
        basisComplexEquiv_complexify bV bW (A (bE i₁)) v, hmap, Matrix.add_mulVec,
        Matrix.smul_mulVec]
  obtain ⟨v, hv_eq⟩ := poly_matrix_mulVec_eq_of_eval M_t w_C hMt_inj hminor_t
  by_cases hv0 : v = 0
  · have hw0 : (fun j ↦ Polynomial.C (w_C j)) = 0 := by rw [← hv_eq, hv0, Matrix.mulVec_zero]
    have hw_vec0 : ∀ j, w_vec j = 0 := fun j ↦ by
      simpa [w_C, Complex.ofReal_eq_zero] using congrArg (fun p : Polynomial ℂ ↦ p.coeff 0)
        (congrFun hw0 j)
    have hsum : w = ∑ j : Fin k, w_vec j • bW j := (bW.sum_repr w).symm
    simp [hsum, hw_vec0]
  · obtain ⟨u, hu_ne, hMu⟩ := poly_top_coeff_mulVec_eq_zero A₀ A₁ w_C v hv0 hv_eq
    have hA1_inj : Function.Injective A₁.mulVec :=
      (injective_mulVec_of_comm (basisComplexEquiv bV) (basisComplexEquiv bW) fun v' ↦ by
        rw [complexSymbol_ofReal]; exact basisComplexEquiv_complexify bV bW (A (bE i₁)) v').1
        (hA (Complexification.ofReal (bE i₁))
          fun h0 ↦ bE.ne_zero i₁ (by simpa using congrArg Complexification.re h0))
    exact False.elim (hu_ne (hA1_inj (by simpa using hMu)))

end Cancellation

/-! ### Section 4: Canonical Symbol Witnesses and Sharpness Counterexamples -/

section CanonicalWitnesses

private def cPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Complexification E) (h : E) : ℂ := ⟨⟪x.re, h⟫_ℝ, ⟪x.im, h⟫_ℝ⟩

private theorem cPair_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℂ) (x : Complexification E) (h : E) : cPair (c • x) h = c * cPair x h := by
  apply Complex.ext <;> simp [cPair, Complexification.smul_re, Complexification.smul_im,
    inner_sub_left, inner_add_left, real_inner_smul_left]; ring

private theorem exists_cPair_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ξ : Complexification E} (hξ : ξ ≠ 0) : ∃ h : E, cPair ξ h ≠ 0 := by
  by_cases hre : ξ.re = 0
  · exact ⟨ξ.im, fun h0 ↦ hξ (Complexification.ext hre (by
      simpa [cPair, real_inner_self_eq_norm_sq] using congrArg Complex.im h0))⟩
  · exact ⟨ξ.re, fun h0 ↦ hre (by
      simpa [cPair, real_inner_self_eq_norm_sq] using congrArg Complex.re h0)⟩

private theorem cPair_symm_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ v : Complexification E) (h : E) :
    (cPair ξ h • v + cPair v h • ξ).re =
      (2 : ℝ) • ((1 / 2 : ℝ) • (⟪ξ.re, h⟫_ℝ • v.re + ⟪v.re, h⟫_ℝ • ξ.re) -
        (1 / 2 : ℝ) • (⟪ξ.im, h⟫_ℝ • v.im + ⟪v.im, h⟫_ℝ • ξ.im)) := by
  have h1 (a : ℝ) : 2 * (1 / 2 * a) = a := by linarith
  simp only [cPair, Complexification.add_re, Complexification.smul_re, smul_sub, smul_add,
    smul_smul, h1]; module

private theorem cPair_symm_im {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ v : Complexification E) (h : E) :
    (cPair ξ h • v + cPair v h • ξ).im =
      (2 : ℝ) • ((1 / 2 : ℝ) • (⟪ξ.re, h⟫_ℝ • v.im + ⟪v.im, h⟫_ℝ • ξ.re) +
        (1 / 2 : ℝ) • (⟪ξ.im, h⟫_ℝ • v.re + ⟪v.re, h⟫_ℝ • ξ.im)) := by
  have h1 (a : ℝ) : 2 * (1 / 2 * a) = a := by linarith
  simp only [cPair, Complexification.add_im, Complexification.smul_im, smul_add,
    smul_smul, h1]; module

private theorem eq_zero_of_cPair_smul_add_cPair_smul_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ξ v : Complexification E} (hξ : ξ ≠ 0)
    (heq : ∀ h : E, cPair ξ h • v + cPair v h • ξ = 0) : v = 0 := by
  let α := cPair ξ ξ.re - Complex.I * cPair ξ ξ.im
  let β := cPair v ξ.re - Complex.I * cPair v ξ.im
  have hcomb : α • v + β • ξ = 0 := by
    have hsub := congrArg₂ (· - ·) (heq ξ.re) (congrArg (Complex.I • ·) (heq ξ.im))
    simp only [smul_add, smul_smul, smul_zero, sub_zero] at hsub
    calc α • v + β • ξ = (cPair ξ ξ.re • v + cPair v ξ.re • ξ) -
          ((Complex.I * cPair ξ ξ.im) • v + (Complex.I * cPair v ξ.im) • ξ) := by
            simp only [α, β, sub_smul]; module
      _ = 0 := hsub
  have hα : α ≠ 0 := fun h0 ↦ by
    have hre : ‖ξ.re‖ ^ 2 + ‖ξ.im‖ ^ 2 = 0 := by
      simpa [α, cPair, real_inner_self_eq_norm_sq] using congrArg Complex.re h0
    exact hξ (Complexification.ext
      (norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖ξ.im‖])))
      (norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖ξ.re‖]))))
  let c : ℂ := -(β / α)
  have hv_eq : v = c • ξ := by
    have hαv : α • v = (-β) • ξ := by simpa [neg_smul] using eq_neg_of_add_eq_zero_left hcomb
    calc v = α⁻¹ • (α • v) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      _ = c • ξ := by rw [hαv]; simp [c, smul_smul]; ring_nf
  obtain ⟨h, hh⟩ := exists_cPair_ne_zero hξ
  have h0 := heq h; rw [hv_eq, cPair_smul_left, smul_smul, ← add_smul] at h0
  have hc0 : cPair ξ h * c + c * cPair ξ h = 0 := by
    by_contra hne
    exact hξ (by simpa [hne] using congrArg ((cPair ξ h * c + c * cPair ξ h)⁻¹ • ·) h0)
  have hc : c = 0 := (mul_eq_zero.1 (show (2 : ℂ) * cPair ξ h * c = 0 by
    linear_combination hc0)).resolve_left (mul_ne_zero two_ne_zero hh)
  simp [hv_eq, hc]

/-- The full gradient symbol is $\mathbb{C}$-elliptic in every dimension. -/
theorem isCEllipticSymbol_fullGradSymbol (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsCEllipticSymbol (fullGradSymbol E V) := by
  intro ξ hξ
  refine (injective_iff_map_eq_zero (complexSymbol (fullGradSymbol E V) ξ)).2 fun v hv ↦ ?_
  have hpair : ∀ h : E, cPair ξ h • v = 0 := fun h ↦ by
    have hre := congrArg (fun z : Complexification (E →L[ℝ] V) ↦ z.re h) hv
    have him := congrArg (fun z : Complexification (E →L[ℝ] V) ↦ z.im h) hv
    simp only [complexSymbol_apply_re, complexSymbol_apply_im, fullGradSymbol_apply_apply,
      Complexification.zero_re, Complexification.zero_im, sub_apply, add_apply, zero_apply]
      at hre him
    ext <;> [simpa [cPair] using hre; simpa [cPair, add_comm] using him]
  obtain ⟨h, hh⟩ := exists_cPair_ne_zero hξ
  simpa [hh] using congrArg ((cPair ξ h)⁻¹ • ·) (hpair h)

/-- The symmetric gradient symbol is $\mathbb{C}$-elliptic in every dimension. -/
theorem isCEllipticSymbol_symmGradSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsCEllipticSymbol (symmGradSymbol E) := by
  intro ξ hξ
  refine (injective_iff_map_eq_zero (complexSymbol (symmGradSymbol E) ξ)).2 fun v hv ↦ ?_
  refine eq_zero_of_cPair_smul_add_cPair_smul_eq_zero hξ fun h ↦ ?_
  have hre := congrArg (fun z : Complexification (E →L[ℝ] E) ↦ z.re h) hv
  have him := congrArg (fun z : Complexification (E →L[ℝ] E) ↦ z.im h) hv
  simp only [complexSymbol_apply_re, complexSymbol_apply_im, symmGradSymbol_apply_apply,
    Complexification.zero_re, Complexification.zero_im, sub_apply, add_apply, zero_apply]
    at hre him
  ext <;> [rw [cPair_symm_re, hre, smul_zero, Complexification.zero_re];
    rw [cPair_symm_im, him, smul_zero, Complexification.zero_im]]

/-- The trace-free symmetric gradient symbol is $\mathbb{C}$-elliptic when `dim E ≥ 3`. -/
theorem isCEllipticSymbol_traceFreeSymmGradSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 3 ≤ Module.finrank ℝ E) :
    IsCEllipticSymbol (traceFreeSymmGradSymbol E) := by
  classical
  intro ξ hξ
  refine (injective_iff_map_eq_zero (complexSymbol (traceFreeSymmGradSymbol E) ξ)).2 fun v hv ↦ ?_
  let d : ℝ := Module.finrank ℝ E
  let bilin : ℂ := ⟨⟪ξ.re, v.re⟫_ℝ - ⟪ξ.im, v.im⟫_ℝ, ⟪ξ.re, v.im⟫_ℝ + ⟪ξ.im, v.re⟫_ℝ⟩
  let lam : ℂ := ((2 / d : ℝ) : ℂ) * bilin
  have hpair : ∀ h : E, cPair ξ h • v + cPair v h • ξ = lam • Complexification.ofReal h :=
    fun h ↦ by
      have hre := congrArg (fun z : Complexification (E →L[ℝ] E) ↦ z.re h) hv
      have him := congrArg (fun z : Complexification (E →L[ℝ] E) ↦ z.im h) hv
      simp only [complexSymbol_apply_re, complexSymbol_apply_im, traceFreeSymmGradSymbol_apply,
        symmGradSymbol_apply_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        Complexification.zero_re, Complexification.zero_im, add_apply, zero_apply] at hre him
      ext
      · rw [← sub_eq_zero, cPair_symm_re]
        have hs : (lam • Complexification.ofReal h).re =
            (2 : ℝ) • ((⟪ξ.re, v.re⟫_ℝ / d - ⟪ξ.im, v.im⟫_ℝ / d) • h) := by
          simp only [lam, bilin, Complexification.smul_re, Complexification.ofReal_re,
            Complexification.ofReal_im, smul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im]; rw [← smul_eq_mul, smul_smul]; congr 1; ring
        rw [hs, ← smul_sub]; convert congrArg ((2 : ℝ) • ·) hre using 1 <;> [congr 1; simp]
        dsimp only [d]; module
      · rw [← sub_eq_zero, cPair_symm_im]
        have hs : (lam • Complexification.ofReal h).im =
            (2 : ℝ) • ((⟪ξ.re, v.im⟫_ℝ / d + ⟪ξ.im, v.re⟫_ℝ / d) • h) := by
          simp only [lam, bilin, Complexification.smul_im, Complexification.ofReal_re,
            Complexification.ofReal_im, smul_zero, add_zero, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul]; rw [← smul_eq_mul, smul_smul]; congr 1; ring
        rw [hs, ← smul_sub]; convert congrArg ((2 : ℝ) • ·) him using 1 <;> [congr 1; simp]
        dsimp only [d]; module
  have hlam : lam = 0 := by
    by_contra hlam0
    let bE := stdOrthonormalBasis ℝ E
    let S := Submodule.span ℂ ({ξ, v} : Set (Complexification E))
    have hmem : ∀ j : Fin 3, Complexification.ofReal (bE ⟨j.val, by omega⟩) ∈ S := fun j ↦ by
      have hj := congrArg (lam⁻¹ • ·) (hpair (bE ⟨j.val, by omega⟩))
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hlam0, one_smul] at hj
      rw [← hj]; exact Submodule.add_mem S
        (Submodule.smul_mem S _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem S _ (Submodule.subset_span (by simp)))
    let f : Fin 3 → S := fun j ↦ ⟨Complexification.ofReal (bE ⟨j.val, by omega⟩), hmem j⟩
    have hli : LinearIndependent ℂ f := Fintype.linearIndependent_iff.2 fun c hc j ↦ by
      have hc' : ∑ i : Fin 3, c i • Complexification.ofReal (bE ⟨i.val, by omega⟩) = 0 :=
        congrArg Subtype.val hc
      have hcoord := congrArg (fun z ↦ basisComplexEquiv bE.toBasis z ⟨j.val, by omega⟩) hc'
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        at hcoord
      have hbasis (i : Fin 3) : basisComplexEquiv bE.toBasis
          (Complexification.ofReal (bE ⟨i.val, by omega⟩)) ⟨j.val, by omega⟩ =
          if i = j then 1 else 0 := by
        simp only [basisComplexEquiv, LinearEquiv.coe_mk, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
        by_cases hij : i = j
        · subst hij; simp [Complex.ext_iff]
        · have hne : (⟨j.val, by omega⟩ : Fin (Module.finrank ℝ E)) ≠ ⟨i.val, by omega⟩ :=
            fun heq ↦ hij (Fin.ext (congrArg Fin.val heq).symm)
          simp [hij, bE.inner_eq_zero hne, Complex.ext_iff]
      simpa [hbasis] using hcoord
    have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (by simp)
    have hcard_le : 3 ≤ Module.finrank ℂ S := by simpa using hli.fintype_card_le_finrank
    have hspan_le : Module.finrank ℂ S ≤ 2 :=
      (finrank_span_le_card (R := ℂ) (M := Complexification E) {ξ, v}).trans (by
        simp only [Set.toFinset_insert, Set.toFinset_singleton]
        exact (Finset.card_insert_le ξ {v}).trans (by simp))
    omega
  exact eq_zero_of_cPair_smul_add_cPair_smul_eq_zero hξ fun h ↦ by simpa [hlam] using hpair h

/-- Sharpness counterexample: in dimension `2`, the trace-free symmetric gradient symbol is not
$\mathbb{C}$-elliptic. -/
theorem not_isCEllipticSymbol_traceFreeSymmGradSymbol_two (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) :
    ¬ IsCEllipticSymbol (traceFreeSymmGradSymbol E) := by
  intro hCE
  let b := stdOrthonormalBasis ℝ E; let e₀ := b ⟨0, by omega⟩; let e₁ := b ⟨1, by omega⟩
  let ξ : Complexification E := ⟨e₀, e₁⟩; let v : Complexification E := ⟨e₀, -e₁⟩
  have hne : ∀ y : Complexification E, y.re = e₀ → y ≠ 0 := fun y hy h0 ↦ by
    have hn : ‖e₀‖ = 1 := b.norm_eq_one ⟨0, by omega⟩
    rw [show e₀ = 0 from hy ▸ congrArg Complexification.re h0, norm_zero] at hn; norm_num at hn
  have hzero : complexSymbol (traceFreeSymmGradSymbol E) ξ v =
      complexSymbol (traceFreeSymmGradSymbol E) ξ 0 := by
    ext h
    · simp only [complexSymbol_apply_re, Complexification.zero_re, map_zero, zero_apply,
        sub_apply, ξ, v]; rw [map_neg, neg_apply, sub_neg_eq_add]
      simp only [traceFreeSymmGradSymbol_apply, symmGradSymbol_apply_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, hE, e₀, e₁, b.inner_eq_one]
      have hrepr : ⟪e₀, h⟫_ℝ • e₀ + ⟪e₁, h⟫_ℝ • e₁ = h := by
        have heq : (∑ i : Fin 2, ⟪b (finCongr hE.symm i), h⟫_ℝ • b (finCongr hE.symm i)) =
            ∑ i : Fin (Module.finrank ℝ E), ⟪b i, h⟫_ℝ • b i :=
          Fintype.sum_equiv (finCongr hE.symm) _ _ fun _ ↦ rfl
        conv_rhs => rw [← b.sum_repr' h, ← heq, Fin.sum_univ_two]
        rfl
      rw [show (1 / (2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]
      calc (1 / 2 : ℝ) • (⟪b ⟨0, by omega⟩, h⟫_ℝ • b ⟨0, by omega⟩ +
              ⟪b ⟨0, by omega⟩, h⟫_ℝ • b ⟨0, by omega⟩) - (1 / 2 : ℝ) • h +
            ((1 / 2 : ℝ) • (⟪b ⟨1, by omega⟩, h⟫_ℝ • b ⟨1, by omega⟩ +
              ⟪b ⟨1, by omega⟩, h⟫_ℝ • b ⟨1, by omega⟩) - (1 / 2 : ℝ) • h)
          = (⟪e₀, h⟫_ℝ • e₀ + ⟪e₁, h⟫_ℝ • e₁) - h := by module
        _ = 0 := by rw [hrepr, sub_self]
    · simp only [complexSymbol_apply_im, Complexification.zero_im, map_zero, add_apply,
        zero_apply, ξ, v]
      rw [map_neg, traceFreeSymmGradSymbol_comm E e₁ e₀, neg_apply, neg_add_cancel]
  exact hne v rfl ((hCE ξ (hne ξ rfl)) hzero)

/-- The full gradient symbol is cancelling when `dim E ≥ 2`. -/
theorem isCancellingSymbol_fullGradSymbol (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hE : 2 ≤ Module.finrank ℝ E) : IsCancellingSymbol (fullGradSymbol E V) :=
  (isCEllipticSymbol_fullGradSymbol E V).isCancellingSymbol hE

/-- The symmetric gradient symbol is cancelling when `dim E ≥ 2`. -/
theorem isCancellingSymbol_symmGradSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) : IsCancellingSymbol (symmGradSymbol E) :=
  (isCEllipticSymbol_symmGradSymbol E).isCancellingSymbol hE

/-- The trace-free symmetric gradient symbol is cancelling when `dim E ≥ 3`. -/
theorem isCancellingSymbol_traceFreeSymmGradSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 3 ≤ Module.finrank ℝ E) : IsCancellingSymbol (traceFreeSymmGradSymbol E) :=
  (isCEllipticSymbol_traceFreeSymmGradSymbol E hE).isCancellingSymbol (by omega)

/-- The 2D Cauchy--Riemann-type symbol
`dbarSymbol (ξ₀, ξ₁) (u₀, u₁) = (ξ₀ u₀ - ξ₁ u₁, ξ₀ u₁ + ξ₁ u₀)`. -/
def dbarSymbol :
    EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  let inner (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _ :=
    { toFun := fun u ↦ !₂[ξ 0 * u 0 - ξ 1 * u 1, ξ 0 * u 1 + ξ 1 * u 0]
      map_add' := fun u₁ u₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring }
  let outer : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun ξ ↦ ⟨inner ξ, (inner ξ).continuous_of_finiteDimensional⟩
      map_add' := fun ξ₁ ξ₂ ↦ by ext u i; fin_cases i <;> simp [inner] <;> ring
      map_smul' := fun r ξ ↦ by ext u i; fin_cases i <;> simp [inner] <;> ring }
  ⟨outer, outer.continuous_of_finiteDimensional⟩

/-- Definitional expansion of `dbarSymbol`. -/
theorem dbarSymbol_def (ξ u : EuclideanSpace ℝ (Fin 2)) :
    dbarSymbol ξ u = !₂[ξ 0 * u 0 - ξ 1 * u 1, ξ 0 * u 1 + ξ 1 * u 0] := by rfl

/-- Evaluation of `dbarSymbol` on vectors in `ℝ²`. -/
@[simp, grind =]
theorem dbarSymbol_apply (ξ u : EuclideanSpace ℝ (Fin 2)) :
    dbarSymbol ξ u = !₂[ξ 0 * u 0 - ξ 1 * u 1, ξ 0 * u 1 + ξ 1 * u 0] := by rfl

/-- The Cauchy--Riemann symbol `dbarSymbol` is real-elliptic. -/
theorem isEllipticSymbol_dbarSymbol : IsEllipticSymbol dbarSymbol := by
  rw [isEllipticSymbol_iff]; intro ξ hξ
  refine (injective_iff_map_eq_zero (dbarSymbol ξ)).2 fun u hu ↦ ?_
  have hnorm : ‖dbarSymbol ξ u‖ ^ 2 = ‖ξ‖ ^ 2 * ‖u‖ ^ 2 := by
    simp only [dbarSymbol_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h0 : ‖ξ‖ ^ 2 * ‖u‖ ^ 2 = 0 := by rw [← hnorm, hu, norm_zero, sq, mul_zero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1
    ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))))

/-- The Cauchy--Riemann symbol `dbarSymbol` is not $\mathbb{C}$-elliptic. -/
theorem not_isCEllipticSymbol_dbarSymbol : ¬ IsCEllipticSymbol dbarSymbol := by
  intro hCE
  let ξ : Complexification (EuclideanSpace ℝ (Fin 2)) := ⟨!₂[1, 0], !₂[0, 1]⟩
  let u : Complexification (EuclideanSpace ℝ (Fin 2)) := ⟨!₂[1, 0], !₂[0, -1]⟩
  have hne : ∀ y : Complexification (EuclideanSpace ℝ (Fin 2)), y.re = !₂[1, 0] → y ≠ 0 :=
    fun y hy h0 ↦ by
      simpa [hy] using congrArg (fun z : Complexification (EuclideanSpace ℝ (Fin 2)) ↦ z.re 0) h0
  exact hne u rfl <| (hCE ξ (hne ξ rfl)) (by ext i <;> fin_cases i <;> simp [ξ, u])

/-- The Cauchy--Riemann symbol `dbarSymbol` is not cancelling. -/
theorem not_isCancellingSymbol_dbarSymbol : ¬ IsCancellingSymbol dbarSymbol := by
  intro hC; let w : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hw_mem : ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
      w ∈ LinearMap.range (dbarSymbol ξ).toLinearMap := fun ξ hξ ↦ by
    have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    have hn_eq : ξ 0 * ξ 0 + ξ 1 * ξ 1 = ‖ξ‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
    refine ⟨(‖ξ‖ ^ 2)⁻¹ • !₂[ξ 0, -ξ 1], ?_⟩
    change dbarSymbol ξ ((‖ξ‖ ^ 2)⁻¹ • !₂[ξ 0, -ξ 1]) = w
    ext i; fin_cases i <;> simp only [dbarSymbol_apply, PiLp.smul_apply, smul_eq_mul, w,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · calc ξ 0 * ((‖ξ‖ ^ 2)⁻¹ * ξ 0) - ξ 1 * ((‖ξ‖ ^ 2)⁻¹ * -ξ 1)
          = (‖ξ‖ ^ 2)⁻¹ * (ξ 0 * ξ 0 + ξ 1 * ξ 1) := by ring
        _ = 1 := by rw [hn_eq, inv_mul_cancel₀ hn]
    · simp; ring
  simpa [w] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (hC w hw_mem)

end CanonicalWitnesses

end OperatorBV
