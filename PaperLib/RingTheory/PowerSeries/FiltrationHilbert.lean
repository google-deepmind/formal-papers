/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Basic
public import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.RingTheory.PowerSeries.InvOneSubPow

/-!
# Hilbert Series of Filtered Tensor Products with Polynomial Algebras

This module develops formal Hilbert series `Submodule.filtrationHilbertSeries` of
$\mathbb{N}$-indexed submodule families and establishes the monomial-slice decomposition, the
one-variable evaluation-at-zero exact sequence step, exact finite-rank convolution formulas, and
formal power series identities for
`TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K)` under standard Lean
axioms.

## Main definitions

* `Submodule.filtrationHilbertSeries`: formal Hilbert series
  $\sum_{d \ge 0} (\dim_K F_d) X^d \in R\llbracket X \rrbracket$ of an $\mathbb{N}$-indexed
  submodule family.
* `Submodule.tensorMvPolynomialRepr`: monomial coordinate isomorphism
  $M \otimes_K K[X_\sigma] \simeq_K ((\sigma \to_0 \mathbb{N}) \to_0 M)$.
* `Submodule.tensorFiltrationRestrictTotalDegreeEquiv`: canonical linear isomorphism
  from `(TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d)` to
  $\prod_{|\alpha| \le d} F_{d - |\alpha|}$.
* `Submodule.tensorFiltrationEvalZeroLM`,
  `Submodule.tensorFiltrationEvalZeroEquivZero`,
  `Submodule.tensorFiltrationEvalZeroKerEquiv`: one-variable evaluation-at-zero linear
  map, degree-zero isomorphism, and shifted kernel isomorphism.

## Main results

* `PowerSeries.constantCoeff_one_sub_X_pow`,
  `PowerSeries.constantCoeff_one_sub_X_pow_ne_zero`,
  `PowerSeries.coeff_invOneSubPow_eq_multichoose`,
  `PowerSeries.coe_invOneSubPow_eq_inv_one_sub_X_pow`: constant-coefficient and
  multichoose expansion lemmas for $(1 - X)^{-n}$ in `PowerSeries R`.
* `Submodule.filtrationHilbertSeries_congr`,
  `Submodule.map_filtrationHilbertSeries`: invariance of `filtrationHilbertSeries`
  under degreewise linear equivalence and pushforward along semiring homomorphisms.
* `Submodule.mem_tensorFiltration_restrictTotalDegree_iff`: monomial-slice membership
  characterization of `TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree σ K) d`.
* `Submodule.tensorFiltrationEvalZeroLM_surjective`,
  `Submodule.finrank_tensorFiltration_fin_one_succ`: surjectivity of evaluation at zero
  and the one-variable dimension recurrence.
* `Submodule.moduleFinite_tensorFiltration_restrictTotalDegree`,
  `Submodule.finrank_tensorFiltration_restrictTotalDegree`,
  `Submodule.finrank_tensorFiltration_restrictTotalDegree_choose`,
  `Submodule.filtrationHilbertSeries_tensorFiltration_eq_invOneSubPow_mul`,
  `Submodule.one_sub_X_pow_mul_filtrationHilbertSeries_tensorFiltration`,
  `Submodule.filtrationHilbertSeries_tensorFiltration`: finite-rank convolution formulas
  and denominator-cleared and inverted formal Hilbert series identities.
* `Submodule.finrank_tensorFiltration_const_top`,
  `Submodule.filtrationHilbertSeries_const_top`,
  `Submodule.filtrationHilbertSeries_tensorFiltration_const_top`,
  `Submodule.filtrationHilbertSeries_tensorFiltration_const_top_rat`: constant-filtration
  benchmark recovering $\binom{d + n}{n}$ and $((1 - X)^{n + 1})^{-1}$.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley,
  Reading, MA, 1969, ISBN 978-0-201-00361-1.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics, vol. 150, Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-5350-1,
  ISBN 978-0-387-94268-1.
* R. Fröberg, *An inequality for Hilbert series of graded algebras*, Mathematica Scandinavica 56
  (1985), 117–144, doi:10.7146/math.scand.a-12092.
* Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, Beihui Yuan, *Multivariate polynomial
  splines on generalized oranges*, arXiv:2307.09627 (2023) (source licensed under CC BY 4.0).

## Tags

formal power series, Hilbert series, filtration, tensor product, polynomial algebra
-/

public section

open scoped TensorProduct

/-! ### 1. Unit Invertibility and Multichoose Coefficients of $(1 - X)^{-n}$ -/

namespace PowerSeries

/-- The constant coefficient of $(1 - X)^n \in R\llbracket X \rrbracket$ equals $1$. -/
theorem constantCoeff_one_sub_X_pow (R : Type*) [Ring R] (n : ℕ) :
    constantCoeff ((1 - X : PowerSeries R) ^ n) = 1 := by simp

/-- Over a nontrivial ring $R$, $(1 - X)^n \in R\llbracket X \rrbracket$ has nonzero constant
coefficient. -/
theorem constantCoeff_one_sub_X_pow_ne_zero (R : Type*) [Ring R] [Nontrivial R] (n : ℕ) :
    constantCoeff ((1 - X : PowerSeries R) ^ n) ≠ 0 := by simp

/-- The degree-$d$ coefficient of $(1 - X)^{-n} \in R\llbracket X \rrbracket$ is the multichoose
number $\bigl(\!\binom{n}{d}\!\bigr)$. -/
theorem coeff_invOneSubPow_eq_multichoose (R : Type*) [CommRing R] (n d : ℕ) :
    coeff d (invOneSubPow R n : PowerSeries R) = (n.multichoose d : R) := by
  rw [← mk_multichoose_eq_invOneSubPow, coeff_mk]

/-- Over a field $R$, the unit $(1 - X)^{-n}$ coincides with the formal power series inverse
$((1 - X)^n)^{-1}$. -/
theorem coe_invOneSubPow_eq_inv_one_sub_X_pow (R : Type*) [Field R] (n : ℕ) :
    (invOneSubPow R n : PowerSeries R) = ((1 - X : PowerSeries R) ^ n)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one (constantCoeff_one_sub_X_pow_ne_zero R n),
    ← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow R n).val_inv

end PowerSeries

/-! ### 2. Formal Hilbert Series of Submodule Families -/

namespace Submodule

section HilbertDefs

variable {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]

/-- The formal Hilbert series $\sum_{d \ge 0} (\dim_K F_d) X^d \in R\llbracket X \rrbracket$ of an
$\mathbb{N}$-indexed family of $K$-submodules $F : \mathbb{N} \to \mathrm{Submodule}_K(M)$ with
coefficients in a semiring $R$. -/
noncomputable def filtrationHilbertSeries (R : Type*) [Semiring R]
    (F : ℕ → Submodule K M) : PowerSeries R :=
  PowerSeries.mk fun d ↦ (Module.finrank K (F d) : R)

/-- Unfolding formula for `filtrationHilbertSeries`. -/
theorem filtrationHilbertSeries_def (R : Type*) [Semiring R] (F : ℕ → Submodule K M) :
    filtrationHilbertSeries R F =
      PowerSeries.mk fun d ↦ (Module.finrank K (F d) : R) := by rfl

/-- The degree-$d$ coefficient of `filtrationHilbertSeries R F` is `(Module.finrank K (F d) : R)`.
-/
@[simp, grind =]
theorem coeff_filtrationHilbertSeries (R : Type*) [Semiring R]
    (F : ℕ → Submodule K M) (d : ℕ) :
    PowerSeries.coeff d (filtrationHilbertSeries R F) =
      (Module.finrank K (F d) : R) := by
  simp [filtrationHilbertSeries]

/-- The constant coefficient of `filtrationHilbertSeries R F` is
`(Module.finrank K (F 0) : R)`. -/
@[simp, grind =]
theorem constantCoeff_filtrationHilbertSeries (R : Type*) [Semiring R]
    (F : ℕ → Submodule K M) :
    PowerSeries.constantCoeff (filtrationHilbertSeries R F) =
      (Module.finrank K (F 0) : R) := by
  simp [filtrationHilbertSeries]

/-- Degreewise $K$-linear equivalences preserve `filtrationHilbertSeries`. -/
theorem filtrationHilbertSeries_congr (R : Type*) [Semiring R] {N : Type*}
    [AddCommMonoid N] [Module K N]
    {F : ℕ → Submodule K M} {G : ℕ → Submodule K N}
    (e : ∀ d, F d ≃ₗ[K] G d) :
    filtrationHilbertSeries R F = filtrationHilbertSeries R G := by
  ext d; simp [(e d).finrank_eq]

/-- Pushforward along a semiring homomorphism $\varphi : R \to S$ commutes with
`filtrationHilbertSeries`. -/
theorem map_filtrationHilbertSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (F : ℕ → Submodule K M) :
    PowerSeries.map φ (filtrationHilbertSeries R F) = filtrationHilbertSeries S F := by
  ext d; simp

end HilbertDefs

/-! ### 3. Monomial-Slice Coordinate Representation and Isomorphism -/

section MonomialSlice

/-- Monomial coordinate isomorphism $M \otimes_K K[X_\sigma] \simeq_K ((\sigma \to_0 \mathbb{N})
\to_0 M)$ induced by the monomial basis `MvPolynomial.basisMonomials σ K`. -/
noncomputable def tensorMvPolynomialRepr (σ K M : Type*) [CommSemiring K] [AddCommMonoid M]
    [Module K M] : M ⊗[K] MvPolynomial σ K ≃ₗ[K] ((σ →₀ ℕ) →₀ M) :=
  let _ := Classical.typeDecidableEq (σ →₀ ℕ)
  ((LinearEquiv.lTensor M (MvPolynomial.basisMonomials σ K).repr).trans
    (TensorProduct.finsuppRight K K M K (σ →₀ ℕ))).trans
    (Finsupp.mapRange.linearEquiv (TensorProduct.rid K M))

/-- Unfolding formula for `tensorMvPolynomialRepr`. -/
theorem tensorMvPolynomialRepr_def (σ K M : Type*) [CommSemiring K] [AddCommMonoid M]
    [Module K M] :
    tensorMvPolynomialRepr σ K M =
      let _ := Classical.typeDecidableEq (σ →₀ ℕ)
      ((LinearEquiv.lTensor M (MvPolynomial.basisMonomials σ K).repr).trans
        (TensorProduct.finsuppRight K K M K (σ →₀ ℕ))).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.rid K M)) := by rfl

variable {σ K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]

/-- Coordinate evaluation of `tensorMvPolynomialRepr` on a pure tensor $m \otimes p$. -/
@[simp, grind =]
theorem tensorMvPolynomialRepr_tmul_apply (m : M) (p : MvPolynomial σ K) (α : σ →₀ ℕ) :
    tensorMvPolynomialRepr σ K M (m ⊗ₜ[K] p) α = p.coeff α • m := by
  classical
  simp [tensorMvPolynomialRepr, TensorProduct.finsuppRight_apply_tmul_apply,
    MvPolynomial.basisMonomials]

/-- Inverse of `tensorMvPolynomialRepr` on a single monomial coordinate. -/
@[simp, grind =]
theorem tensorMvPolynomialRepr_symm_single (α : σ →₀ ℕ) (m : M) :
    (tensorMvPolynomialRepr σ K M).symm (Finsupp.single α m) =
      m ⊗ₜ[K] MvPolynomial.monomial α 1 := by
  classical
  apply (tensorMvPolynomialRepr σ K M).injective
  ext β
  by_cases h : α = β
  · subst h; simp [MvPolynomial.coeff_monomial]
  · simp [Ne.symm h]

private def monomialSliceSubmodule (F : ℕ → Submodule K M) (d : ℕ) :
    Submodule K (M ⊗[K] MvPolynomial σ K) where
  carrier := {z |
    (∀ α : σ →₀ ℕ, d < α.sum (fun _ k ↦ k) → tensorMvPolynomialRepr σ K M z α = 0) ∧
    ∀ α : σ →₀ ℕ, α.sum (fun _ k ↦ k) ≤ d →
      tensorMvPolynomialRepr σ K M z α ∈ F (d - α.sum (fun _ k ↦ k))}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {z₁ z₂} hz₁ hz₂ :=
    ⟨fun α hα ↦ by simp [hz₁.1 α hα, hz₂.1 α hα],
      fun α hα ↦ by simpa using add_mem (hz₁.2 α hα) (hz₂.2 α hα)⟩
  smul_mem' c {z} hz :=
    ⟨fun α hα ↦ by simp [hz.1 α hα],
      fun α hα ↦ by simpa using (F _).smul_mem c (hz.2 α hα)⟩

/-- **Monomial-Slice Characterization**: for an ascending filtration $F$ on $M$, a tensor
$z \in M \otimes_K K[X_\sigma]$ lies in
`TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree σ K) d` if and only if every nonzero
monomial coordinate $\alpha$ of $z$ has total degree $|\alpha| \le d$ and lies in
$F_{d - |\alpha|}$. -/
theorem mem_tensorFiltration_restrictTotalDegree_iff {F : ℕ → Submodule K M}
    (hF : Monotone F) {d : ℕ} {z : M ⊗[K] MvPolynomial σ K} :
    z ∈ TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree σ K) d ↔
      ∀ α ∈ (tensorMvPolynomialRepr σ K M z).support,
        α.sum (fun _ k ↦ k) ≤ d ∧
          tensorMvPolynomialRepr σ K M z α ∈ F (d - α.sum (fun _ k ↦ k)) := by
  -- Step 1: Show the filtered tensor step lies in `monomialSliceSubmodule F d`.
  have hle : TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree σ K) d ≤
      monomialSliceSubmodule F d := by
    rw [TauCeti.tensorFiltration_le_iff]
    intro i j hij x hx p hp
    refine ⟨fun α hα ↦ ?_, fun α _ ↦ ?_⟩
    · have hja : j < α.degree := by
        rw [Finsupp.degree_apply]
        rw [Finsupp.sum] at hα
        exact lt_of_le_of_lt (Nat.le_of_add_left_le hij) hα
      simp [MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hp hja]
    · by_cases hja : α.degree ≤ j
      · have hid : i ≤ d - α.sum (fun _ k ↦ k) := by
          rw [Finsupp.degree_apply] at hja
          rw [Finsupp.sum]; omega
        simpa using (F _).smul_mem (p.coeff α) (hF hid hx)
      · simp [MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hp (not_le.mp hja)]
  -- Step 2: Deduce necessity from `hle` and sufficiency from the monomial-basis expansion.
  refine ⟨fun hz α hα ↦ ?_, fun h ↦ ?_⟩
  · have hmem := hle hz
    have hle_d : α.sum (fun _ k ↦ k) ≤ d := by
      by_contra hgt
      exact (Finsupp.mem_support_iff.mp hα) (hmem.1 α (not_le.mp hgt))
    exact ⟨hle_d, hmem.2 α hle_d⟩
  · have hdecomp : z = (tensorMvPolynomialRepr σ K M z).sum
        (fun α m ↦ m ⊗ₜ[K] MvPolynomial.monomial α 1) := by
      conv_lhs => rw [← (tensorMvPolynomialRepr σ K M).symm_apply_apply z]
      rw [← Finsupp.sum_single (tensorMvPolynomialRepr σ K M z), map_finsuppSum]
      simp
    rw [hdecomp, Finsupp.sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    obtain ⟨hαd, hαF⟩ := h α hα
    have hmon : MvPolynomial.monomial α (1 : K) ∈
        MvPolynomial.restrictTotalDegree σ K (α.sum (fun _ k ↦ k)) :=
      MvPolynomial.monomial_mem_restrictTotalDegree
        (by rw [Finsupp.degree_apply, Finsupp.sum]) 1
    exact TauCeti.tmul_mem_tensorFiltration (by omega) hαF hmon

private lemma mem_tensorFiltration_restrictTotalDegree_iff_forall
    {F : ℕ → Submodule K M} (hF : Monotone F) {d : ℕ} {z : M ⊗[K] MvPolynomial σ K} :
    z ∈ TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree σ K) d ↔
      (∀ α : σ →₀ ℕ, d < α.sum (fun _ k ↦ k) → tensorMvPolynomialRepr σ K M z α = 0) ∧
      ∀ α : σ →₀ ℕ, α.sum (fun _ k ↦ k) ≤ d →
        tensorMvPolynomialRepr σ K M z α ∈ F (d - α.sum (fun _ k ↦ k)) := by
  rw [mem_tensorFiltration_restrictTotalDegree_iff hF]
  refine ⟨fun h ↦ ⟨fun α hgt ↦ ?_, fun α _ ↦ ?_⟩, fun ⟨hzero, hmem⟩ α hα ↦ ?_⟩
  · by_contra hne
    exact not_le_of_gt hgt (h α (Finsupp.mem_support_iff.mpr hne)).1
  · by_cases hne : tensorMvPolynomialRepr σ K M z α = 0
    · simp [hne]
    · exact (h α (Finsupp.mem_support_iff.mpr hne)).2
  · have hle : α.sum (fun _ k ↦ k) ≤ d := by
      by_contra hgt
      exact (Finsupp.mem_support_iff.mp hα) (hzero α (not_le.mp hgt))
    exact ⟨hle, hmem α hle⟩

private def boundedExpFinset (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·)

private lemma mem_boundedExpFinset_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ boundedExpFinset n d ↔ α.sum (fun _ k ↦ k) ≤ d := by
  simp only [boundedExpFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, Nat.lt_succ_iff]
  refine ⟨fun ⟨m, hm, hsum⟩ ↦ ?_, fun h ↦ ⟨α.sum (fun _ k ↦ k), h, ?_⟩⟩
  · rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), hsum]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

private noncomputable def packBoundedMonomialSlices {F : ℕ → Submodule K M} (n d : ℕ)
    (g : ∀ α : {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d}, F (d - α.val.sum (fun _ k ↦ k))) :
    (Fin n →₀ ℕ) →₀ M :=
  Finsupp.onFinset (boundedExpFinset n d)
    (fun α ↦ if hα : α.sum (fun _ k ↦ k) ≤ d then (g ⟨α, hα⟩).val else 0)
    fun α hne ↦ mem_boundedExpFinset_iff.mpr <| by
      by_contra hgt
      simp [hgt] at hne

/-- **Monomial-Slice Linear Equivalence**: for an ascending filtration $F$ on $M$, the degree-$d$
step of `TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K)` is canonically
$K$-linearly isomorphic to $\prod_{|\alpha| \le d} F_{d - |\alpha|}$. -/
noncomputable def tensorFiltrationRestrictTotalDegreeEquiv {F : ℕ → Submodule K M}
    (hF : Monotone F) (n d : ℕ) :
    TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d ≃ₗ[K]
      ∀ α : {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d}, F (d - α.val.sum (fun _ k ↦ k)) where
  toFun z α := ⟨tensorMvPolynomialRepr (Fin n) K M z.val α.val,
    ((mem_tensorFiltration_restrictTotalDegree_iff_forall hF).mp z.property).2 α.val α.property⟩
  map_add' z₁ z₂ := by ext α; simp
  map_smul' c z := by ext α; simp
  invFun g := ⟨(tensorMvPolynomialRepr (Fin n) K M).symm (packBoundedMonomialSlices n d g), by
    rw [mem_tensorFiltration_restrictTotalDegree_iff_forall hF, LinearEquiv.apply_symm_apply]
    refine ⟨fun α hgt ↦ ?_, fun α hle ↦ ?_⟩
    · simp [packBoundedMonomialSlices, not_le_of_gt hgt]
    · simp [packBoundedMonomialSlices, hle, (g ⟨α, hle⟩).property]⟩
  left_inv z := by
    apply Subtype.ext
    apply (tensorMvPolynomialRepr (Fin n) K M).injective
    ext α
    simp only [LinearEquiv.apply_symm_apply, packBoundedMonomialSlices, Finsupp.onFinset_apply]
    split_ifs with hα
    · rfl
    · exact (((mem_tensorFiltration_restrictTotalDegree_iff_forall hF).mp z.property).1 α
        (not_le.mp hα)).symm
  right_inv g := by
    ext α
    simp [packBoundedMonomialSlices, α.property]

/-- Coercion of `tensorFiltrationRestrictTotalDegreeEquiv` at exponent $\alpha$. -/
theorem tensorFiltrationRestrictTotalDegreeEquiv_def {F : ℕ → Submodule K M}
    (hF : Monotone F) (n d : ℕ)
    (z : TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d)
    (α : {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d}) :
    (tensorFiltrationRestrictTotalDegreeEquiv hF n d z α : M) =
      tensorMvPolynomialRepr (Fin n) K M z.val α.val := by
  simp [tensorFiltrationRestrictTotalDegreeEquiv]

/-- Coercion of `tensorFiltrationRestrictTotalDegreeEquiv` at exponent $\alpha$. -/
@[simp, grind =]
theorem coe_tensorFiltrationRestrictTotalDegreeEquiv_apply {F : ℕ → Submodule K M}
    (hF : Monotone F) (n d : ℕ)
    (z : TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d)
    (α : {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d}) :
    (tensorFiltrationRestrictTotalDegreeEquiv hF n d z α : M) =
      tensorMvPolynomialRepr (Fin n) K M z.val α.val := by
  simp [tensorFiltrationRestrictTotalDegreeEquiv]

end MonomialSlice

/-! ### 4. One-Variable Evaluation-at-Zero Exact Step -/

section EvalZeroStep

variable {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]

/-- Evaluation at $0 \in K$ on the polynomial factor maps
`TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d` into $F_d$. -/
noncomputable def tensorFiltrationEvalZeroLM {F : ℕ → Submodule K M}
    (hF : Monotone F) (d : ℕ) :
    TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d →ₗ[K] F d where
  toFun z := ⟨tensorMvPolynomialRepr (Fin 1) K M z.val 0, by
    simpa using
      ((mem_tensorFiltration_restrictTotalDegree_iff_forall hF).mp z.property).2 0 (by simp)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Unfolding of `tensorFiltrationEvalZeroLM` in terms of the constant-monomial coordinate. -/
theorem tensorFiltrationEvalZeroLM_def {F : ℕ → Submodule K M} (hF : Monotone F) (d : ℕ)
    (z : TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d) :
    (tensorFiltrationEvalZeroLM hF d z : M) =
      tensorMvPolynomialRepr (Fin 1) K M z.val 0 := by rfl

/-- Coercion of `tensorFiltrationEvalZeroLM` to $M$ equals the degree-zero monomial coordinate. -/
@[simp, grind =]
theorem coe_tensorFiltrationEvalZeroLM_apply {F : ℕ → Submodule K M} (hF : Monotone F)
    (d : ℕ) (z : TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d) :
    (tensorFiltrationEvalZeroLM hF d z : M) =
      tensorMvPolynomialRepr (Fin 1) K M z.val 0 := by rfl

/-- On a pure tensor $m \otimes p$ in the degree-$d$ filtered tensor product,
`tensorFiltrationEvalZeroLM` evaluates $p$ at $0$ and scales $m$. -/
theorem coe_tensorFiltrationEvalZeroLM_tmul {F : ℕ → Submodule K M} (hF : Monotone F)
    {d : ℕ} {m : M} {p : MvPolynomial (Fin 1) K}
    (hmp : m ⊗ₜ[K] p ∈ TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d) :
    (tensorFiltrationEvalZeroLM hF d ⟨m ⊗ₜ[K] p, hmp⟩ : M) = MvPolynomial.eval 0 p • m := by
  simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

private lemma one_mem_restrictTotalDegree_zero :
    (1 : MvPolynomial (Fin 1) K) ∈ MvPolynomial.restrictTotalDegree (Fin 1) K 0 := by
  rw [MvPolynomial.mem_restrictTotalDegree]; simp

/-- Evaluation at $0$ maps
`TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d` surjectively onto $F_d$.
-/
theorem tensorFiltrationEvalZeroLM_surjective {F : ℕ → Submodule K M} (hF : Monotone F)
    (d : ℕ) :
    Function.Surjective (tensorFiltrationEvalZeroLM hF d) := fun x ↦ by
  refine ⟨⟨x.val ⊗ₜ[K] 1, TauCeti.tmul_mem_tensorFiltration (Nat.add_zero d).le x.property
    one_mem_restrictTotalDegree_zero⟩, ?_⟩
  ext; simp

/-- In degree $d = 0$, evaluation at $0$ induces a $K$-linear isomorphism
`TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) 0 ≃ₗ[K] F 0`. -/
noncomputable def tensorFiltrationEvalZeroEquivZero {F : ℕ → Submodule K M}
    (hF : Monotone F) :
    TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) 0 ≃ₗ[K] F 0 where
  toLinearMap := tensorFiltrationEvalZeroLM hF 0
  invFun x := ⟨x.val ⊗ₜ[K] 1, TauCeti.tmul_mem_tensorFiltration le_rfl x.property
    one_mem_restrictTotalDegree_zero⟩
  left_inv z := by
    apply Subtype.ext; apply (tensorMvPolynomialRepr (Fin 1) K M).injective; ext α
    by_cases hα : α = 0
    · subst hα; simp
    · have hpos : 0 < α.sum (fun _ k ↦ k) := by
        have hne : α 0 ≠ 0 := fun h0 ↦ hα (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]; omega
      have hz0 := ((mem_tensorFiltration_restrictTotalDegree_iff_forall hF).mp z.property).1 α hpos
      have h10 : ((1 : MvPolynomial (Fin 1) K).coeff α) = 0 := by
        simp [MvPolynomial.coeff_one, hα]
      simp [hz0, h10]
  right_inv x := by ext; simp

/-- Forward action of `tensorFiltrationEvalZeroEquivZero` agrees with
`tensorFiltrationEvalZeroLM hF 0`. -/
@[simp, grind =]
theorem tensorFiltrationEvalZeroEquivZero_apply {F : ℕ → Submodule K M} (hF : Monotone F)
    (z : TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) 0) :
    tensorFiltrationEvalZeroEquivZero hF z = tensorFiltrationEvalZeroLM hF 0 z := by
  simp [tensorFiltrationEvalZeroEquivZero]

private lemma finOne_finsupp_sum_eq (α : Fin 1 →₀ ℕ) : α.sum (fun _ k ↦ k) = α 0 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]

private lemma finOne_finsupp_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private lemma add_single_zero_one_injective :
    Function.Injective (fun α : Fin 1 →₀ ℕ ↦ α + Finsupp.single 0 1) := fun α β h ↦
  Finsupp.ext fun i ↦ by
    rw [Subsingleton.elim i 0]
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    simp only [add_apply, Finsupp.single_eq_same] at h0
    omega

private lemma repr_mulRight_X_zero_zero (u : M ⊗[K] MvPolynomial (Fin 1) K) :
    tensorMvPolynomialRepr (Fin 1) K M
      (LinearMap.lTensor M (LinearMap.mulRight K (MvPolynomial.X (0 : Fin 1))) u) 0 = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul m p => simp [MvPolynomial.coeff_mul_X']
  | add x y hx hy => rw [map_add, map_add, add_apply, hx, hy, add_zero]

private lemma repr_mulRight_X_zero_add_single (u : M ⊗[K] MvPolynomial (Fin 1) K)
    (α : Fin 1 →₀ ℕ) :
    tensorMvPolynomialRepr (Fin 1) K M
      (LinearMap.lTensor M (LinearMap.mulRight K (MvPolynomial.X (0 : Fin 1))) u)
        (α + Finsupp.single 0 1) =
      tensorMvPolynomialRepr (Fin 1) K M u α := by
  induction u using TensorProduct.inductionOn with
  | tmul m p => simp [MvPolynomial.coeff_mul_X]
  | add x y hx hy =>
    rw [LinearMap.map_add, LinearEquiv.map_add, add_apply, hx, hy,
      LinearEquiv.map_add, add_apply]

/-- For $d + 1$, the kernel of `tensorFiltrationEvalZeroLM hF (d + 1)` is canonically $K$-linearly
isomorphic to `TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d`, with
inverse given by multiplication by $X_0$ on the polynomial factor. -/
noncomputable def tensorFiltrationEvalZeroKerEquiv {F : ℕ → Submodule K M}
    (hF : Monotone F) (d : ℕ) :
    LinearMap.ker (tensorFiltrationEvalZeroLM hF (d + 1)) ≃ₗ[K]
      TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d where
  -- Step 1: Forward map shifts monomial coordinates downward by one degree.
  toFun z := ⟨(tensorMvPolynomialRepr (Fin 1) K M).symm
      (Finsupp.lcomapDomain (R := K) (M := M) (· + Finsupp.single 0 1)
        add_single_zero_one_injective (tensorMvPolynomialRepr (Fin 1) K M z.val.val)), by
    rw [mem_tensorFiltration_restrictTotalDegree_iff_forall hF, LinearEquiv.apply_symm_apply]
    have hz := (mem_tensorFiltration_restrictTotalDegree_iff_forall hF).mp z.val.property
    refine ⟨fun α hgt ↦ ?_, fun α hle ↦ ?_⟩
    · simp only [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
      refine hz.1 _ ?_
      rw [finOne_finsupp_sum_eq] at hgt ⊢; simp; omega
    · simp only [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
      have hle' : (α + Finsupp.single 0 1).sum (fun _ k ↦ k) ≤ d + 1 := by
        rw [finOne_finsupp_sum_eq] at hle ⊢; simp; omega
      have hsub : d + 1 - (α + Finsupp.single 0 1).sum (fun _ k ↦ k) =
          d - α.sum (fun _ k ↦ k) := by
        rw [finOne_finsupp_sum_eq, finOne_finsupp_sum_eq]; simp
      exact hsub ▸ hz.2 (α + Finsupp.single 0 1) hle'⟩
  map_add' _ _ := by ext; simp only [Submodule.coe_add, map_add]
  map_smul' _ _ := by ext; simp only [SetLike.val_smul, map_smul, RingHom.id_apply]
  -- Step 2: Inverse map multiplies the polynomial factor on the right by X₀.
  invFun w := ⟨⟨LinearMap.lTensor M (LinearMap.mulRight K (MvPolynomial.X (0 : Fin 1))) w.val, by
      have hmap : Submodule.map (LinearMap.lTensor M
          (LinearMap.mulRight K (MvPolynomial.X (0 : Fin 1))))
          (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d) ≤
          TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) (d + 1) := by
        rw [Submodule.map_le_iff_le_comap, TauCeti.tensorFiltration_le_iff]
        intro i j hij x hx p hp
        simp only [Submodule.mem_comap, LinearMap.lTensor_tmul, LinearMap.mulRight_apply]
        have hX1 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K).totalDegree ≤ 1 := by
          rw [← MvPolynomial.mem_restrictTotalDegree, MvPolynomial.X]
          exact MvPolynomial.monomial_mem_restrictTotalDegree (by simp) 1
        have hpX : p * MvPolynomial.X (0 : Fin 1) ∈
            MvPolynomial.restrictTotalDegree (Fin 1) K (j + 1) := by
          rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
          exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hX1)
        exact TauCeti.tmul_mem_tensorFiltration (by omega) hx hpX
      exact hmap (Submodule.mem_map_of_mem w.property)⟩, by
    rw [LinearMap.mem_ker]; ext; exact repr_mulRight_X_zero_zero w.val⟩
  -- Step 3: Verify both inverse identities in monomial coordinates.
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext
    apply (tensorMvPolynomialRepr (Fin 1) K M).injective
    ext α
    cases hα0 : α 0 with
    | zero =>
      have hαeq : α = 0 := (finOne_finsupp_eq_single α).trans (by simp [hα0])
      subst hαeq
      have hz0 : tensorMvPolynomialRepr (Fin 1) K M z.val.val 0 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp z.property)
      exact (repr_mulRight_X_zero_zero _).trans hz0.symm
    | succ k =>
      have hαeq : α = Finsupp.single 0 k + Finsupp.single 0 1 :=
        (finOne_finsupp_eq_single α).trans (by rw [hα0, Finsupp.single_add])
      rw [hαeq, repr_mulRight_X_zero_add_single, LinearEquiv.apply_symm_apply,
        Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
  right_inv w := by
    apply Subtype.ext; apply (tensorMvPolynomialRepr (Fin 1) K M).injective
    ext α
    rw [LinearEquiv.apply_symm_apply, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
      repr_mulRight_X_zero_add_single]

/-- Inverse action of `tensorFiltrationEvalZeroKerEquiv` multiplies the polynomial factor by
$X_0$. -/
@[simp, grind =]
theorem coe_tensorFiltrationEvalZeroKerEquiv_symm_apply {F : ℕ → Submodule K M}
    (hF : Monotone F) (d : ℕ)
    (w : TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d) :
    (((tensorFiltrationEvalZeroKerEquiv hF d).symm w).val : M ⊗[K] MvPolynomial (Fin 1) K) =
      LinearMap.lTensor M (LinearMap.mulRight K (MvPolynomial.X (0 : Fin 1))) w.val := by
  simp [tensorFiltrationEvalZeroKerEquiv]

end EvalZeroStep

end Submodule

namespace PaperLib.Submodule

open _root_.Submodule in
/-- Forward action of `tensorFiltrationEvalZeroKerEquiv` shifts monomial coordinates downward by
one degree. -/
@[simp, grind =]
theorem coe_tensorFiltrationEvalZeroKerEquiv_apply {K M : Type*} [CommSemiring K]
    [AddCommMonoid M] [Module K M] {F : ℕ → Submodule K M} (hF : Monotone F) (d : ℕ)
    (z : LinearMap.ker (tensorFiltrationEvalZeroLM hF (d + 1))) (α : Fin 1 →₀ ℕ) :
    tensorMvPolynomialRepr (Fin 1) K M (tensorFiltrationEvalZeroKerEquiv hF d z).val α =
      tensorMvPolynomialRepr (Fin 1) K M z.val.val (α + Finsupp.single 0 1) := by
  simp [tensorFiltrationEvalZeroKerEquiv]

end PaperLib.Submodule

namespace Submodule

/-! ### 5. Finite-Rank Convolution Formulas and Formal Hilbert Series Identities -/

section DimensionAndHilbertSeries

/-- Finite-dimensionality of
`TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d` whenever each step
$F_j$ is a finite $K$-module and $F$ is ascending. -/
theorem moduleFinite_tensorFiltration_restrictTotalDegree {K M : Type*} [CommSemiring K]
    [AddCommMonoid M] [Module K M] {F : ℕ → Submodule K M} (hF : Monotone F)
    (hfin : ∀ j, Module.Finite K (F j)) (n d : ℕ) :
    Module.Finite K
      (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d) := by
  have : ∀ α : {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d},
      Module.Finite K (F (d - α.val.sum (fun _ k ↦ k))) := fun _ ↦ hfin _
  have : Finite {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d} :=
    Finite.of_equiv {α : Fin n →₀ ℕ // α.degree ≤ d}
      (Equiv.subtypeEquivRight fun α ↦ by rw [Finsupp.degree_apply, Finsupp.sum])
  cases nonempty_fintype {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d}
  exact Module.Finite.equiv (tensorFiltrationRestrictTotalDegreeEquiv hF n d).symm

section FieldDimension

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **One-Variable Exactness Recurrence**: over a field $K$, the evaluation-at-zero short exact
step yields
$\dim_K (F \otimes K[X_0])_{\le d+1} = \dim_K (F \otimes K[X_0])_{\le d} + \dim_K F_{d+1}$. -/
theorem finrank_tensorFiltration_fin_one_succ {F : ℕ → Submodule K M} (hF : Monotone F)
    (hfin : ∀ j, Module.Finite K (F j)) (d : ℕ) :
    Module.finrank K
        (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) (d + 1)) =
      Module.finrank K
        (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) d) +
        Module.finrank K (F (d + 1)) := by
  have : Module.Finite K
      (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin 1) K) (d + 1)) :=
    moduleFinite_tensorFiltration_restrictTotalDegree hF hfin 1 (d + 1)
  have hker := (tensorFiltrationEvalZeroKerEquiv hF d).finrank_eq
  have hrng : LinearMap.range (tensorFiltrationEvalZeroLM hF (d + 1)) = ⊤ :=
    LinearMap.range_eq_top.mpr (tensorFiltrationEvalZeroLM_surjective hF (d + 1))
  have hrn := LinearMap.finrank_range_add_finrank_ker (tensorFiltrationEvalZeroLM hF (d + 1))
  rw [hrng, finrank_top, hker, add_comm] at hrn
  exact hrn.symm

/-- **Multichoose Dimension Formula**: for an ascending filtration $F$ by finite-dimensional
$K$-subspaces over a field $K$,
$\dim_K (F \otimes K[X_1, \dots, X_n])_{\le d} = \sum_{j = 0}^d \bigl(\!\binom{n}{d - j}\!\bigr)
\dim_K F_j$. -/
theorem finrank_tensorFiltration_restrictTotalDegree {F : ℕ → Submodule K M}
    (hF : Monotone F) (hfin : ∀ j, Module.Finite K (F j)) (n d : ℕ) :
    Module.finrank K (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d) =
      ∑ j ∈ Finset.range (d + 1), n.multichoose (d - j) * Module.finrank K (F j) := by
  classical
  have : ∀ j, Module.Finite K (F j) := hfin
  -- Step 1: Transfer finrank across the finite product equivalence over `boundedExpFinset n d`.
  let eIdx : {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d} ≃ boundedExpFinset n d :=
    Equiv.subtypeEquivRight fun _ ↦ mem_boundedExpFinset_iff.symm
  let ePi : (∀ α : {α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ d},
      F (d - α.val.sum (fun _ k ↦ k))) ≃ₗ[K]
      ∀ β : boundedExpFinset n d, F (d - β.val.sum (fun _ k ↦ k)) :=
    LinearEquiv.piCongrLeft K
      (fun β : boundedExpFinset n d ↦ F (d - β.val.sum (fun _ k ↦ k))) eIdx
  rw [((tensorFiltrationRestrictTotalDegreeEquiv hF n d).trans ePi).finrank_eq,
    Module.finrank_pi_fintype, Finset.univ_eq_attach,
    Finset.sum_attach (boundedExpFinset n d)
      (fun α ↦ Module.finrank K (F (d - α.sum fun _ k ↦ k)))]
  -- Step 2: Partition `boundedExpFinset n d` by homogeneous degree `m` and reflect `j = d - m`.
  rw [boundedExpFinset, Finset.sum_biUnion]
  · have hstep : ∀ m ∈ Finset.range (d + 1),
        (∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag m,
          Module.finrank K (F (d - α.sum fun _ k ↦ k))) =
          n.multichoose m * Module.finrank K (F (d - m)) := fun m _ ↦ by
      have hcongr : ∀ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag m,
          Module.finrank K (F (d - α.sum fun _ k ↦ k)) = Module.finrank K (F (d - m)) := by
        intro α hα
        have hsum : α.sum (fun _ k ↦ k) = m := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact (Finset.mem_finsuppAntidiag.mp hα).1
        rw [hsum]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
        Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx1 : d + 1 - 1 - j = d - j := by omega
    have hidx2 : d - (d - j) = j := by omega
    rw [hidx1, hidx2]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun α hαa hαb ↦ hab ?_
    exact (Finset.mem_finsuppAntidiag.mp hαa).1.symm.trans (Finset.mem_finsuppAntidiag.mp hαb).1

/-- **Binomial Dimension Formula** ($n \ge 1$): for $n \ge 1$ and an ascending filtration $F$ by
finite-dimensional $K$-subspaces over a field $K$,
$\dim_K (F \otimes K[X_1, \dots, X_n])_{\le d} = \sum_{j = 0}^d \binom{d + n - j - 1}{n - 1}
\dim_K F_j$. -/
theorem finrank_tensorFiltration_restrictTotalDegree_choose {F : ℕ → Submodule K M}
    (hF : Monotone F) (hfin : ∀ j, Module.Finite K (F j)) {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank K (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K) d) =
      ∑ j ∈ Finset.range (d + 1), (d + n - j - 1).choose (n - 1) * Module.finrank K (F j) := by
  rw [finrank_tensorFiltration_restrictTotalDegree hF hfin n d]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.multichoose_eq]
  congr 1
  have heq1 : r + 1 + (d - j) - 1 = r + (d - j) := by omega
  have heq2 : d + (r + 1) - j - 1 = (d - j) + r := by omega
  rw [heq1, heq2, Nat.add_sub_cancel, add_comm r (d - j), Nat.choose_symm_add]

/-- Over any commutative ring $R$, the formal Hilbert series of
`TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K)` equals
$(1 - X)^{-n} H_F(X)$ via the unit `PowerSeries.invOneSubPow R n`. -/
theorem filtrationHilbertSeries_tensorFiltration_eq_invOneSubPow_mul (R : Type*) [CommRing R]
    {F : ℕ → Submodule K M} (hF : Monotone F) (hfin : ∀ j, Module.Finite K (F j)) (n : ℕ) :
    filtrationHilbertSeries R
        (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K)) =
      (PowerSeries.invOneSubPow R n : PowerSeries R) *
        filtrationHilbertSeries R F := by
  ext d
  rw [coeff_filtrationHilbertSeries, finrank_tensorFiltration_restrictTotalDegree hF hfin n d,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  simp only [Nat.cast_sum, Nat.cast_mul, PowerSeries.coeff_invOneSubPow_eq_multichoose,
    coeff_filtrationHilbertSeries]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx1 : d.succ - 1 - j = d - j := by omega
  have hidx2 : d - (d - j) = j := by omega
  rw [hidx1, hidx2]

/-- **Denominator-Cleared Hilbert Series Identity**: over any commutative coefficient ring $R$,
$(1 - X)^n H_{F \otimes K[X_1, \dots, X_n]}(X) = H_F(X)$. -/
theorem one_sub_X_pow_mul_filtrationHilbertSeries_tensorFiltration (R : Type*) [CommRing R]
    {F : ℕ → Submodule K M} (hF : Monotone F) (hfin : ∀ j, Module.Finite K (F j)) (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries R) ^ n *
        filtrationHilbertSeries R
          (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K)) =
      filtrationHilbertSeries R F := by
  rw [filtrationHilbertSeries_tensorFiltration_eq_invOneSubPow_mul R hF hfin n, ← mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    (PowerSeries.invOneSubPow R n).inv_val, one_mul]

/-- **Inverted Hilbert Series Identity**: over any coefficient field $R$ (such as $\mathbb{Q}$ or
$\mathbb{R}$), $H_{F \otimes K[X_1, \dots, X_n]}(X) = ((1 - X)^n)^{-1} H_F(X)$. -/
theorem filtrationHilbertSeries_tensorFiltration (R : Type*) [Field R]
    {F : ℕ → Submodule K M} (hF : Monotone F) (hfin : ∀ j, Module.Finite K (F j)) (n : ℕ) :
    filtrationHilbertSeries R
        (TauCeti.tensorFiltration F (MvPolynomial.restrictTotalDegree (Fin n) K)) =
      ((1 - PowerSeries.X : PowerSeries R) ^ n)⁻¹ *
        filtrationHilbertSeries R F := by
  rw [filtrationHilbertSeries_tensorFiltration_eq_invOneSubPow_mul R hF hfin n,
    PowerSeries.coe_invOneSubPow_eq_inv_one_sub_X_pow]

end FieldDimension

end DimensionAndHilbertSeries

/-! ### 6. Benchmark: Constant Filtration on a One-Dimensional Space -/

section Benchmark

/-- On the constant top filtration $F_d = \top$ of $K$, the degree-$d$ step of
`TauCeti.tensorFiltration (fun _ ↦ ⊤) (MvPolynomial.restrictTotalDegree (Fin n) K)` has dimension
$\binom{d + n}{n}$. -/
theorem finrank_tensorFiltration_const_top (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (TauCeti.tensorFiltration (fun _ ↦ (⊤ : Submodule K K))
      (MvPolynomial.restrictTotalDegree (Fin n) K) d) = (d + n).choose n := by
  rw [finrank_tensorFiltration_restrictTotalDegree monotone_const (fun _ ↦ inferInstance) n d]
  simp only [finrank_top, Module.finrank_self, mul_one]
  have href := Finset.sum_range_reflect (fun m ↦ n.multichoose m) (d + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [href, Nat.sum_range_multichoose, add_comm]

/-- The Hilbert series of the constant top filtration $F_d = \top$ on $K$ over any field $R$ equals
$(1 - X)^{-1}$. -/
theorem filtrationHilbertSeries_const_top (R K : Type*) [Field R] [Field K] :
    filtrationHilbertSeries R (fun _ ↦ (⊤ : Submodule K K)) =
      (1 - PowerSeries.X : PowerSeries R)⁻¹ := by
  have h1 : (PowerSeries.invOneSubPow R 1 : PowerSeries R) =
      filtrationHilbertSeries R (fun _ ↦ (⊤ : Submodule K K)) := by
    ext d
    simp [PowerSeries.coeff_invOneSubPow_eq_multichoose, finrank_top]
  rw [← h1, PowerSeries.coe_invOneSubPow_eq_inv_one_sub_X_pow, pow_one]

/-- On the constant top filtration $F_d = \top$ of $K$, the formal Hilbert series over any field $R$
equals $((1 - X)^{n + 1})^{-1}$. -/
theorem filtrationHilbertSeries_tensorFiltration_const_top (R K : Type*) [Field R] [Field K]
    (n : ℕ) :
    filtrationHilbertSeries R (TauCeti.tensorFiltration (fun _ ↦ (⊤ : Submodule K K))
      (MvPolynomial.restrictTotalDegree (Fin n) K)) =
      ((1 - PowerSeries.X : PowerSeries R) ^ (n + 1))⁻¹ := by
  rw [filtrationHilbertSeries_tensorFiltration R monotone_const (fun _ ↦ inferInstance) n,
    filtrationHilbertSeries_const_top, ← PowerSeries.mul_inv_rev, ← pow_succ']

/-- Rational Hilbert series benchmark $H(X) = ((1 - X)^{n + 1})^{-1} \in \mathbb{Q}\llbracket X
\rrbracket$ for the constant top filtration tensored with $n$-variable polynomials. -/
theorem filtrationHilbertSeries_tensorFiltration_const_top_rat (K : Type*) [Field K] (n : ℕ) :
    filtrationHilbertSeries ℚ (TauCeti.tensorFiltration (fun _ ↦ (⊤ : Submodule K K))
      (MvPolynomial.restrictTotalDegree (Fin n) K)) =
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ (n + 1))⁻¹ :=
  filtrationHilbertSeries_tensorFiltration_const_top ℚ K n

end Benchmark

end Submodule
