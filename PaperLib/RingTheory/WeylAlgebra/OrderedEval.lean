/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Canonical $*$-Involution, Generator Support, and PBW Algebraic Independence

Extends `PaperLib.RingTheory.WeylAlgebra.UniversalPBW` with:
1. Canonical $*$-involution (`StarRing (WeylAlgebra R σ)`) exchanging `X R i` and `D R i`.
2. PBW generator-subset support characterization (`WeylAlgebra.supportedIn`).
3. Ordered polynomial evaluation (`WeylAlgebra.mvEvalOrdered`) and filtered PBW algebraic
   independence (`WeylAlgebra.mvEvalCommAlgHom_injective_of_algebraicIndependent_homogeneousSlice`).

## Main declarations

- `WeylAlgebra.instStarRing`, `WeylAlgebra.star_X`, `WeylAlgebra.star_D`,
  `WeylAlgebra.star_algebraMap`, `WeylAlgebra.star_smul`, `WeylAlgebra.isSelfAdjoint_X_mul_D`.
- `WeylAlgebra.supportedIn`, `WeylAlgebra.mem_supportedIn_iff_pbw`,
  `WeylAlgebra.not_mem_supportedIn_of_pbw_coeff_ne_zero`.
- `WeylAlgebra.mvEvalOrdered`, `WeylAlgebra.mvEvalCommAlgHom`, `WeylAlgebra.sliceMvPolyEquiv`,
  `WeylAlgebra.mvEvalOrdered_ne_zero_of_algebraicIndependent_homogeneousSlice`.

## References

* Jon Links, *The Yang-Baxter paradox*, arXiv:2105.02437 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace WeylAlgebra

/-! ### 1. Canonical $*$-involution on `WeylAlgebra R σ` -/

section StarRing

private def starRingHomBase (R : Type*) [CommRing R] [StarRing R] : R →+* R where
  toFun := star; map_one' := star_one R; map_mul' := star_mul'
  map_zero' := star_zero R; map_add' := star_add

private theorem isWeylPair_op_D_X (R σ : Type*) [CommRing R] :
    IsWeylPair (fun i : σ ↦ MulOpposite.op (D R i)) (fun i : σ ↦ MulOpposite.op (X R i)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [← MulOpposite.op_mul, D_mul_D j i]
  · simp only [← MulOpposite.op_mul, X_mul_X j i]
  · simp only [← MulOpposite.op_mul, D_mul_X_of_ne hij.symm]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_add,
      D_mul_X_self]

private def starOpPair (R σ : Type*) [CommRing R] :
    { p : (σ → (WeylAlgebra R σ)ᵐᵒᵖ) × (σ → (WeylAlgebra R σ)ᵐᵒᵖ) // IsWeylPair p.1 p.2 } :=
  ⟨(fun i : σ ↦ MulOpposite.op (D R i), fun i : σ ↦ MulOpposite.op (X R i)),
    isWeylPair_op_D_X R σ⟩

@[instance_reducible]
private def starOpAlg (R σ : Type*) [CommRing R] [StarRing R] : Algebra R (WeylAlgebra R σ)ᵐᵒᵖ :=
  ((algebraMap R (WeylAlgebra R σ)ᵐᵒᵖ).comp (starRingHomBase R)).toAlgebra'
    fun r w ↦ Algebra.commutes (star r) w

private def starOpHom (R σ : Type*) [CommRing R] [StarRing R] :
    WeylAlgebra R σ →+* (WeylAlgebra R σ)ᵐᵒᵖ :=
  let _ := starOpAlg R σ; (lift R (starOpPair R σ)).toRingHom

private theorem starOpHom_X (R σ : Type*) [CommRing R] [StarRing R] (i : σ) :
    starOpHom R σ (X R i) = MulOpposite.op (D R i) := by
  let _ := starOpAlg R σ; exact lift_X (A := (WeylAlgebra R σ)ᵐᵒᵖ) (starOpPair R σ) i

private theorem starOpHom_D (R σ : Type*) [CommRing R] [StarRing R] (i : σ) :
    starOpHom R σ (D R i) = MulOpposite.op (X R i) := by
  let _ := starOpAlg R σ; exact lift_D (A := (WeylAlgebra R σ)ᵐᵒᵖ) (starOpPair R σ) i

private theorem starOpHom_algebraMap (R σ : Type*) [CommRing R] [StarRing R] (r : R) :
    starOpHom R σ (algebraMap R (WeylAlgebra R σ) r) =
      MulOpposite.op (algebraMap R (WeylAlgebra R σ) (star r)) := by
  let _ := starOpAlg R σ; exact (lift R (A := (WeylAlgebra R σ)ᵐᵒᵖ) (starOpPair R σ)).commutes r

/-- Canonical $*$-ring structure on `WeylAlgebra R σ` over any commutative $*$-ring `R`,
anti-automorphic on products, conjugating base scalars via `star`, and exchanging `X R i` with
`D R i`. -/
@[no_expose]
instance instStarRing (R σ : Type*) [CommRing R] [StarRing R] : StarRing (WeylAlgebra R σ) where
  star w := (starOpHom R σ w).unop
  star_involutive w := by
    induction w using induction_on with
    | halg r => simp only [starOpHom_algebraMap, MulOpposite.unop_op, star_star]
    | hX i => simp only [starOpHom_X, starOpHom_D, MulOpposite.unop_op]
    | hD i => simp only [starOpHom_D, starOpHom_X, MulOpposite.unop_op]
    | hadd a b ha hb => simp only [map_add, MulOpposite.unop_add, ha, hb]
    | hmul a b ha hb => simp only [map_mul, MulOpposite.unop_mul, ha, hb]
  star_mul a b := by simp only [map_mul, MulOpposite.unop_mul]
  star_add a b := by simp only [map_add, MulOpposite.unop_add]

variable {R σ : Type*} [CommRing R] [StarRing R]

/-- The $*$-involution on `WeylAlgebra R σ` sends `X R i` to `D R i`. -/
@[simp, grind =] theorem star_X (i : σ) : star (X R i) = D R i := by
  change (starOpHom R σ (X R i)).unop = D R i; rw [starOpHom_X, MulOpposite.unop_op]

/-- The $*$-involution on `WeylAlgebra R σ` sends `D R i` to `X R i`. -/
@[simp, grind =] theorem star_D (i : σ) : star (D R i) = X R i := by
  change (starOpHom R σ (D R i)).unop = X R i; rw [starOpHom_D, MulOpposite.unop_op]

/-- The $*$-involution on `WeylAlgebra R σ` acts on base scalars via `star`. -/
theorem star_algebraMap (r : R) :
    star (algebraMap R (WeylAlgebra R σ) r) = algebraMap R (WeylAlgebra R σ) (star r) := by
  change (starOpHom R σ (algebraMap R (WeylAlgebra R σ) r)).unop = _
  rw [starOpHom_algebraMap, MulOpposite.unop_op]

/-- The $*$-involution on `WeylAlgebra R σ` is conjugate-linear with respect to scalar
multiplication by `R`. -/
@[simp, grind =]
theorem star_smul (r : R) (w : WeylAlgebra R σ) : star (r • w) = star r • star w := by
  rw [Algebra.smul_def, star_mul, star_algebraMap, ← Algebra.commutes, ← Algebra.smul_def]

/-- For every index `i : σ`, the mode-number product `X R i * D R i` is self-adjoint in
`WeylAlgebra R σ`. -/
@[simp] theorem isSelfAdjoint_X_mul_D (i : σ) : IsSelfAdjoint (X R i * D R i) := by
  rw [isSelfAdjoint_iff, star_mul, star_D, star_X]

/-- The $*$-involution on `WeylAlgebra R σ` exchanges `XMonomial R α` and `DMonomial R α`. -/
@[simp, grind =] theorem star_XMonomial (α : σ →₀ ℕ) : star (XMonomial R α) = DMonomial R α := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i d α _ _ ih =>
    rw [XMonomial_add, star_mul, XMonomial_single, star_pow, star_X, ih, ← DMonomial_single,
      ← DMonomial_add, add_comm]

/-- The $*$-involution on `WeylAlgebra R σ` exchanges `DMonomial R β` and `XMonomial R β`. -/
@[simp, grind =] theorem star_DMonomial (β : σ →₀ ℕ) : star (DMonomial R β) = XMonomial R β := by
  rw [← star_XMonomial, star_star]

/-- The $*$-involution on `WeylAlgebra R σ` sends `XMonomial R p.1 * DMonomial R p.2` to
`XMonomial R p.2 * DMonomial R p.1`. -/
theorem star_universalPbwBasis (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    star (universalPbwBasis R σ p) = XMonomial R p.2 * DMonomial R p.1 := by
  rw [universalPbwBasis_apply, star_mul, star_DMonomial, star_XMonomial]

end StarRing

/-! ### 2. Generator-subset PBW support (`supportedIn`) -/

section SupportedIn

/-- The `R`-subalgebra of `WeylAlgebra R σ` generated by `gen R '' S`. -/
def supportedIn (R σ : Type*) [CommSemiring R] (S : Set (σ ⊕ σ)) :
    Subalgebra R (WeylAlgebra R σ) :=
  Algebra.adjoin R (gen R (σ := σ) '' S)

/-- Definitional equality for `WeylAlgebra.supportedIn`. -/
theorem supportedIn_def (R σ : Type*) [CommSemiring R] (S : Set (σ ⊕ σ)) :
    supportedIn R σ S = Algebra.adjoin R (gen R (σ := σ) '' S) := by rfl

/-- If `Sum.inl i ∈ S`, then `X R i ∈ supportedIn R σ S`. -/
theorem X_mem_supportedIn {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)} {i : σ}
    (hi : Sum.inl i ∈ S) : X R i ∈ supportedIn R σ S :=
  Algebra.subset_adjoin ⟨Sum.inl i, hi, rfl⟩

/-- If `Sum.inr i ∈ S`, then `D R i ∈ supportedIn R σ S`. -/
theorem D_mem_supportedIn {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)} {i : σ}
    (hi : Sum.inr i ∈ S) : D R i ∈ supportedIn R σ S :=
  Algebra.subset_adjoin ⟨Sum.inr i, hi, rfl⟩

private def SymbolSupportedIn {R σ : Type*} [CommSemiring R] (S : Set (σ ⊕ σ))
    (c : MvPolynomial σ (MvPolynomial σ R)) : Prop :=
  ∀ β ∈ c.support, (∀ j, β j ≠ 0 → Sum.inr j ∈ S) ∧
    ∀ α ∈ (c.coeff β).support, (∀ j, α j ≠ 0 → Sum.inl j ∈ S)

private lemma symbolSupportedIn_one {R σ : Type*} [CommSemiring R] (S : Set (σ ⊕ σ)) :
    SymbolSupportedIn (R := R) S 1 := by
  classical
  intro β hβ
  have hβ0 : β = 0 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hβ
      (by simp only [MvPolynomial.coeff_one, hne, ↓reduceIte])
  subst hβ0
  refine ⟨fun j hj ↦ absurd (zero_apply j) hj, fun α hα ↦ ?_⟩
  simp only [MvPolynomial.coeff_one, ↓reduceIte] at hα
  have hα0 : α = 0 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hα
      (by simp only [MvPolynomial.coeff_one, hne, ↓reduceIte])
  subst hα0
  exact fun j hj ↦ absurd (zero_apply j) hj

private lemma symbolSupportedIn_add {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)}
    {c₁ c₂ : MvPolynomial σ (MvPolynomial σ R)}
    (h₁ : SymbolSupportedIn S c₁) (h₂ : SymbolSupportedIn S c₂) :
    SymbolSupportedIn S (c₁ + c₂) := by
  classical
  intro β hβ
  refine ⟨fun j hj ↦ ?_, fun α hα ↦ ?_⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ₁ | hβ₂
    · exact (h₁ β hβ₁).1 j hj
    · exact (h₂ β hβ₂).1 j hj
  · rw [AddMonoidAlgebra.coeff_add, add_apply] at hα
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hα₁ | hα₂
    · exact (h₁ β (MvPolynomial.mem_support_iff.mpr fun h0 ↦ by
        rw [h0] at hα₁; simp at hα₁)).2 α hα₁
    · exact (h₂ β (MvPolynomial.mem_support_iff.mpr fun h0 ↦ by
        rw [h0] at hα₂; simp at hα₂)).2 α hα₂

private lemma support_X_mul_subset {R τ : Type*} [CommSemiring R]
    (i : τ) (p : MvPolynomial τ R) {γ : τ →₀ ℕ} (hγ : γ ∈ (MvPolynomial.X i * p).support) :
    ∃ v ∈ p.support, Finsupp.single i 1 + v = γ := by
  classical
  have hγ' : γ ∈ (MvPolynomial.monomial (Finsupp.single i 1) (1 : R) * p).support := by
    simpa only [MvPolynomial.X] using hγ
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγ')
  exact ⟨v, hv, by rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)]⟩

private lemma symbolSupportedIn_symbolMulX {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)}
    {i : σ} (hi : Sum.inl i ∈ S) {c : MvPolynomial σ (MvPolynomial σ R)}
    (hc : SymbolSupportedIn S c) :
    SymbolSupportedIn S (symbolMulX R σ i c) := by
  classical
  intro β hβ; rw [symbolMulX_apply] at hβ ⊢
  have hcoeff : (MvPolynomial.C (MvPolynomial.X i) * c).coeff β = MvPolynomial.X i * c.coeff β := by
    rw [← MvPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
  have hβ_mem : β ∈ c.support := MvPolynomial.mem_support_iff.mpr fun h0 ↦
    MvPolynomial.mem_support_iff.mp hβ (by rw [hcoeff, h0, mul_zero])
  refine ⟨(hc β hβ_mem).1, fun α hα ↦ ?_⟩; rw [hcoeff] at hα
  obtain ⟨v, hv, rfl⟩ := support_X_mul_subset i (c.coeff β) hα
  intro j hj; rcases eq_or_ne j i with rfl | hji
  · exact hi
  · exact (hc β hβ_mem).2 v hv j (by
      simpa only [add_apply, Finsupp.single_eq_of_ne hji, zero_add] using hj)

private lemma coeff_weylSymbolMapPDeriv {R σ : Type*} [CommSemiring R] (i : σ)
    (d : MvPolynomial σ (MvPolynomial σ R)) (β : σ →₀ ℕ) :
    (MvPolynomial.weylSymbolMapPDeriv R i d).coeff β = MvPolynomial.pderiv i (d.coeff β) := by
  classical
  induction d using MvPolynomial.induction_on' with
  | monomial γ p =>
    rw [MvPolynomial.weylSymbolMapPDeriv_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]; split_ifs <;> simp
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply, map_add, ih₁, ih₂]

private lemma symbolSupportedIn_symbolDeriv {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)}
    {i : σ} (hi : Sum.inr i ∈ S) {c : MvPolynomial σ (MvPolynomial σ R)}
    (hc : SymbolSupportedIn S c) :
    SymbolSupportedIn S (symbolDeriv R σ i c) := by
  classical
  have h1 : SymbolSupportedIn S (MvPolynomial.X i * c) := by
    intro β hβ; obtain ⟨v, hv, rfl⟩ := support_X_mul_subset i c hβ
    refine ⟨fun j hj ↦ ?_, fun α hα ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hji
      · exact hi
      · exact (hc v hv).1 j (by
          simpa only [add_apply, Finsupp.single_eq_of_ne hji, zero_add] using hj)
    · rw [MvPolynomial.coeff_X_mul] at hα; exact (hc v hv).2 α hα
  have h2 : SymbolSupportedIn S (MvPolynomial.weylSymbolMapPDeriv R i c) := by
    intro β hβ
    have hβ_mem : β ∈ c.support := MvPolynomial.mem_support_iff.mpr fun h0 ↦
      MvPolynomial.mem_support_iff.mp hβ (by rw [coeff_weylSymbolMapPDeriv, h0, map_zero])
    refine ⟨(hc β hβ_mem).1, fun α hα ↦ ?_⟩; rw [coeff_weylSymbolMapPDeriv] at hα
    have hα_mem : α + Finsupp.single i 1 ∈ (c.coeff β).support := by
      rw [MvPolynomial.mem_support_iff] at hα ⊢; rw [MvPolynomial.coeff_pderiv] at hα
      exact fun h0 ↦ hα (by rw [h0, zero_mul])
    intro j hj
    exact (hc β hβ_mem).2 (α + Finsupp.single i 1) hα_mem j
      (by rw [add_apply]; exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hj) _))
  simpa only [symbolDeriv_apply] using symbolSupportedIn_add h1 h2

private lemma XMonomial_mem_supportedIn {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)}
    {α : σ →₀ ℕ} (hα : ∀ i, α i ≠ 0 → Sum.inl i ∈ S) : XMonomial R α ∈ supportedIn R σ S :=
  (supportedIn R σ S).toSubmonoid.noncommProd_mem _ _ _ fun i hi ↦
    (supportedIn R σ S).pow_mem (X_mem_supportedIn (hα i (Finsupp.mem_support_iff.mp hi))) _

private lemma DMonomial_mem_supportedIn {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)}
    {β : σ →₀ ℕ} (hβ : ∀ i, β i ≠ 0 → Sum.inr i ∈ S) : DMonomial R β ∈ supportedIn R σ S :=
  (supportedIn R σ S).toSubmonoid.noncommProd_mem _ _ _ fun i hi ↦
    (supportedIn R σ S).pow_mem (D_mem_supportedIn (hβ i (Finsupp.mem_support_iff.mp hi))) _

/-- **PBW characterization of generator-subset subalgebras**: over any commutative semiring `R`,
`w : WeylAlgebra R σ` belongs to `supportedIn R σ S` iff every PBW basis pair `p = (α, β)` in the
support of `(universalPbwBasis R σ).repr w` uses only `X`-indices in `Sum.inl ⁻¹' S` and
`D`-indices in `Sum.inr ⁻¹' S`. -/
theorem mem_supportedIn_iff_pbw {R σ : Type*} [CommSemiring R] {S : Set (σ ⊕ σ)}
    {w : WeylAlgebra R σ} :
    w ∈ supportedIn R σ S ↔
      ∀ p ∈ ((universalPbwBasis R σ).repr w).support,
        (∀ i, p.1 i ≠ 0 → Sum.inl i ∈ S) ∧ (∀ i, p.2 i ≠ 0 → Sum.inr i ∈ S) := by
  classical
  refine ⟨fun hw ↦ ?_, fun hsupp ↦ ?_⟩
  · let A : Subalgebra R (WeylAlgebra R σ) :=
      { carrier := {u : WeylAlgebra R σ |
          ∀ c : MvPolynomial σ (MvPolynomial σ R),
            SymbolSupportedIn S c → SymbolSupportedIn S (symbolEndAlgHom R σ u c)}
        mul_mem' := fun hu hv c hc ↦ by rw [map_mul, mul_apply_eq_comp]; exact hu _ (hv c hc)
        one_mem' := fun c hc ↦ by simpa only [map_one, Module.End.one_eq_id, LinearMap.id_coe]
        add_mem' := fun hu hv c hc ↦ by
          rw [map_add, LinearMap.add_apply]; exact symbolSupportedIn_add (hu c hc) (hv c hc)
        zero_mem' := fun c _ β hβ ↦ by simp at hβ
        algebraMap_mem' := fun r c hc β hβ ↦ by
          rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
            Module.End.one_eq_id, LinearMap.id_coe] at hβ ⊢
          have hβ' : β ∈ c.support := MvPolynomial.support_smul hβ
          refine ⟨(hc β hβ').1, fun α hα ↦ ?_⟩
          rw [AddMonoidAlgebra.coeff_smul, smul_apply] at hα
          exact (hc β hβ').2 α (MvPolynomial.support_smul hα) }
    have hadj : supportedIn R σ S ≤ A := by
      rw [supportedIn_def, Algebra.adjoin_le_iff]
      rintro _ ⟨s, hs, rfl⟩ c hc
      rcases s with i | i
      · rw [gen_inl, symbolEndAlgHom_X]; exact symbolSupportedIn_symbolMulX hs hc
      · rw [gen_inr, symbolEndAlgHom_D]; exact symbolSupportedIn_symbolDeriv hs hc
    have hgood : SymbolSupportedIn S (symbolEndAlgHom R σ w 1) :=
      hadj hw 1 (symbolSupportedIn_one S)
    intro p hp
    have hcoeff : ((symbolEndAlgHom R σ w 1).coeff p.2).coeff p.1 ≠ 0 := by
      rw [Finsupp.mem_support_iff, ← pbwLinearMap_universalPbwLinearEquiv_symm_apply R w,
        repr_universalPbwBasis_pbwLinearMap,
        universalPbwLinearEquiv_symm_eq_symbolEndAlgHom_one] at hp
      exact hp
    have hp2 : p.2 ∈ (symbolEndAlgHom R σ w 1).support :=
      MvPolynomial.mem_support_iff.mpr fun h0 ↦
        hcoeff (by rw [h0, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply])
    exact ⟨(hgood p.2 hp2).2 p.1 (MvPolynomial.mem_support_iff.mpr hcoeff), (hgood p.2 hp2).1⟩
  · have hw_sum : w = ∑ p ∈ ((universalPbwBasis R σ).repr w).support,
        ((universalPbwBasis R σ).repr w p) • universalPbwBasis R σ p := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((universalPbwBasis R σ).linearCombination_repr w).symm
    rw [hw_sum]
    refine Subalgebra.sum_mem _ fun p hp ↦ Subalgebra.smul_mem _ ?_ _
    rw [universalPbwBasis_apply]
    exact (supportedIn R σ S).mul_mem
      (XMonomial_mem_supportedIn (hsupp p hp).1) (DMonomial_mem_supportedIn (hsupp p hp).2)

/-- **PBW support exclusion criterion**: if `w` has a nonzero PBW coordinate at `p = (α, β)` where
some active `X`-index or `D`-index lies outside `S`, then `w ∉ supportedIn R σ S`. -/
theorem not_mem_supportedIn_of_pbw_coeff_ne_zero {R σ : Type*} [CommSemiring R]
    {S : Set (σ ⊕ σ)} {w : WeylAlgebra R σ} {p : (σ →₀ ℕ) × (σ →₀ ℕ)}
    (hp : ((universalPbwBasis R σ).repr w) p ≠ 0)
    (hout : (∃ i, p.1 i ≠ 0 ∧ Sum.inl i ∉ S) ∨ (∃ i, p.2 i ≠ 0 ∧ Sum.inr i ∉ S)) :
    w ∉ supportedIn R σ S := by
  intro hw
  have hsupp := (mem_supportedIn_iff_pbw.mp hw) p (Finsupp.mem_support_iff.mpr hp)
  rcases hout with ⟨i, hi, hnot⟩ | ⟨i, hi, hnot⟩
  · exact hnot (hsupp.1 i hi)
  · exact hnot (hsupp.2 i hi)

end SupportedIn

/-! ### 3. Ordered polynomial evaluation and filtered PBW algebraic independence -/

section OrderedEval

/-- Ordered evaluation of `f : MvPolynomial (Fin q) R` on `w : Fin q → A` in a (possibly
noncommutative) `R`-algebra `A`, ordering factors by `Fin q`. -/
noncomputable def mvEvalOrdered {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (f : MvPolynomial (Fin q) R) : A :=
  ∑ m ∈ f.support, f.coeff m • (List.ofFn fun i : Fin q ↦ w i ^ m i).prod

/-- Definitional equality for `WeylAlgebra.mvEvalOrdered`. -/
theorem mvEvalOrdered_def {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (f : MvPolynomial (Fin q) R) :
    mvEvalOrdered w f =
      ∑ m ∈ f.support, f.coeff m • (List.ofFn fun i : Fin q ↦ w i ^ m i).prod := by
  rfl

/-- `mvEvalOrdered w` bundled as an `R`-linear map `MvPolynomial (Fin q) R →ₗ[R] A`. -/
noncomputable def mvEvalOrderedLinearMap {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {q : ℕ} (w : Fin q → A) : MvPolynomial (Fin q) R →ₗ[R] A :=
  (Finsupp.linearCombination R fun m : Fin q →₀ ℕ ↦ (List.ofFn fun i : Fin q ↦ w i ^ m i).prod) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] theorem mvEvalOrderedLinearMap_apply {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {q : ℕ} (w : Fin q → A) (f : MvPolynomial (Fin q) R) :
    mvEvalOrderedLinearMap (R := R) w f = mvEvalOrdered w f := by rfl

@[simp] theorem mvEvalOrdered_zero {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) : mvEvalOrdered w (0 : MvPolynomial (Fin q) R) = 0 :=
  (mvEvalOrderedLinearMap (R := R) w).map_zero

@[simp] theorem mvEvalOrdered_add {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (f g : MvPolynomial (Fin q) R) :
    mvEvalOrdered w (f + g) = mvEvalOrdered w f + mvEvalOrdered w g :=
  (mvEvalOrderedLinearMap (R := R) w).map_add f g

@[simp] theorem mvEvalOrdered_smul {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (r : R) (f : MvPolynomial (Fin q) R) :
    mvEvalOrdered w (r • f) = r • mvEvalOrdered w f :=
  (mvEvalOrderedLinearMap (R := R) w).map_smul r f

@[simp] theorem mvEvalOrdered_monomial {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {q : ℕ} (w : Fin q → A) (m : Fin q →₀ ℕ) (r : R) :
    mvEvalOrdered w (MvPolynomial.monomial m r) =
      r • (List.ofFn fun i : Fin q ↦ w i ^ m i).prod := by
  have hcoeff : (AddMonoidAlgebra.coeffLinearEquiv R) (MvPolynomial.monomial m r) =
      Finsupp.single m r := by
    ext n; change (MvPolynomial.monomial m r).coeff n = Finsupp.single m r n
    rw [MvPolynomial.coeff_monomial, Finsupp.single_apply]
  change (Finsupp.linearCombination R (fun a : Fin q →₀ ℕ ↦ (List.ofFn fun i ↦ w i ^ a i).prod))
    ((AddMonoidAlgebra.coeffLinearEquiv R) (MvPolynomial.monomial m r)) = _
  rw [hcoeff]; simp only [Finsupp.linearCombination_single]

@[simp] theorem mvEvalOrdered_C {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (r : R) :
    mvEvalOrdered w (MvPolynomial.C r) = algebraMap R A r := by
  rw [← MvPolynomial.monomial_zero', mvEvalOrdered_monomial]
  simp [List.ofFn_const, Algebra.algebraMap_eq_smul_one]

private lemma list_ofFn_prod_single {A : Type*} [Monoid A] {q : ℕ} (f : Fin q → A) (i : Fin q) :
    (List.ofFn fun j : Fin q ↦ if j = i then f i else 1).prod = f i := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ ?_ i
    · simp [List.ofFn_const]
    · intro j; split_ifs with h
      · exact absurd h (Fin.succ_ne_zero j).symm
      · rw [one_mul]; simpa only [Fin.succ_inj] using ih (fun k ↦ f k.succ) j

@[simp] theorem mvEvalOrdered_X {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (i : Fin q) :
    mvEvalOrdered w (MvPolynomial.X (R := R) i) = w i := by
  classical
  rw [MvPolynomial.X, mvEvalOrdered_monomial, one_smul]
  have hfn : (fun j : Fin q ↦ w j ^ (Finsupp.single i 1) j) =
      (fun j : Fin q ↦ if j = i then w i else 1) := by
    ext j; rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji, Finsupp.single_eq_of_ne hji]
  rw [hfn, list_ofFn_prod_single]

private lemma list_ofFn_prod_add_of_commute {A : Type*} [Monoid A] {q : ℕ} {w : Fin q → A}
    (hw : ∀ i j, Commute (w i) (w j)) (m n : Fin q → ℕ) :
    (List.ofFn fun i : Fin q ↦ w i ^ (m i + n i)).prod =
      (List.ofFn fun i : Fin q ↦ w i ^ m i).prod *
        (List.ofFn fun i : Fin q ↦ w i ^ n i).prod := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_add,
      ih (fun i j ↦ hw i.succ j.succ) (fun i ↦ m i.succ) (fun i ↦ n i.succ),
      List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have hcomm : Commute (w 0 ^ n 0) (List.ofFn fun i : Fin q ↦ w i.succ ^ m i.succ).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact Commute.pow_pow (hw 0 i.succ) (n 0) (m i.succ)
    rw [mul_assoc (w 0 ^ m 0), ← mul_assoc (w 0 ^ n 0), hcomm.eq, mul_assoc, ← mul_assoc]

/-- When the entries of `w : Fin q → A` pairwise commute, `mvEvalOrdered w` extends to an
`R`-algebra homomorphism `MvPolynomial (Fin q) R →ₐ[R] A`. -/
noncomputable def mvEvalCommAlgHom {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (hw : ∀ i j, Commute (w i) (w j)) : MvPolynomial (Fin q) R →ₐ[R] A where
  toFun := mvEvalOrdered w
  map_one' := by rw [← MvPolynomial.C_1 (R := R), mvEvalOrdered_C, map_one]
  map_mul' f g := by
    induction f using MvPolynomial.induction_on' with
    | monomial m r =>
      induction g using MvPolynomial.induction_on' with
      | monomial n s =>
        rw [MvPolynomial.monomial_mul_monomial, mvEvalOrdered_monomial,
          mvEvalOrdered_monomial, mvEvalOrdered_monomial, smul_mul_smul_comm]
        congr 1; exact list_ofFn_prod_add_of_commute hw m n
      | add g₁ g₂ ih₁ ih₂ =>
        rw [mul_add, mvEvalOrdered_add, mvEvalOrdered_add, mul_add, ih₁, ih₂]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [add_mul, mvEvalOrdered_add, mvEvalOrdered_add, add_mul, ih₁, ih₂]
  map_zero' := mvEvalOrdered_zero (R := R) w
  map_add' f g := mvEvalOrdered_add w f g
  commutes' r := mvEvalOrdered_C w r

@[simp] theorem coe_mvEvalCommAlgHom {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (hw : ∀ i j, Commute (w i) (w j)) :
    ⇑(mvEvalCommAlgHom (R := R) w hw) = mvEvalOrdered w := by rfl

@[simp] theorem mvEvalCommAlgHom_apply {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {q : ℕ} (w : Fin q → A) (hw : ∀ i j, Commute (w i) (w j)) (f : MvPolynomial (Fin q) R) :
    mvEvalCommAlgHom w hw f = mvEvalOrdered w f := by rfl

theorem mvEvalCommAlgHom_X {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {q : ℕ}
    (w : Fin q → A) (hw : ∀ i j, Commute (w i) (w j)) (i : Fin q) :
    mvEvalCommAlgHom w hw (MvPolynomial.X (R := R) i) = w i :=
  mvEvalOrdered_X w i

/-- Canonical `R`-algebra isomorphism
`MvPolynomial σ (MvPolynomial σ R) ≃ₐ[R] MvPolynomial (σ ⊕ σ) R` sending outer `X i` (momentum)
to `X (Sum.inr i)` and inner `C (X i)` (position) to `X (Sum.inl i)`. -/
noncomputable def sliceMvPolyEquiv (R σ : Type*) [CommSemiring R] :
    MvPolynomial σ (MvPolynomial σ R) ≃ₐ[R] MvPolynomial (σ ⊕ σ) R :=
  (MvPolynomial.sumAlgEquiv R σ σ).symm.trans (MvPolynomial.renameEquiv R (Equiv.sumComm σ σ))

@[simp, grind =] theorem sliceMvPolyEquiv_X (R σ : Type*) [CommSemiring R] (i : σ) :
    sliceMvPolyEquiv R σ (MvPolynomial.X i) = MvPolynomial.X (Sum.inr i) := by
  simp [sliceMvPolyEquiv]

@[simp, grind =] theorem sliceMvPolyEquiv_C_X (R σ : Type*) [CommSemiring R] (i : σ) :
    sliceMvPolyEquiv R σ (MvPolynomial.C (MvPolynomial.X i)) = MvPolynomial.X (Sum.inl i) := by
  simp [sliceMvPolyEquiv]

@[simp, grind =] theorem sliceMvPolyEquiv_C_C (R σ : Type*) [CommSemiring R] (r : R) :
    sliceMvPolyEquiv R σ (MvPolynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := by
  simp [sliceMvPolyEquiv]

@[simp, grind =] theorem sliceMvPolyEquiv_symm_X_inl (R σ : Type*) [CommSemiring R] (i : σ) :
    (sliceMvPolyEquiv R σ).symm (MvPolynomial.X (Sum.inl i)) =
      MvPolynomial.C (MvPolynomial.X i) := by simp [sliceMvPolyEquiv]

@[simp, grind =] theorem sliceMvPolyEquiv_symm_X_inr (R σ : Type*) [CommSemiring R] (i : σ) :
    (sliceMvPolyEquiv R σ).symm (MvPolynomial.X (Sum.inr i)) = MvPolynomial.X i := by
  simp [sliceMvPolyEquiv]

@[simp, grind =] theorem sliceMvPolyEquiv_symm_C (R σ : Type*) [CommSemiring R] (r : R) :
    (sliceMvPolyEquiv R σ).symm (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) := by
  simp [sliceMvPolyEquiv]

private lemma homogeneousSlice_zero_one (R σ : Type*) [CommRing R] :
    homogeneousSlice R σ 0 (1 : WeylAlgebra R σ) = 1 := by
  have h1 : (1 : WeylAlgebra R σ) = universalPbwBasis R σ (0, 0) := by simp
  rw [h1, homogeneousSlice_universalPbwBasis]; simp

private lemma pow_mem_pbwDegreeLE {R σ : Type*} [CommRing R] {u : WeylAlgebra R σ} {d : ℕ}
    (hu : u ∈ pbwDegreeLE R σ d) (k : ℕ) : u ^ k ∈ pbwDegreeLE R σ (k * d) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_pbwDegreeLE ih hu

private lemma homogeneousSlice_pow {R σ : Type*} [CommRing R] {u : WeylAlgebra R σ} {d : ℕ}
    (hu : u ∈ pbwDegreeLE R σ d) (k : ℕ) :
    homogeneousSlice R σ (k * d) (u ^ k) = (homogeneousSlice R σ d u) ^ k := by
  induction k with
  | zero => simp [homogeneousSlice_zero_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, homogeneousSlice_mul (pow_mem_pbwDegreeLE hu k) hu, ih]

private lemma list_ofFn_prod_mem_pbwDegreeLE {R σ : Type*} [CommRing R] {q : ℕ}
    {w : Fin q → WeylAlgebra R σ} {d : ℕ} (hw : ∀ i, w i ∈ pbwDegreeLE R σ d) (m : Fin q → ℕ) :
    (List.ofFn fun i : Fin q ↦ w i ^ m i).prod ∈ pbwDegreeLE R σ ((∑ i : Fin q, m i) * d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Nat.add_mul]
    exact mul_mem_pbwDegreeLE (pow_mem_pbwDegreeLE (hw 0) (m 0))
      (ih (fun i ↦ hw i.succ) (fun i ↦ m i.succ))

private lemma homogeneousSlice_list_ofFn_prod {R σ : Type*} [CommRing R] {q : ℕ}
    {w : Fin q → WeylAlgebra R σ} {d : ℕ} (hw : ∀ i, w i ∈ pbwDegreeLE R σ d) (m : Fin q → ℕ) :
    homogeneousSlice R σ ((∑ i : Fin q, m i) * d)
        (List.ofFn fun i : Fin q ↦ w i ^ m i).prod =
      ∏ i : Fin q, (homogeneousSlice R σ d (w i)) ^ m i := by
  induction q with
  | zero => simp [homogeneousSlice_zero_one]
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Fin.prod_univ_succ, Nat.add_mul,
      homogeneousSlice_mul (pow_mem_pbwDegreeLE (hw 0) (m 0))
        (list_ofFn_prod_mem_pbwDegreeLE (fun i ↦ hw i.succ) (fun i ↦ m i.succ)),
      homogeneousSlice_pow (hw 0) (m 0), ih (fun i ↦ hw i.succ) (fun i ↦ m i.succ)]

section Independence

variable {R σ : Type*} [CommRing R] {q : ℕ} {w : Fin q → WeylAlgebra R σ}
  (hw : ∀ i j, Commute (w i) (w j)) {d : ℕ} (hd : 1 ≤ d)
  (hw_deg : ∀ i, w i ∈ pbwDegreeLE R σ d)
  (hind : AlgebraicIndependent R
    (fun i ↦ sliceMvPolyEquiv R σ (homogeneousSlice R σ d (w i))))

include hd hw_deg hind in
/-- **Filtered PBW algebraic independence**: if `w : Fin q → WeylAlgebra R σ` consists of
commuting elements in `pbwDegreeLE R σ d` (`1 ≤ d`) whose top degree-`d` homogeneous PBW slices
are algebraically independent over `R`, then `mvEvalCommAlgHom w hw` is injective. -/
theorem mvEvalCommAlgHom_injective_of_algebraicIndependent_homogeneousSlice :
    Function.Injective (mvEvalCommAlgHom (R := R) w hw) := by
  classical
  rw [injective_iff_map_eq_zero]; intro f hf_zero; by_contra hf_ne
  let N : ℕ := f.totalDegree
  obtain ⟨m₀, hm₀_supp, hm₀_deg⟩ := Finset.exists_mem_eq_sup f.support
    (MvPolynomial.support_nonempty.mpr hf_ne) (fun m : Fin q →₀ ℕ ↦ m.sum fun _ e ↦ e)
  let fN : MvPolynomial (Fin q) R := MvPolynomial.homogeneousComponent N f
  have hdeg_eq : ∀ m : Fin q →₀ ℕ, m.degree = m.sum fun _ e ↦ e := fun m ↦
    (Finsupp.degree_eq_sum m).trans (Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  have hfN_ne : fN ≠ 0 := by
    intro h0; have hcoeff : fN.coeff m₀ = f.coeff m₀ := by
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h
      · rfl
      · exact absurd ((hdeg_eq m₀).trans hm₀_deg.symm) h
    rw [h0, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm₀_supp hcoeff.symm
  have hslice_eq : homogeneousSlice R σ (N * d) (mvEvalOrdered w f) =
      ∑ m ∈ f.support with (m.sum fun _ e ↦ e) = N,
        f.coeff m • ∏ i : Fin q, (homogeneousSlice R σ d (w i)) ^ m i := by
    rw [mvEvalOrdered_def, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [map_smul]
    have hm_le : (m.sum fun _ e ↦ e) ≤ N :=
      Finset.le_sup (f := fun s : Fin q →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
    have hm_sum : (∑ i : Fin q, m i) = m.sum fun _ e ↦ e :=
      (Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)).symm
    split_ifs with hdeg
    · rw [← hdeg, ← hm_sum, homogeneousSlice_list_ofFn_prod hw_deg m]
    · have hlt : (∑ i : Fin q, m i) * d < N * d := by
        rw [hm_sum]; exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hm_le hdeg) (by omega)
      rw [homogeneousSlice_eq_zero_of_mem_pbwDegreeLE hlt
        (list_ofFn_prod_mem_pbwDegreeLE hw_deg m), smul_zero]
  have haeval_eq : MvPolynomial.aeval
      (fun i ↦ sliceMvPolyEquiv R σ (homogeneousSlice R σ d (w i))) fN =
      sliceMvPolyEquiv R σ (homogeneousSlice R σ (N * d) (mvEvalOrdered w f)) := by
    rw [hslice_eq, map_sum]; conv_lhs => rw [← fN.support_sum_monomial_coeff, map_sum]
    have hsupp_fN : fN.support = {m ∈ f.support | (m.sum fun _ e ↦ e) = N} := by
      rw [MvPolynomial.support_homogeneousComponent]
      exact Finset.ext fun m ↦ by simp only [Finset.mem_filter, hdeg_eq]
    rw [hsupp_fN]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hcoeff : fN.coeff m = f.coeff m := by
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h
      · rfl
      · exact absurd ((hdeg_eq m).trans (Finset.mem_filter.mp hm).2) h
    rw [hcoeff, MvPolynomial.aeval_monomial, Algebra.smul_def, map_mul, AlgEquiv.commutes, map_prod]
    congr 1; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact Finset.prod_congr rfl fun i _ ↦ (map_pow (sliceMvPolyEquiv R σ) _ (m i)).symm
  apply fun h0 ↦ hfN_ne (hind.eq_zero_of_aeval_eq_zero fN h0); rw [haeval_eq]
  change sliceMvPolyEquiv R σ (homogeneousSlice R σ (N * d) (mvEvalCommAlgHom w hw f)) = 0
  rw [hf_zero, map_zero, map_zero]

include hw hd hw_deg hind in
/-- For every nonzero polynomial `f : MvPolynomial (Fin q) R`, ordered evaluation
`mvEvalOrdered w f` is nonzero whenever `w : Fin q → WeylAlgebra R σ` commutes pairwise, lies in
`pbwDegreeLE R σ d` (`1 ≤ d`), and has algebraically independent top degree-`d` PBW slices. -/
theorem mvEvalOrdered_ne_zero_of_algebraicIndependent_homogeneousSlice
    {f : MvPolynomial (Fin q) R} (hf : f ≠ 0) : mvEvalOrdered w f ≠ 0 :=
  (mvEvalCommAlgHom_injective_of_algebraicIndependent_homogeneousSlice hw hd hw_deg hind).ne hf

include hw hd hw_deg hind in
/-- Corollary for polynomials of positive total degree (`0 < f.totalDegree`). -/
theorem mvEvalOrdered_ne_zero_of_totalDegree_pos
    {f : MvPolynomial (Fin q) R} (hf : 0 < f.totalDegree) : mvEvalOrdered w f ≠ 0 :=
  mvEvalOrdered_ne_zero_of_algebraicIndependent_homogeneousSlice hw hd hw_deg hind
    (fun h0 ↦ by simp [h0] at hf)

include hw hd hw_deg hind in
/-- Corollary for non-constant polynomials (`∀ r : R, f ≠ MvPolynomial.C r`). -/
theorem mvEvalOrdered_ne_zero_of_ne_C
    {f : MvPolynomial (Fin q) R} (hf : ∀ r : R, f ≠ MvPolynomial.C r) : mvEvalOrdered w f ≠ 0 :=
  mvEvalOrdered_ne_zero_of_algebraicIndependent_homogeneousSlice hw hd hw_deg hind
    (by simpa only [MvPolynomial.C_0] using hf 0)

end Independence

end OrderedEval

end WeylAlgebra
