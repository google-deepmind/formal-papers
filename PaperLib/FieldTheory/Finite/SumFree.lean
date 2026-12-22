/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Sum-Free Functions, Zero-Sum Subspaces, and Carlet's Conjecture over Finite Fields

This module develops foundational definitions and structural results for higher-order sum-free
functions and zero-sum $\mathbb{F}_2$-subspaces over finite fields of characteristic $2$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Higher-order sum-free functions (`FiniteField.IsSumFreeOrder`) and zero-sum subspaces
   (`FiniteField.IsZeroSumSubspace`)**: formalizes $k$-th order sum-freedom via nonvanishing of
   pointwise sums over $k$-dimensional $\mathbb{F}_2$-affine subspaces and zero-sum
   $\mathbb{F}_2$-subspaces via vanishing of reciprocal sums $\sum_{0 \ne u \in E} u^{-1} = 0$,
   together with ring-isomorphism invariance and finiteness APIs.
2. **Affine coset reciprocal nonvanishing and zero-sum equivalence**: using the nodal subspace
   polynomial $P_E(X) = \prod_{u \in E} (X - u)$ (`Submodule.subspacePolynomial`) and its formal
   derivative in characteristic $2$, proves that for any $\mathbb{F}_2$-subspace $E$ of a
   characteristic-$2$ field $K$ and any $a \notin E$,
   $$\sum_{u \in E} (a + u)^{-1} = \frac{\prod_{0 \ne v \in E} v}{P_E(a)} \ne 0,$$
   and deduces that the binary multiplicative inverse function $x \mapsto x^{-1}$ is not $k$-th
   order sum-free on $K$ if and only if $K$ contains a $k$-dimensional zero-sum subspace.
3. **Carlet's Conjecture (`FiniteField.CarletSumFreeConjecture`)**: states Carlet's open
   conjecture for `GaloisField 2 n` ($3 \le k \le n - 3$), its equivalent zero-sum subspace
   formulation, and boundary dimension results ($k = 1$ and $k = \dim_{\mathbb{F}_2}(K) \ge 2$).

## Main definitions

* `FiniteField.IsSumFreeOrder`: $k$-th order sum-freedom of a map `f : K → K` over `ZMod 2`.
* `FiniteField.IsZeroSumSubspace`: zero-sum $\mathbb{F}_2$-linear subspaces
  $\sum_{u \in E} u^{-1} = 0$.
* `FiniteField.zmodLinearEquiv`: `ZMod 2`-linear equivalence induced by a ring isomorphism.
* `FiniteField.CarletSumFreeConjecture`: canonical open-conjecture predicate asserting that
  `x ↦ x⁻¹` on `GaloisField 2 n` is not $k$-th order sum-free for $3 \le k \le n - 3$.

## Main results

* `FiniteField.isSumFreeOrder_iff_exists_add`: coset characterization of $k$-th order sum-freedom.
* `FiniteField.isZeroSumSubspace_iff_sum_ne_zero`, `FiniteField.isZeroSumSubspace_map_ringEquiv`:
  nonzero-element reciprocal sum characterization and ring-isomorphism invariance.
* `FiniteField.sum_inv_add_eq_div_eval_subspacePolynomial`,
  `FiniteField.sum_inv_add_ne_zero_of_notMem`: explicit affine coset reciprocity identity and
  nonvanishing off $E$.
* `FiniteField.not_isSumFreeOrder_inv_iff_exists_isZeroSumSubspace`,
  `FiniteField.carletSumFreeConjecture_iff_exists_isZeroSumSubspace`: zero-sum subspace
  characterization for $x \mapsto x^{-1}$ and Carlet's conjecture.
* `FiniteField.not_isZeroSumSubspace_of_finrank_eq_one`, `FiniteField.isSumFreeOrder_inv_one`,
  `FiniteField.isZeroSumSubspace_top_of_finrank_ge_two`: $1$-dimensional obstruction, $1$-st order
  sum-freedom of $x \mapsto x^{-1}$, and top-space zero-sum property in dimension $\ge 2$.

## References

* C. Carlet, *On the vector subspaces of $\mathbb{F}_{2^n}$ over which the multiplicative inverse
  function sums to zero*, Designs, Codes and Cryptography (2024; IACR ePrint 2024/1007).
* C. Carlet, *Two generalizations of almost perfect nonlinearity*, Journal of Cryptology (2025;
  IACR ePrint 2024/841), Theorem 1.
* C. Carlet and X. Hou, *More on the sum-freedom of the multiplicative inverse function*,
  preprint (2024).
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, 2002, Ch. V–VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Xiang-dong Hou, Shujun Zhao, *On a Conjecture About the Sum-Freedom of the Binary
  Multiplicative Inverse Function*, arXiv:2504.21805 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace FiniteField

/-! ### 1. Higher-Order Sum-Free Functions and Zero-Sum Subspaces -/

section Definitions

/-- A function `f : K → K` on a finite $\mathbb{F}_2$-vector space is **$k$-th order sum-free**
if $\sum_{x \in A} f(x) \ne 0$ for every $k$-dimensional $\mathbb{F}_2$-affine subspace $A$ of
`K`. -/
@[expose] def IsSumFreeOrder {K : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Finite K]
    (f : K → K) (k : ℕ) : Prop :=
  ∀ A : AffineSubspace (ZMod 2) K,
    (A : Set K).Nonempty → Module.finrank (ZMod 2) A.direction = k →
      ∑ x ∈ (Set.toFinite (A : Set K)).toFinset, f x ≠ 0

/-- Definitional unfolding of `FiniteField.IsSumFreeOrder`. -/
theorem isSumFreeOrder_def {K : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Finite K]
    (f : K → K) (k : ℕ) :
    IsSumFreeOrder f k =
      (∀ A : AffineSubspace (ZMod 2) K,
        (A : Set K).Nonempty → Module.finrank (ZMod 2) A.direction = k →
          ∑ x ∈ (Set.toFinite (A : Set K)).toFinset, f x ≠ 0) :=
  rfl

/-- Characterization of `FiniteField.IsSumFreeOrder`. -/
@[simp, grind =]
theorem isSumFreeOrder_iff {K : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Finite K]
    (f : K → K) (k : ℕ) :
    IsSumFreeOrder f k ↔
      ∀ A : AffineSubspace (ZMod 2) K,
        (A : Set K).Nonempty → Module.finrank (ZMod 2) A.direction = k →
          ∑ x ∈ (Set.toFinite (A : Set K)).toFinset, f x ≠ 0 :=
  Iff.rfl

private lemma sum_affineSubspace_mk'_eq {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    [Finite K] (f : K → K) (a : K) (E : Submodule (ZMod 2) K) :
    ∑ x ∈ (Set.toFinite ((AffineSubspace.mk' a E : AffineSubspace (ZMod 2) K) : Set K)).toFinset,
        f x =
      ∑ u ∈ (Set.toFinite (E : Set K)).toFinset, f (a + u) := by
  classical
  have hbij :
      (Set.toFinite ((AffineSubspace.mk' a E : AffineSubspace (ZMod 2) K) : Set K)).toFinset =
        (Set.toFinite (E : Set K)).toFinset.image (fun u : K ↦ a + u) := by
    ext x
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_image,
      AffineSubspace.mem_mk', vsub_eq_sub]
    constructor
    · exact fun hx ↦ ⟨x - a, hx, add_sub_cancel a x⟩
    · rintro ⟨u, hu, rfl⟩
      rwa [add_sub_cancel_left]
  rw [hbij]
  exact Finset.sum_image (fun u₁ _ u₂ _ h ↦ add_left_cancel h)

/-- Coset characterization of `FiniteField.IsSumFreeOrder`: `f` is $k$-th order sum-free on `K`
if and only if $\sum_{u \in E} f(a + u) \ne 0$ for every $a \in K$ and every $k$-dimensional
$\mathbb{F}_2$-linear subspace `E` of `K`. -/
theorem isSumFreeOrder_iff_exists_add {K : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Finite K]
    (f : K → K) (k : ℕ) :
    IsSumFreeOrder f k ↔
      ∀ (a : K) (E : Submodule (ZMod 2) K),
        Module.finrank (ZMod 2) E = k →
          ∑ u ∈ (Set.toFinite (E : Set K)).toFinset, f (a + u) ≠ 0 := by
  constructor
  · intro hf a E hE
    let A : AffineSubspace (ZMod 2) K := AffineSubspace.mk' a E
    have hAne : (A : Set K).Nonempty := ⟨a, AffineSubspace.self_mem_mk' a E⟩
    have hAdir : Module.finrank (ZMod 2) A.direction = k := by
      rw [AffineSubspace.direction_mk']
      exact hE
    rw [← sum_affineSubspace_mk'_eq f a E]
    exact hf A hAne hAdir
  · intro h A hAne hAdir
    obtain ⟨a, ha⟩ := hAne
    have hAeq : A = AffineSubspace.mk' a A.direction :=
      (AffineSubspace.mk'_eq ha).symm
    have hsum_eq :
        ∑ x ∈ (Set.toFinite (A : Set K)).toFinset, f x =
          ∑ u ∈ (Set.toFinite (A.direction : Set K)).toFinset, f (a + u) := by
      conv_lhs => rw [hAeq]
      exact sum_affineSubspace_mk'_eq f a A.direction
    rw [hsum_eq]
    exact h a A.direction hAdir

/-- An $\mathbb{F}_2$-linear subspace `E` of a finite division ring `K` is a **zero-sum subspace**
if $\sum_{u \in E} u^{-1} = 0$ (where $0^{-1} = 0$, so this equals $\sum_{0 \ne u \in E} u^{-1}$).
-/
@[expose] def IsZeroSumSubspace {K : Type*} [DivisionRing K] [Module (ZMod 2) K] [Finite K]
    (E : Submodule (ZMod 2) K) : Prop :=
  ∑ u ∈ (Set.toFinite (E : Set K)).toFinset, u⁻¹ = 0

/-- Definitional unfolding of `FiniteField.IsZeroSumSubspace`. -/
theorem isZeroSumSubspace_def {K : Type*} [DivisionRing K] [Module (ZMod 2) K] [Finite K]
    (E : Submodule (ZMod 2) K) :
    IsZeroSumSubspace E = (∑ u ∈ (Set.toFinite (E : Set K)).toFinset, u⁻¹ = 0) :=
  rfl

/-- Characterization of `FiniteField.IsZeroSumSubspace`. -/
@[simp, grind =]
theorem isZeroSumSubspace_iff {K : Type*} [DivisionRing K] [Module (ZMod 2) K] [Finite K]
    (E : Submodule (ZMod 2) K) :
    IsZeroSumSubspace E ↔ ∑ u ∈ (Set.toFinite (E : Set K)).toFinset, u⁻¹ = 0 :=
  Iff.rfl

private lemma insert_zero_toFinset_ne_zero {K : Type*} [Zero K] [Finite K] [DecidableEq K]
    {s : Set K} (h0 : (0 : K) ∈ s) :
    insert (0 : K) (Set.toFinite {u : K | u ∈ s ∧ u ≠ 0}).toFinset =
      (Set.toFinite s).toFinset := by
  ext u
  simp only [Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_cases hu : u = 0
  · subst hu; simp [h0]
  · simp [hu]

/-- Characterization of `FiniteField.IsZeroSumSubspace` summing strictly over nonzero elements of
`E`. -/
theorem isZeroSumSubspace_iff_sum_ne_zero {K : Type*} [DivisionRing K] [Module (ZMod 2) K]
    [Finite K] (E : Submodule (ZMod 2) K) :
    IsZeroSumSubspace E ↔
      ∑ u ∈ (Set.toFinite {u : K | u ∈ E ∧ u ≠ 0}).toFinset, u⁻¹ = 0 := by
  classical
  rw [isZeroSumSubspace_iff]
  have hS_eq := insert_zero_toFinset_ne_zero (s := (E : Set K)) E.zero_mem
  have h0_not : (0 : K) ∉ (Set.toFinite {u : K | u ∈ (E : Set K) ∧ u ≠ 0}).toFinset := by
    simp
  have hsum :
      ∑ u ∈ (Set.toFinite (E : Set K)).toFinset, u⁻¹ =
        ∑ u ∈ (Set.toFinite {u : K | u ∈ (E : Set K) ∧ u ≠ 0}).toFinset, u⁻¹ := by
    rw [← hS_eq, Finset.sum_insert h0_not, inv_zero, zero_add]
  simpa [SetLike.mem_coe] using congrArg (· = (0 : K)) hsum

/-- Any ring isomorphism between `ZMod 2`-modules is `ZMod 2`-linear. -/
@[expose] def zmodLinearEquiv {K L : Type*} [Ring K] [Ring L] [Module (ZMod 2) K]
    [Module (ZMod 2) L] (e : K ≃+* L) : K ≃ₗ[ZMod 2] L where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' c x := by
    fin_cases c
    · change e ((0 : ZMod 2) • x) = (0 : ZMod 2) • e x
      simp
    · change e ((1 : ZMod 2) • x) = (1 : ZMod 2) • e x
      simp

/-- Evaluation formula for `FiniteField.zmodLinearEquiv`. -/
@[simp]
theorem zmodLinearEquiv_apply {K L : Type*} [Ring K] [Ring L] [Module (ZMod 2) K]
    [Module (ZMod 2) L] (e : K ≃+* L) (x : K) :
    zmodLinearEquiv e x = e x :=
  rfl

/-- Transport of `FiniteField.IsZeroSumSubspace` along a ring isomorphism between finite
fields. -/
theorem isZeroSumSubspace_map_ringEquiv {K L : Type*} [Field K] [Field L] [Finite K] [Finite L]
    [Module (ZMod 2) K] [Module (ZMod 2) L] (e : K ≃+* L) (E : Submodule (ZMod 2) K) :
    IsZeroSumSubspace (E.map (zmodLinearEquiv e : K →ₗ[ZMod 2] L)) ↔ IsZeroSumSubspace E := by
  classical
  let S_E := (Set.toFinite (E : Set K)).toFinset
  have himg :
      (Set.toFinite ((E.map (zmodLinearEquiv e : K →ₗ[ZMod 2] L) :
        Submodule (ZMod 2) L) : Set L)).toFinset = S_E.image e := by
    ext y
    simp only [S_E, Set.Finite.mem_toFinset, SetLike.mem_coe, Submodule.mem_map,
      Finset.mem_image, LinearEquiv.coe_toLinearMap, zmodLinearEquiv_apply]
  rw [isZeroSumSubspace_iff, isZeroSumSubspace_iff, himg,
    Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  have hsum_eq : ∑ x ∈ S_E, (e x)⁻¹ = e (∑ x ∈ S_E, x⁻¹) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (map_inv₀ e x).symm
  rw [hsum_eq, map_eq_zero_iff e e.injective]

end Definitions

/-! ### 2. Subspace Polynomial Derivative and Affine Coset Reciprocal Sum -/

section AffineCosetReciprocal

private lemma charP_two_of_algebra {K : Type*} [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  (Algebra.charP_iff (ZMod 2) K 2).mp inferInstance

private lemma subspacePolynomial_eq_prod_toFinset
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (E : Submodule (ZMod 2) K) :
    (have := Module.finite_of_finite (ZMod 2) (M := E); E.subspacePolynomial) =
      ∏ u ∈ (Set.toFinite (E : Set K)).toFinset, (X - C u) := by
  classical
  have := Module.finite_of_finite (ZMod 2) (M := E)
  let _ : Fintype E := Fintype.ofFinite E
  rw [Submodule.subspacePolynomial_eq_prod]
  refine Finset.prod_bij (fun u _ ↦ (u : K))
    (fun u _ ↦ (Set.Finite.mem_toFinset _).mpr u.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, (Set.Finite.mem_toFinset _).mp hu⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma derivative_subspacePolynomial_eq_C_coeff_one
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (E : Submodule (ZMod 2) K) :
    E.subspacePolynomial.derivative = C (E.subspacePolynomial.coeff 1) := by
  have : CharP K 2 := charP_two_of_algebra
  have := Module.finite_of_finite (ZMod 2) (M := E)
  have hlin : E.subspacePolynomial.IsQLinearized (Nat.card (ZMod 2)) :=
    Submodule.isQLinearized_subspacePolynomial E
  rw [Nat.card_zmod] at hlin
  ext m
  rw [coeff_derivative, coeff_C]
  rcases m with _ | _ | m
  · simp
  · rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero 0)), zero_add, Nat.cast_one]
    have htwo : (1 + 1 : K) = 0 := by rw [one_add_one_eq_two, CharTwo.two_eq_zero]
    rw [htwo, mul_zero]
  · rw [ite_eq_right (fun h ↦ by omega)]
    have hm3 : m + 3 ≠ 1 := by omega
    by_cases hzero : E.subspacePolynomial.coeff (m + 3) = 0
    · rw [hzero, zero_mul]
    · obtain ⟨i, hi⟩ := hlin (m + 3) hzero
      rcases i with _ | i
      · rw [pow_zero] at hi
        exact absurd hi hm3
      · have hdvd : 2 ∣ m + 3 := by
          change m + 3 = 2 ^ (i + 1) at hi
          rw [hi, pow_succ]
          exact dvd_mul_left 2 _
        have hcast : ((m + 3 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 2 (m + 3)).mpr hdvd
        have hcast' : ((m + 2 : ℕ) : K) + 1 = 0 := by
          rw [← Nat.cast_succ, hcast]
        rw [hcast', mul_zero]

private lemma coeff_one_subspacePolynomial_eq_prod
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (E : Submodule (ZMod 2) K) :
    E.subspacePolynomial.coeff 1 =
      ∏ u ∈ (Set.toFinite {u : K | u ∈ E ∧ u ≠ 0}).toFinset, u := by
  classical
  have : CharP K 2 := charP_two_of_algebra
  have := Module.finite_of_finite (ZMod 2) (M := E)
  have hS_eq := insert_zero_toFinset_ne_zero (s := (E : Set K)) E.zero_mem
  have h0_not : (0 : K) ∉ (Set.toFinite {u : K | u ∈ (E : Set K) ∧ u ≠ 0}).toFinset := by
    simp
  rw [subspacePolynomial_eq_prod_toFinset E, ← hS_eq, Finset.prod_insert h0_not, C_0, sub_zero,
    coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  simp only [eval_sub, eval_X, eval_C, zero_sub, CharTwo.neg_eq]

private lemma derivative_finset_prod_X_sub_C {K : Type*} [CommRing K] [DecidableEq K]
    (S : Finset K) :
    (∏ u ∈ S, (X - C u)).derivative = ∑ u ∈ S, ∏ v ∈ S.erase u, (X - C v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    rw [Finset.prod_insert hu, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, ih, Finset.mul_sum, Finset.sum_insert hu, Finset.erase_insert hu]
    congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : u ≠ w := fun h ↦ hu (h ▸ hw)
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun h ↦ hu (Finset.erase_subset w S h))]

/-- **Coset reciprocity identity**: for any $\mathbb{F}_2$-subspace `E` of a finite
characteristic-$2$ field `K` and any `a ∉ E`,
$$\sum_{u \in E} (a + u)^{-1} = \frac{\prod_{0 \ne v \in E} v}{P_E(a)}.$$ -/
theorem sum_inv_add_eq_div_eval_subspacePolynomial
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (E : Submodule (ZMod 2) K) {a : K} (ha : a ∉ E) :
    ∑ u ∈ (Set.toFinite (E : Set K)).toFinset, (a + u)⁻¹ =
      (∏ v ∈ (Set.toFinite {v : K | v ∈ E ∧ v ≠ 0}).toFinset, v) /
        (have := Module.finite_of_finite (ZMod 2) (M := E); E.subspacePolynomial.eval a) := by
  classical
  have : CharP K 2 := charP_two_of_algebra
  have := Module.finite_of_finite (ZMod 2) (M := E)
  let S := (Set.toFinite (E : Set K)).toFinset
  have hsub_eq : E.subspacePolynomial = ∏ u ∈ S, (X - C u) :=
    subspacePolynomial_eq_prod_toFinset E
  have hPa_ne : E.subspacePolynomial.eval a ≠ 0 :=
    mt (Submodule.eval_subspacePolynomial_eq_zero_iff E).mp ha
  have hderiv_eval : E.subspacePolynomial.derivative.eval a =
      ∏ v ∈ (Set.toFinite {v : K | v ∈ E ∧ v ≠ 0}).toFinset, v := by
    rw [derivative_subspacePolynomial_eq_C_coeff_one, eval_C, coeff_one_subspacePolynomial_eq_prod]
  have hderiv_prod : E.subspacePolynomial.derivative =
      ∑ u ∈ S, ∏ v ∈ S.erase u, (X - C v) := by
    rw [hsub_eq, derivative_finset_prod_X_sub_C]
  have hPa_eq_prod : E.subspacePolynomial.eval a = ∏ v ∈ S, (a - v) := by
    rw [hsub_eq, eval_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by simp
  have hprod_term :
      ∀ u ∈ S, (∏ v ∈ S.erase u, (a - v)) * (a - u) = E.subspacePolynomial.eval a :=
    fun u hu ↦ by rw [hPa_eq_prod, Finset.prod_erase_mul S (fun v ↦ a - v) hu]
  have hsum_mul : E.subspacePolynomial.eval a * ∑ u ∈ S, (a + u)⁻¹ =
      ∏ v ∈ (Set.toFinite {v : K | v ∈ E ∧ v ≠ 0}).toFinset, v := by
    rw [Finset.mul_sum]
    have hterm :
        ∀ u ∈ S, E.subspacePolynomial.eval a * (a + u)⁻¹ = ∏ v ∈ S.erase u, (a - v) := by
      intro u hu
      have hau_ne : a + u ≠ 0 := fun h0 ↦
        ha ((CharTwo.add_eq_zero.mp h0) ▸ (Set.Finite.mem_toFinset _).mp hu)
      have hsub_u : a - u = a + u := by rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [← hprod_term u hu, hsub_u, mul_assoc, mul_inv_cancel₀ hau_ne, mul_one]
    rw [Finset.sum_congr rfl hterm, ← hderiv_eval, hderiv_prod, ← coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [coe_evalRingHom, eval_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by simp
  exact eq_div_of_mul_eq hPa_ne (by rw [mul_comm, hsum_mul])

/-- **Affine subspace nonvanishing** (Carlet 2025, Theorem 1): for any $\mathbb{F}_2$-linear
subspace `E` of a finite characteristic-$2$ field `K` and any `a ∉ E` (i.e., any affine subspace
$a + E$ not containing $0$), $\sum_{u \in E} (a + u)^{-1} \ne 0$. -/
theorem sum_inv_add_ne_zero_of_notMem
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (E : Submodule (ZMod 2) K) {a : K} (ha : a ∉ E) :
    ∑ u ∈ (Set.toFinite (E : Set K)).toFinset, (a + u)⁻¹ ≠ 0 := by
  have := Module.finite_of_finite (ZMod 2) (M := E)
  rw [sum_inv_add_eq_div_eval_subspacePolynomial E ha]
  have hnum : (∏ v ∈ (Set.toFinite {v : K | v ∈ E ∧ v ≠ 0}).toFinset, v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ ((Set.Finite.mem_toFinset _).mp hv).2
  have hden : E.subspacePolynomial.eval a ≠ 0 :=
    mt (Submodule.eval_subspacePolynomial_eq_zero_iff E).mp ha
  exact div_ne_zero hnum hden

/-- Over a finite characteristic-$2$ field `K`, the multiplicative inverse function
$x \mapsto x^{-1}$ is not $k$-th order sum-free if and only if `K` contains a $k$-dimensional
zero-sum $\mathbb{F}_2$-subspace. -/
theorem not_isSumFreeOrder_inv_iff_exists_isZeroSumSubspace
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K] (k : ℕ) :
    ¬ IsSumFreeOrder (fun x : K ↦ x⁻¹) k ↔
      ∃ E : Submodule (ZMod 2) K, Module.finrank (ZMod 2) E = k ∧ IsZeroSumSubspace E := by
  classical
  have : CharP K 2 := charP_two_of_algebra
  rw [isSumFreeOrder_iff_exists_add]
  push Not
  constructor
  · rintro ⟨a, E, hE, hsum⟩
    by_cases ha : a ∈ E
    · refine ⟨E, hE, ?_⟩
      rw [isZeroSumSubspace_iff]
      let S := (Set.toFinite (E : Set K)).toFinset
      have himg : S.image (fun u : K ↦ a + u) = S := by
        ext x
        simp only [S, Finset.mem_image, Set.Finite.mem_toFinset, SetLike.mem_coe]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact E.add_mem ha hu
        · intro hx
          refine ⟨a + x, E.add_mem ha hx, ?_⟩
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hsum_eq : ∑ u ∈ S, (a + u)⁻¹ = ∑ u ∈ S, u⁻¹ := by
        conv_rhs => rw [← himg]
        exact (Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)).symm
      rwa [← hsum_eq]
    · exact absurd hsum (sum_inv_add_ne_zero_of_notMem E ha)
  · rintro ⟨E, hE, hzero⟩
    refine ⟨0, E, hE, ?_⟩
    simpa [isZeroSumSubspace_iff] using hzero

end AffineCosetReciprocal

/-! ### 3. Carlet's Conjecture and Small-Field Witnesses -/

section CarletConjecture

/-- **Carlet's Conjecture** (Carlet 2024): for every pair of natural numbers `n` and `k` with
`3 ≤ k` and `k ≤ n - 3`, the binary multiplicative inverse function $x \mapsto x^{-1}$ on
$\mathbb{F}_{2^n}$ (`GaloisField 2 n`) is not $k$-th order sum-free. -/
@[expose] def CarletSumFreeConjecture : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k ≤ n - 3 →
    ¬ IsSumFreeOrder (fun x : GaloisField 2 n ↦ x⁻¹) k

/-- Definitional unfolding of `FiniteField.CarletSumFreeConjecture`. -/
theorem carletSumFreeConjecture_def :
    CarletSumFreeConjecture =
      (∀ n k : ℕ, 3 ≤ k → k ≤ n - 3 →
        ¬ IsSumFreeOrder (fun x : GaloisField 2 n ↦ x⁻¹) k) :=
  rfl

/-- Characterization of `FiniteField.CarletSumFreeConjecture`. -/
@[simp, grind =]
theorem carletSumFreeConjecture_iff :
    CarletSumFreeConjecture ↔
      ∀ n k : ℕ, 3 ≤ k → k ≤ n - 3 →
        ¬ IsSumFreeOrder (fun x : GaloisField 2 n ↦ x⁻¹) k :=
  Iff.rfl

/-- Equivalence between `FiniteField.CarletSumFreeConjecture` and existence of $k$-dimensional
zero-sum $\mathbb{F}_2$-subspaces of `GaloisField 2 n` for all $3 \le k \le n - 3$. -/
theorem carletSumFreeConjecture_iff_exists_isZeroSumSubspace :
    CarletSumFreeConjecture ↔
      ∀ n k : ℕ, 3 ≤ k → k ≤ n - 3 →
        ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
          Module.finrank (ZMod 2) E = k ∧ IsZeroSumSubspace E := by
  rw [carletSumFreeConjecture_iff]
  refine forall₂_congr fun n k ↦ forall₂_congr fun _ _ ↦ ?_
  exact not_isSumFreeOrder_inv_iff_exists_isZeroSumSubspace k

/-- No $1$-dimensional $\mathbb{F}_2$-subspace of a finite characteristic-$2$ field is a zero-sum
subspace. -/
theorem not_isZeroSumSubspace_of_finrank_eq_one
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {E : Submodule (ZMod 2) K} (hE : Module.finrank (ZMod 2) E = 1) :
    ¬ IsZeroSumSubspace E := by
  classical
  rw [isZeroSumSubspace_iff_sum_ne_zero]
  let b := Module.finBasisOfFinrankEq (ZMod 2) E hE
  let u : K := (b 0 : K)
  have hu_ne : u ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero 0)
  have hS₀ : (Set.toFinite {v : K | v ∈ E ∧ v ≠ 0}).toFinset = {u} := by
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨hvE, hv0⟩
      have hv_top : (⟨v, hvE⟩ : E) ∈ Submodule.span (ZMod 2) {b 0} := by
        have hset : Set.range b = ({b 0} : Set E) := by
          ext x
          simp [Fin.exists_fin_one, eq_comm]
        rw [← hset, b.span_eq]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_top
      have hc' : c • u = v := congrArg Subtype.val hc
      fin_cases c
      · change (0 : ZMod 2) • u = v at hc'
        rw [zero_smul] at hc'
        exact absurd hc'.symm hv0
      · change (1 : ZMod 2) • u = v at hc'
        rw [one_smul] at hc'
        exact hc'.symm
    · rintro rfl
      exact ⟨(b 0).property, hu_ne⟩
  rw [hS₀, Finset.sum_singleton]
  exact inv_ne_zero hu_ne

/-- Consequently, the binary multiplicative inverse function is always $1$-st order sum-free on any
finite characteristic-$2$ field. -/
theorem isSumFreeOrder_inv_one
    (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K] :
    IsSumFreeOrder (fun x : K ↦ x⁻¹) 1 := by
  by_contra h
  obtain ⟨_, h1, hzero⟩ := (not_isSumFreeOrder_inv_iff_exists_isZeroSumSubspace (K := K) 1).mp h
  exact not_isZeroSumSubspace_of_finrank_eq_one h1 hzero

/-- Every finite characteristic-$2$ field `K` of $\mathbb{F}_2$-dimension at least $2$ is itself a
zero-sum subspace (`⊤ : Submodule (ZMod 2) K`). -/
theorem isZeroSumSubspace_top_of_finrank_ge_two
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (hK : 2 ≤ Module.finrank (ZMod 2) K) :
    IsZeroSumSubspace (⊤ : Submodule (ZMod 2) K) := by
  classical
  rw [isZeroSumSubspace_iff]
  let _ : Fintype K := Fintype.ofFinite K
  have hS : (Set.toFinite ((⊤ : Submodule (ZMod 2) K) : Set K)).toFinset = Finset.univ := by
    ext x
    simp
  rw [hS]
  have hinv_sum : ∑ x : K, x⁻¹ = ∑ x : K, x :=
    Finset.sum_bijective Inv.inv inv_involutive.bijective (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hinv_sum]
  have hcard : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  have hlt : 2 < Fintype.card K := by
    rw [hcard]
    calc
      2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ Module.finrank (ZMod 2) K := Nat.pow_le_pow_right (by decide) hK
  obtain ⟨a, ha0, ha1⟩ : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
    by_contra! h01
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [h01 x hx0]
    have hle : Fintype.card K ≤ ({0, 1} : Finset K).card := Finset.card_le_card hsub
    have hle2 : Fintype.card K ≤ 2 := hle.trans Finset.card_le_two
    omega
  have hmul : a * ∑ x : K, x = ∑ x : K, x := by
    rw [Finset.mul_sum]
    exact Finset.sum_bijective (fun x ↦ a * x) (Equiv.mulLeft₀ a ha0).bijective
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hsub0 : (a - 1) * ∑ x : K, x = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr ha1)

example : IsSumFreeOrder (fun x : GaloisField 2 3 ↦ x⁻¹) 1 :=
  isSumFreeOrder_inv_one (GaloisField 2 3)

example : IsZeroSumSubspace (⊤ : Submodule (ZMod 2) (GaloisField 2 2)) :=
  isZeroSumSubspace_top_of_finrank_ge_two (by
    rw [GaloisField.finrank 2 two_ne_zero])

end CarletConjecture

end FiniteField

end
