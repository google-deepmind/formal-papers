module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Monomial Cartesian Evaluation Codes and Canonical Reduced Remainders

This module develops monomial Cartesian evaluation codes over an arbitrary field $F$, finite
index set $\iota$, coordinate subsets $A = (A_i)_{i \in \iota}$ of $F$, and exponent set
$L \subseteq \mathbb{N}^\iota$. When $A_i = F$ for every $i$ and $L$ consists of reduced
monomials of total degree at most $r$, this recovers generalized Reed--Muller codes
(`TauCeti.reedMullerCode`); when $\lvert \iota \rvert = 1$, this recovers Reed--Solomon codes.

## Main declarations

* `CodingTheory.cartesianSet`, `CodingTheory.cartesianSet_def`, `CodingTheory.mem_cartesianSet_iff`,
  `CodingTheory.cartesianSetEquivPi`, `CodingTheory.card_cartesianSet`: the Cartesian product locus
  $\prod_{i \in \iota} A_i \subseteq F^\iota$ and its cardinality formula.
* `CodingTheory.cartesianReducedExponents`, `CodingTheory.cartesianReducedExponents_def`,
  `CodingTheory.mem_cartesianReducedExponents_iff`, `CodingTheory.card_cartesianReducedExponents`,
  `CodingTheory.cartesianReducedExponents_univ_eq_reducedExponents`: reduced exponent tuples
  $\prod_{i \in \iota} \{0, \dots, \lvert A_i\rvert - 1\}$ and their bridge to
  `TauCeti.reducedExponents`.
* `CodingTheory.cartesianMonomial`, `CodingTheory.cartesianMonomial_def`,
  `CodingTheory.eval_cartesianMonomial`, `CodingTheory.eval_cartesianMonomial_eq_monomialFun`,
  `CodingTheory.cartesianMonomial_zero`, `CodingTheory.cartesianMonomial_add`,
  `CodingTheory.cartesianMonomial_injective`: monic multivariate monomials indexed by
  $\iota \to \mathbb{N}$.
* `CodingTheory.cartesianEvalLinearMap`, `CodingTheory.cartesianEvalLinearMap_def`,
  `CodingTheory.cartesianEvalLinearMap_apply`: evaluation linear map from $F[X_i : i \in \iota]$ to
  functions on $\prod_{i \in \iota} A_i$.
* `CodingTheory.cartesianSpanOfExponents`, `CodingTheory.cartesianSpanOfExponents_def`,
  `CodingTheory.cartesianSpanOfExponents_mono`, `CodingTheory.linearIndependent_cartesianMonomial`,
  `CodingTheory.cartesianSpanOfExponentsBasis`,
  `CodingTheory.finrank_cartesianSpanOfExponents_eq_card`,
  `CodingTheory.finrank_cartesianSpanOfExponents`, `CodingTheory.cartesianCode`,
  `CodingTheory.cartesianCode_def`, `CodingTheory.cartesianCode_eq_map_cartesianSpanOfExponents`,
  `CodingTheory.cartesianCode_eq_range_domRestrict`, `CodingTheory.cartesianCode_empty`,
  `CodingTheory.cartesianCode_mono`, `CodingTheory.cartesianMonomial_eval_mem_cartesianCode`:
  monomial submodules and monomial Cartesian linear codes, together with their image/range
  characterizations.
* `CodingTheory.IsDivisibilityClosed`, `CodingTheory.isDivisibilityClosed_def`,
  `CodingTheory.isDivisibilityClosed_iff`, `CodingTheory.isDivisibilityClosed_empty`,
  `CodingTheory.isDivisibilityClosed_cartesianReducedExponents`,
  `CodingTheory.IsDivisibilityClosed.inter`, `CodingTheory.IsDivisibilityClosed.union`,
  `CodingTheory.isDivisibilityClosed_sum_le`: divisibility-closed (downward-closed / delta)
  exponent sets.
* `CodingTheory.linearIndependent_cartesianMonomialEval`,
  `CodingTheory.linearIndependent_cartesianMonomialEval_of_subset`,
  `CodingTheory.cartesianCodeBasis`, `CodingTheory.coe_cartesianCodeBasis_apply`,
  `CodingTheory.finrank_cartesianCode_eq_card`, `CodingTheory.finrank_cartesianCode`,
  `CodingTheory.cartesianCode_reducedExponents_eq_top`: Combinatorial Nullstellensatz linear
  independence and exact dimension $\lvert L\rvert$ for
  $L \subseteq \prod_{i \in \iota} \{0, \dots, \lvert A_i\rvert - 1\}$.
* `CodingTheory.cartesianReducedEvalEquiv`, `CodingTheory.cartesianReducedEvalEquiv_apply`,
  `CodingTheory.cartesianEvalEquiv`, `CodingTheory.cartesianEvalEquiv_apply`,
  `CodingTheory.cartesianReduce`, `CodingTheory.cartesianReduce_def`,
  `CodingTheory.cartesianReduce_mem`, `CodingTheory.cartesianEvalLinearMap_cartesianReduce`,
  `CodingTheory.cartesianReduce_eq_self_of_mem`, `CodingTheory.cartesianReduce_idem`,
  `CodingTheory.cartesianReduce_eq_zero_iff`,
  `CodingTheory.eval_mem_cartesianCode_iff_cartesianReduce_mem`: canonical reduced evaluation
  equivalence and idempotent reduction operator onto the reduced monomial span.
* `CodingTheory.funCongrLeft_mem_permutationAut_cartesianCode`,
  `CodingTheory.funCongrLeft_mem_permutationAut_cartesianCode_iff`: bridge from code-preserving
  coordinate permutations of $\prod_{i \in \iota} A_i$ to `TauCeti.permutationAut`.
* `CodingTheory.sampleCartesianFactors`, `CodingTheory.sampleCartesianExponents`,
  `CodingTheory.finrank_cartesianCode_zmod_five_example`,
  `CodingTheory.nontrivial_cartesianCode_zmod_five_example`: concrete 2-variable affine Cartesian
  code witnesses over $\mathbb{F}_5$.

## References

* H. H. López, C. Rentería-Tapia, and R. H. Villarreal, *Affine Cartesian codes*, Des. Codes
  Cryptogr. 70 (2014), 395--410.
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), 7--29.
* Eduardo Camps-Moreno, Hiram H. López, Eliseo Sarmiento, Ivan Soprunov, *On the affine
  permutation group of certain decreasing Cartesian codes*, arXiv:2405.08112 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MvPolynomial Submodule TauCeti
open scoped BigOperators

namespace CodingTheory

/-! ### 1. Cartesian evaluation sets and reduced exponent tuples -/

section CartesianSets

/-- The Cartesian product evaluation locus $\prod_{i \in \iota} A_i \subseteq (\iota \to F)$
determined by an indexed family of subsets $A : \iota \to \mathrm{Set}\, F$. -/
def cartesianSet {F ι : Type*} (A : ι → Set F) : Set (ι → F) :=
  Set.univ.pi A

/-- Definitional formula for `CodingTheory.cartesianSet`. -/
theorem cartesianSet_def {F ι : Type*} (A : ι → Set F) :
    cartesianSet A = Set.univ.pi A :=
  (rfl)

@[simp, grind =]
theorem mem_cartesianSet_iff {F ι : Type*} {A : ι → Set F} {P : ι → F} :
    P ∈ cartesianSet A ↔ ∀ i, P i ∈ A i := by
  simp [cartesianSet]

/-- Canonical equivalence between the subtype `↥(cartesianSet A)` and the dependent product
`∀ i, A i`. -/
def cartesianSetEquivPi {F ι : Type*} (A : ι → Set F) : ↥(cartesianSet A) ≃ ∀ i, A i where
  toFun P i := ⟨P.val i, mem_cartesianSet_iff.mp P.property i⟩
  invFun P := ⟨fun i ↦ (P i).val, mem_cartesianSet_iff.mpr fun i ↦ (P i).property⟩
  left_inv P := by ext i; rfl
  right_inv P := by ext i; rfl

/-- The cardinality of a finite Cartesian evaluation set `cartesianSet A` equals the product
$\prod_{i \in \iota} \lvert A_i\rvert$. -/
theorem card_cartesianSet {F ι : Type*} [Fintype ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] [Fintype ↥(cartesianSet A)] :
    Fintype.card ↥(cartesianSet A) = ∏ i, Fintype.card (A i) := by
  classical
  rw [Fintype.card_congr (cartesianSetEquivPi A), Fintype.card_pi]

/-- The finite set of $A$-reduced exponent tuples $\nu \in \mathbb{N}^\iota$ satisfying
$\nu_i < \lvert A_i\rvert$ for every coordinate $i \in \iota$. -/
def cartesianReducedExponents {F ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] : Finset (ι → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (Fintype.card (A i))

/-- Definitional `Fintype.piFinset` formula for `CodingTheory.cartesianReducedExponents`. -/
theorem cartesianReducedExponents_def {F ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] :
    cartesianReducedExponents A = Fintype.piFinset fun i ↦ Finset.range (Fintype.card (A i)) :=
  (rfl)

@[simp, grind =]
theorem mem_cartesianReducedExponents_iff {F ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Set F} [∀ i, Fintype (A i)] {ν : ι → ℕ} :
    ν ∈ cartesianReducedExponents A ↔ ∀ i, ν i < Fintype.card (A i) := by
  simp [cartesianReducedExponents]

/-- The number of $A$-reduced exponent tuples is $\prod_{i \in \iota} \lvert A_i\rvert$. -/
@[simp]
theorem card_cartesianReducedExponents {F ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] :
    #(cartesianReducedExponents A) = ∏ i, Fintype.card (A i) := by
  simp [cartesianReducedExponents]

/-- When $\iota = \mathrm{Fin}\, n$ and every factor $A_i = \mathrm{Set.univ}$ is the full finite
field $F$, `cartesianReducedExponents` coincides with `TauCeti.reducedExponents`. -/
theorem cartesianReducedExponents_univ_eq_reducedExponents (F : Type*) [Fintype F] (n : ℕ) :
    cartesianReducedExponents (fun _ : Fin n ↦ (Set.univ : Set F)) =
      reducedExponents (Fintype.card F) n := by
  ext ν
  simp [mem_cartesianReducedExponents_iff, mem_reducedExponents_iff]

end CartesianSets

/-! ### 2. Multivariate monomials, evaluation linear map, and Cartesian codes -/

section MonomialsAndCodes

/-- The monic multivariate polynomial $X^\nu = \prod_{i \in \iota} X_i^{\nu_i}$ in
`MvPolynomial ι F` attached to an exponent tuple $\nu : \iota \to \mathbb{N}$ on a finite index
set $\iota$. -/
def cartesianMonomial (F : Type*) [CommSemiring F] {ι : Type*} [Fintype ι] (ν : ι → ℕ) :
    MvPolynomial ι F :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) 1

/-- Definitional formula for `CodingTheory.cartesianMonomial`. -/
theorem cartesianMonomial_def (F : Type*) [CommSemiring F] {ι : Type*} [Fintype ι] (ν : ι → ℕ) :
    cartesianMonomial F ν = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) 1 :=
  (rfl)

/-- Evaluating `cartesianMonomial F ν` at a point $P : \iota \to F$ yields
$\prod_{i \in \iota} P_i^{\nu_i}$. -/
@[simp, grind =]
theorem eval_cartesianMonomial (F : Type*) [CommSemiring F] {ι : Type*} [Fintype ι]
    (ν : ι → ℕ) (P : ι → F) :
    MvPolynomial.eval P (cartesianMonomial F ν) = ∏ i, P i ^ ν i := by
  rw [cartesianMonomial_def, MvPolynomial.eval_monomial, one_mul]
  exact Finsupp.prod_fintype _ (fun i e ↦ P i ^ e) (fun _ ↦ pow_zero _)

/-- When $\iota = \mathrm{Fin}\, n$, evaluating `cartesianMonomial F ν` at $P$ agrees with
`TauCeti.monomialFun F ν P`. -/
theorem eval_cartesianMonomial_eq_monomialFun (F : Type*) [CommSemiring F] {n : ℕ}
    (ν : Fin n → ℕ) (P : Fin n → F) :
    MvPolynomial.eval P (cartesianMonomial F ν) = monomialFun F ν P := by
  simp

/-- At the zero exponent tuple, `cartesianMonomial F 0` is the constant polynomial `1`. -/
@[simp]
theorem cartesianMonomial_zero (F : Type*) [CommSemiring F] {ι : Type*} [Fintype ι] :
    cartesianMonomial F (0 : ι → ℕ) = 1 := by
  rw [cartesianMonomial_def]
  have h0 : Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) = 0 := by ext i; rfl
  rw [h0]
  simp

/-- `cartesianMonomial F` converts addition of exponent tuples into polynomial multiplication. -/
theorem cartesianMonomial_add (F : Type*) [CommSemiring F] {ι : Type*} [Fintype ι]
    (μ ν : ι → ℕ) :
    cartesianMonomial F (μ + ν) = cartesianMonomial F μ * cartesianMonomial F ν := by
  rw [cartesianMonomial_def, cartesianMonomial_def, cartesianMonomial_def,
    MvPolynomial.monomial_mul_monomial, one_mul]
  have hadd : Finsupp.equivFunOnFinite.symm (μ + ν) =
      Finsupp.equivFunOnFinite.symm μ + Finsupp.equivFunOnFinite.symm ν :=
    Finsupp.ext fun _ ↦ rfl
  rw [hadd]

/-- Over a nontrivial commutative semiring, distinct exponent tuples produce distinct monic
monomials. -/
theorem cartesianMonomial_injective (F : Type*) [CommSemiring F] [Nontrivial F]
    {ι : Type*} [Fintype ι] :
    Function.Injective (cartesianMonomial F (ι := ι)) := fun _ _ h ↦
  Finsupp.equivFunOnFinite.symm.injective (MvPolynomial.monomial_left_injective one_ne_zero h)

/-- Multivariate polynomial evaluation on a Cartesian product locus `cartesianSet A`, packaged as
an $F$-linear map `MvPolynomial ι F →ₗ[F] (↥(cartesianSet A) → F)`. -/
def cartesianEvalLinearMap {F ι : Type*} [CommRing F] (A : ι → Set F) :
    MvPolynomial ι F →ₗ[F] (↥(cartesianSet A) → F) where
  toFun f P := MvPolynomial.eval P.val f
  map_add' f g := by ext P; simp
  map_smul' c f := by ext P; simp [MvPolynomial.smul_eval]

/-- Definitional formula for `CodingTheory.cartesianEvalLinearMap`. -/
theorem cartesianEvalLinearMap_def {F ι : Type*} [CommRing F] (A : ι → Set F) :
    cartesianEvalLinearMap A =
      { toFun := fun f P ↦ MvPolynomial.eval P.val f
        map_add' := fun f g ↦ by ext P; simp
        map_smul' := fun c f ↦ by ext P; simp [MvPolynomial.smul_eval] } :=
  (rfl)

@[simp, grind =]
theorem cartesianEvalLinearMap_apply {F ι : Type*} [CommRing F] (A : ι → Set F)
    (f : MvPolynomial ι F) (P : ↥(cartesianSet A)) :
    cartesianEvalLinearMap A f P = MvPolynomial.eval P.val f :=
  (rfl)

/-- The $F$-submodule of `MvPolynomial ι F` spanned by the monic monomials `cartesianMonomial F ν`
for $\nu \in L$. -/
def cartesianSpanOfExponents (F : Type*) [CommRing F] {ι : Type*} [Fintype ι]
    (L : Set (ι → ℕ)) : Submodule F (MvPolynomial ι F) :=
  Submodule.span F (cartesianMonomial F '' L)

/-- Definitional span formula for `CodingTheory.cartesianSpanOfExponents`. -/
theorem cartesianSpanOfExponents_def (F : Type*) [CommRing F] {ι : Type*} [Fintype ι]
    (L : Set (ι → ℕ)) :
    cartesianSpanOfExponents F L = Submodule.span F (cartesianMonomial F '' L) :=
  (rfl)

/-- `cartesianSpanOfExponents` is monotone in the exponent set $L$. -/
@[gcongr]
theorem cartesianSpanOfExponents_mono (F : Type*) [CommRing F] {ι : Type*} [Fintype ι]
    {L₁ L₂ : Set (ι → ℕ)} (hL : L₁ ⊆ L₂) :
    cartesianSpanOfExponents F L₁ ≤ cartesianSpanOfExponents F L₂ :=
  Submodule.span_mono (Set.image_mono hL)

/-- Over any commutative ring, the monic monomials indexed by any exponent set
$L \subseteq (\iota \to \mathbb{N})$ are $F$-linearly independent in `MvPolynomial ι F`. -/
theorem linearIndependent_cartesianMonomial (F : Type*) [CommRing F]
    {ι : Type*} [Fintype ι] (L : Set (ι → ℕ)) :
    LinearIndependent F (fun ν : L ↦ cartesianMonomial F ν.val) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg ν hν
  have hcoeff := congrArg
    (fun p : MvPolynomial ι F ↦ p.coeff (Finsupp.equivFunOnFinite.symm ν.val)) hg
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
    cartesianMonomial_def, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
    AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single ν] at hcoeff
  · simpa using hcoeff
  · intro μ _ hne
    have hne' : ν.val ≠ μ.val := fun h ↦ hne (Subtype.ext h.symm)
    simp [hne']
  · intro hnot
    exact absurd hν hnot

/-- The canonical monomial $F$-basis of `cartesianSpanOfExponents F L` over any commutative ring. -/
def cartesianSpanOfExponentsBasis (F : Type*) [CommRing F]
    {ι : Type*} [Fintype ι] (L : Set (ι → ℕ)) :
    Module.Basis L F (cartesianSpanOfExponents F L) :=
  (Module.Basis.span (linearIndependent_cartesianMonomial F L)).map
    (LinearEquiv.ofEq _ _ (by rw [cartesianSpanOfExponents_def, Set.image_eq_range]))

/-- When $L$ is equipped with a `Fintype` instance, `cartesianSpanOfExponents F L` has rank
`Fintype.card L` over any nontrivial commutative ring satisfying `StrongRankCondition F`. -/
theorem finrank_cartesianSpanOfExponents_eq_card (F : Type*) [CommRing F]
    [StrongRankCondition F] {ι : Type*} [Fintype ι] (L : Set (ι → ℕ)) [Fintype L] :
    Module.finrank F (cartesianSpanOfExponents F L) = Fintype.card L := by
  rw [Module.finrank_eq_card_basis (cartesianSpanOfExponentsBasis F L)]

/-- When $L$ is finite, `cartesianSpanOfExponents F L` has rank `L.ncard`. -/
theorem finrank_cartesianSpanOfExponents (F : Type*) [CommRing F] [StrongRankCondition F]
    {ι : Type*} [Fintype ι] {L : Set (ι → ℕ)} (hL : L.Finite) :
    Module.finrank F (cartesianSpanOfExponents F L) = L.ncard := by
  have : Finite L := hL.to_subtype
  let _ : Fintype L := Fintype.ofFinite L
  rw [finrank_cartesianSpanOfExponents_eq_card, Set.ncard_eq_toFinset_card _ hL,
    Set.Finite.card_toFinset]

/-- The **monomial Cartesian evaluation code** $C_A(L) \le F^{\prod_i A_i}$ attached to a family
of subsets $A : \iota \to \mathrm{Set}\, F$ and an exponent set
$L \subseteq (\iota \to \mathbb{N})$, defined as the $F$-span of the evaluations of $X^\nu$
($\nu \in L$) on `cartesianSet A`. -/
def cartesianCode {F ι : Type*} [CommRing F] [Fintype ι] (A : ι → Set F)
    (L : Set (ι → ℕ)) : LinearCode F ↥(cartesianSet A) :=
  Submodule.span F ((fun ν ↦ cartesianEvalLinearMap A (cartesianMonomial F ν)) '' L)

/-- Definitional span formula for `CodingTheory.cartesianCode`. -/
theorem cartesianCode_def {F ι : Type*} [CommRing F] [Fintype ι] (A : ι → Set F)
    (L : Set (ι → ℕ)) :
    cartesianCode A L =
      Submodule.span F ((fun ν ↦ cartesianEvalLinearMap A (cartesianMonomial F ν)) '' L) :=
  (rfl)

/-- `cartesianCode A L` is the image of `cartesianSpanOfExponents F L` under the evaluation
linear map `cartesianEvalLinearMap A`. -/
theorem cartesianCode_eq_map_cartesianSpanOfExponents {F ι : Type*} [CommRing F] [Fintype ι]
    (A : ι → Set F) (L : Set (ι → ℕ)) :
    cartesianCode A L = (cartesianSpanOfExponents F L).map (cartesianEvalLinearMap A) := by
  rw [cartesianCode_def, cartesianSpanOfExponents_def, Submodule.map_span, Set.image_image]

/-- `cartesianCode A L` equals the range of `cartesianEvalLinearMap A` domain-restricted to
`cartesianSpanOfExponents F L`. -/
theorem cartesianCode_eq_range_domRestrict {F ι : Type*} [CommRing F] [Fintype ι]
    (A : ι → Set F) (L : Set (ι → ℕ)) :
    cartesianCode A L =
      LinearMap.range ((cartesianEvalLinearMap A).domRestrict (cartesianSpanOfExponents F L)) := by
  rw [cartesianCode_eq_map_cartesianSpanOfExponents]
  ext x
  simp

/-- For the empty exponent set $L = \emptyset$, `cartesianCode A ∅` is the zero code `⊥`. -/
@[simp]
theorem cartesianCode_empty {F ι : Type*} [CommRing F] [Fintype ι] (A : ι → Set F) :
    cartesianCode A (∅ : Set (ι → ℕ)) = ⊥ := by
  simp [cartesianCode_def]

/-- Monomial Cartesian codes are monotone in the exponent set $L$. -/
@[gcongr]
theorem cartesianCode_mono {F ι : Type*} [CommRing F] [Fintype ι] (A : ι → Set F)
    {L₁ L₂ : Set (ι → ℕ)} (hL : L₁ ⊆ L₂) :
    cartesianCode A L₁ ≤ cartesianCode A L₂ :=
  Submodule.span_mono (Set.image_mono hL)

/-- Whenever $\nu \in L$, the evaluation `cartesianEvalLinearMap A (cartesianMonomial F ν)`
belongs to `cartesianCode A L`. -/
theorem cartesianMonomial_eval_mem_cartesianCode {F ι : Type*} [CommRing F] [Fintype ι]
    (A : ι → Set F) {L : Set (ι → ℕ)} {ν : ι → ℕ} (hν : ν ∈ L) :
    cartesianEvalLinearMap A (cartesianMonomial F ν) ∈ cartesianCode A L :=
  Submodule.subset_span ⟨ν, hν, rfl⟩

end MonomialsAndCodes

/-! ### 3. Divisibility-closed (downward-closed) exponent sets -/

section DivisibilityClosed

/-- An exponent set $L \subseteq (\iota \to \mathbb{N})$ is *divisibility-closed* (or
*downward-closed* / a *delta set*) if whenever $u \in L$ and $v_i \le u_i$ for every $i \in \iota$,
one also has $v \in L$ (corresponding to $X^v \mid X^u$). -/
def IsDivisibilityClosed {ι : Type*} (L : Set (ι → ℕ)) : Prop :=
  ∀ ⦃u v : ι → ℕ⦄, u ∈ L → (∀ i, v i ≤ u i) → v ∈ L

/-- Definitional formula for `CodingTheory.IsDivisibilityClosed`. -/
theorem isDivisibilityClosed_def {ι : Type*} (L : Set (ι → ℕ)) :
    IsDivisibilityClosed L ↔ ∀ ⦃u v : ι → ℕ⦄, u ∈ L → (∀ i, v i ≤ u i) → v ∈ L :=
  Iff.rfl

@[simp, grind =]
theorem isDivisibilityClosed_iff {ι : Type*} {L : Set (ι → ℕ)} :
    IsDivisibilityClosed L ↔ ∀ ⦃u v : ι → ℕ⦄, u ∈ L → (∀ i, v i ≤ u i) → v ∈ L :=
  Iff.rfl

/-- The empty exponent set is divisibility-closed. -/
theorem isDivisibilityClosed_empty {ι : Type*} :
    IsDivisibilityClosed (∅ : Set (ι → ℕ)) := by
  intro u _ hu
  exact hu.elim

/-- The set of $A$-reduced exponent tuples is divisibility-closed. -/
theorem isDivisibilityClosed_cartesianReducedExponents {F ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] :
    IsDivisibilityClosed (cartesianReducedExponents A : Set (ι → ℕ)) := by
  intro u v hu hvu
  rw [Finset.mem_coe, mem_cartesianReducedExponents_iff] at hu ⊢
  intro i
  exact Nat.lt_of_le_of_lt (hvu i) (hu i)

/-- The intersection of two divisibility-closed exponent sets is divisibility-closed. -/
theorem IsDivisibilityClosed.inter {ι : Type*} {L₁ L₂ : Set (ι → ℕ)}
    (h₁ : IsDivisibilityClosed L₁) (h₂ : IsDivisibilityClosed L₂) :
    IsDivisibilityClosed (L₁ ∩ L₂) := by
  intro u v hu hvu
  exact ⟨h₁ hu.1 hvu, h₂ hu.2 hvu⟩

/-- The union of two divisibility-closed exponent sets is divisibility-closed. -/
theorem IsDivisibilityClosed.union {ι : Type*} {L₁ L₂ : Set (ι → ℕ)}
    (h₁ : IsDivisibilityClosed L₁) (h₂ : IsDivisibilityClosed L₂) :
    IsDivisibilityClosed (L₁ ∪ L₂) := by
  intro u v hu hvu
  rcases hu with hu₁ | hu₂
  · exact Or.inl (h₁ hu₁ hvu)
  · exact Or.inr (h₂ hu₂ hvu)

/-- For any degree bound $d \in \mathbb{N}$, the set of exponent tuples of total degree at most
$d$ is divisibility-closed. -/
theorem isDivisibilityClosed_sum_le {ι : Type*} [Fintype ι] (d : ℕ) :
    IsDivisibilityClosed {ν : ι → ℕ | ∑ i, ν i ≤ d} := by
  intro u v hu hvu
  exact (Finset.sum_le_sum fun i _ ↦ hvu i).trans hu

end DivisibilityClosed

/-! ### 4. Combinatorial Nullstellensatz linear independence and exact dimension -/

section LinearIndependenceAndDimension

private def cartesianSetReindex {F α β : Type*} (e : α ≃ β) (B : β → Set F) :
    ↥(cartesianSet (fun a ↦ B (e a))) ≃ ↥(cartesianSet B) where
  toFun P := ⟨fun b ↦ P.val (e.symm b), mem_cartesianSet_iff.mpr fun b ↦ by
    have h := mem_cartesianSet_iff.mp P.property (e.symm b)
    simpa using h⟩
  invFun Q := ⟨fun a ↦ Q.val (e a), mem_cartesianSet_iff.mpr fun a ↦
    mem_cartesianSet_iff.mp Q.property (e a)⟩
  left_inv P := by ext a; simp
  right_inv Q := by ext b; simp

private def cartesianReducedExponentsReindex {F α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (B : β → Set F) [∀ b, Fintype (B b)] :
    cartesianReducedExponents (fun a ↦ B (e a)) ≃ cartesianReducedExponents B where
  toFun ν := ⟨fun b ↦ ν.val (e.symm b), mem_cartesianReducedExponents_iff.mpr fun b ↦ by
    have h := mem_cartesianReducedExponents_iff.mp ν.property (e.symm b)
    simpa using h⟩
  invFun μ := ⟨fun a ↦ μ.val (e a), mem_cartesianReducedExponents_iff.mpr fun a ↦
    mem_cartesianReducedExponents_iff.mp μ.property (e a)⟩
  left_inv ν := by ext a; simp
  right_inv μ := by ext b; simp

private def optionCons {α β : Type*} (b₀ : β) (b : α → β) : Option α → β
  | none => b₀
  | some a => b a

@[simp]
private lemma optionCons_none {α β : Type*} (b₀ : β) (b : α → β) :
    optionCons b₀ b none = b₀ :=
  rfl

@[simp]
private lemma optionCons_some {α β : Type*} (b₀ : β) (b : α → β) (a : α) :
    optionCons b₀ b (some a) = b a :=
  rfl

private lemma optionCons_mem_cartesianSet {F α : Type*} {A : Option α → Set F}
    {x : F} (hx : x ∈ A none) {P : ↥(cartesianSet fun a ↦ A (some a))} :
    optionCons x P.val ∈ cartesianSet A := by
  rw [mem_cartesianSet_iff]
  intro i
  cases i with
  | none => exact hx
  | some a => exact mem_cartesianSet_iff.mp P.property a

private lemma optionCons_mem_cartesianReducedExponents {F α : Type*} [Fintype α] [DecidableEq α]
    {A : Option α → Set F} [∀ i, Fintype (A i)]
    {k : ℕ} (hk : k < Fintype.card (A none))
    {μ : α → ℕ} (hμ : μ ∈ cartesianReducedExponents fun a : α ↦ A (some a)) :
    optionCons k μ ∈ cartesianReducedExponents A := by
  rw [mem_cartesianReducedExponents_iff]
  intro i
  cases i with
  | none => exact hk
  | some a => exact mem_cartesianReducedExponents_iff.mp hμ a

/-- **Combinatorial Nullstellensatz linear independence**: over any field $F$, for any finite
index set $\iota$ and finite coordinate subsets $A : \iota \to \mathrm{Set}\, F$, the reduced
monomial evaluations
`{cartesianEvalLinearMap A (cartesianMonomial F ν) | ν ∈ cartesianReducedExponents A}`
are $F$-linearly independent in `↥(cartesianSet A) → F`. -/
theorem linearIndependent_cartesianMonomialEval {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] :
    LinearIndependent F
      (fun ν : cartesianReducedExponents A ↦
        cartesianEvalLinearMap A (cartesianMonomial F ν.val)) := by
  revert A ‹DecidableEq ι›
  refine Fintype.induction_empty_option
    (P := fun α _ ↦ ∀ [DecidableEq α] (A : α → Set F) [∀ i, Fintype (A i)],
      LinearIndependent F (fun ν : cartesianReducedExponents A ↦
        cartesianEvalLinearMap A (cartesianMonomial F ν.val)))
    ?_ ?_ ?_ ι
  · intro α β instβ e ih _ B _
    let _ : Fintype α := @Fintype.ofEquiv α β instβ e.symm
    classical
    let A₀ : α → Set F := fun a ↦ B (e a)
    let eSet := cartesianSetReindex e B
    let eExp := cartesianReducedExponentsReindex e B
    have hli₀ : LinearIndependent F
        (fun ν : cartesianReducedExponents A₀ ↦
          cartesianEvalLinearMap A₀ (cartesianMonomial F ν.val)) := ih A₀
    have hli₁ :=
      (((LinearEquiv.funCongrLeft F F eSet.symm).toLinearMap.linearIndependent_iff
        (LinearEquiv.ker _)).mpr hli₀).comp eExp.symm eExp.symm.injective
    convert hli₁ using 1
    ext μ P
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, cartesianEvalLinearMap_apply, eval_cartesianMonomial]
    refine (Fintype.prod_equiv e (fun a ↦ ((eSet.symm P).val a) ^ ((eExp.symm μ).val a))
      (fun b ↦ P.val b ^ μ.val b) fun a ↦ ?_).symm
    simp [eSet, eExp, cartesianSetReindex, cartesianReducedExponentsReindex]
  · intro _ A _
    rw [Fintype.linearIndependent_iff]
    intro c hc ν
    have hP0 : (PEmpty.elim : PEmpty → F) ∈ cartesianSet A :=
      mem_cartesianSet_iff.mpr fun i ↦ i.elim
    have h0 := congrFun hc ⟨PEmpty.elim, hP0⟩
    simp only [Finset.sum_apply, Pi.smul_apply, cartesianEvalLinearMap_apply,
      eval_cartesianMonomial, Finset.univ_eq_empty, Finset.prod_empty, smul_eq_mul, mul_one] at h0
    rw [Finset.sum_eq_single ν] at h0
    · exact h0
    · intro μ _ hne
      exfalso
      apply hne
      ext i
      exact i.elim
    · intro hmem
      exact absurd (Finset.mem_univ ν) hmem
  · intro α _ ih instOpt A _
    let _ : DecidableEq α := Classical.decEq α
    let _ : DecidableEq F := Classical.decEq F
    obtain rfl := Subsingleton.elim instOpt (@Option.instDecidableEq α ‹DecidableEq α›)
    let A' : α → Set F := fun a ↦ A (some a)
    rw [Fintype.linearIndependent_iff]
    intro c hc ν
    have hcoeff_zero : ∀ k (hk : k ∈ Finset.range (Fintype.card (A none)))
        μ (hμ : μ ∈ cartesianReducedExponents A'),
          c ⟨optionCons k μ, optionCons_mem_cartesianReducedExponents
            (Finset.mem_range.mp hk) hμ⟩ = 0 := by
      intro k hk
      have hsum_fn :
          (∑ μ : cartesianReducedExponents A',
              c ⟨optionCons k μ.val, optionCons_mem_cartesianReducedExponents
                (Finset.mem_range.mp hk) μ.property⟩ •
              cartesianEvalLinearMap A' (cartesianMonomial F μ.val)) = 0 := by
        ext P'
        let p : Polynomial F :=
          ∑ j ∈ (Finset.range (Fintype.card (A none))).attach,
            Polynomial.C (∑ μ : cartesianReducedExponents A',
              c ⟨optionCons j.val μ.val, optionCons_mem_cartesianReducedExponents
                (Finset.mem_range.mp j.property) μ.property⟩ *
              ∏ a : α, P'.val a ^ μ.val a) * Polynomial.X ^ j.val
        have hp_eval : ∀ x : ↥(A none), p.eval x.val = 0 := by
          intro x
          have h0 := congrFun hc
            ⟨optionCons x.val P'.val, optionCons_mem_cartesianSet x.property⟩
          simp only [Finset.sum_apply, Pi.smul_apply, cartesianEvalLinearMap_apply,
            eval_cartesianMonomial, smul_eq_mul] at h0
          have hsplit :
              (∑ η : cartesianReducedExponents A,
                c η * ∏ i : Option α, (optionCons x.val P'.val i) ^ η.val i) =
              p.eval x.val := by
            change _ = Polynomial.evalRingHom x.val p
            dsimp only [p]
            rw [map_sum]
            simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
              Polynomial.eval_X, Finset.sum_mul, Finset.attach_eq_univ]
            have hrhs :
                (∑ j : {j : ℕ // j ∈ Finset.range (Fintype.card (A none))},
                  ∑ μ : cartesianReducedExponents A',
                    (c ⟨optionCons j.val μ.val, optionCons_mem_cartesianReducedExponents
                      (Finset.mem_range.mp j.property) μ.property⟩ * ∏ a : α, P'.val a ^ μ.val a) *
                      x.val ^ j.val) =
                ∑ jm : {j : ℕ // j ∈ Finset.range (Fintype.card (A none))} ×
                    cartesianReducedExponents A',
                  (c ⟨optionCons jm.1.val jm.2.val, optionCons_mem_cartesianReducedExponents
                    (Finset.mem_range.mp jm.1.property) jm.2.property⟩ * ∏ a : α, P'.val a ^
                        jm.2.val a) *
                    x.val ^ jm.1.val :=
              (Fintype.sum_prod_type fun jm :
                  {j : ℕ // j ∈ Finset.range (Fintype.card (A none))} ×
                    cartesianReducedExponents A' ↦
                (c ⟨optionCons jm.1.val jm.2.val, optionCons_mem_cartesianReducedExponents
                  (Finset.mem_range.mp jm.1.property) jm.2.property⟩ * ∏ a : α, P'.val a ^
                      jm.2.val a) *
                  x.val ^ jm.1.val).symm
            rw [hrhs]
            let eJM : {j : ℕ // j ∈ Finset.range (Fintype.card (A none))} ×
                cartesianReducedExponents A' ≃ cartesianReducedExponents A :=
              { toFun := fun jm ↦ ⟨optionCons jm.1.val jm.2.val,
                  optionCons_mem_cartesianReducedExponents
                      (Finset.mem_range.mp jm.1.property) jm.2.property⟩
                invFun := fun η ↦
                  (⟨η.val none,
                      Finset.mem_range.mpr (mem_cartesianReducedExponents_iff.mp η.property none)⟩,
                   ⟨fun a ↦ η.val (some a), mem_cartesianReducedExponents_iff.mpr fun a ↦
                     mem_cartesianReducedExponents_iff.mp η.property (some a)⟩)
                left_inv := fun ⟨⟨j, hj⟩, ⟨μ, hμ⟩⟩ ↦ by rfl
                right_inv := fun η ↦ by ext i; cases i <;> rfl }
            refine (Fintype.sum_equiv eJM _ _ fun jm ↦ ?_).symm
            simp only [eJM, Equiv.coe_fn_mk, Fintype.prod_option, optionCons_none,
              optionCons_some]
            ring
          rw [← hsplit]
          exact h0
        have hp0 : p = 0 := by
          by_contra hpne
          have hdeg : p.natDegree < Fintype.card (A none) := by
            refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
            rw [Finset.fold_max_lt]
            refine ⟨Nat.pos_of_ne_zero fun hcard0 ↦ by
              rw [hcard0, Finset.range_zero] at hk
              exact Finset.notMem_empty k hk, fun j _ ↦ ?_⟩
            exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt
                (Finset.mem_range.mp j.property)
          have hsub : Finset.image (Subtype.val : ↥(A none) → F) Finset.univ ⊆
              p.roots.toFinset := by
            intro a ha
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot.def]
            exact hp_eval x
          have hcard_le : Fintype.card (A none) ≤ p.natDegree := by
            calc Fintype.card (A none)
              _ = (Finset.image (Subtype.val : ↥(A none) → F) Finset.univ).card := by
                rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
              _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
              _ ≤ p.natDegree := Polynomial.card_roots' p
          omega
        have hcoeff := congrArg (Polynomial.lcoeff F k) hp0
        dsimp only [p] at hcoeff
        rw [map_sum, map_zero] at hcoeff
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
        rw [Finset.sum_eq_single ⟨k, hk⟩] at hcoeff
        · simpa using hcoeff
        · intro j _ hjk
          have hne_val : j.val ≠ k := fun h ↦ hjk (Subtype.ext h)
          simp [Ne.symm hne_val]
        · intro hmem
          exact absurd (Finset.mem_attach _ ⟨k, hk⟩) hmem
      have hli' := Fintype.linearIndependent_iff.mp (ih A') _ hsum_fn
      exact fun μ hμ ↦ hli' ⟨μ, hμ⟩
    have hν0 : ν.val none ∈ Finset.range (Fintype.card (A none)) :=
      Finset.mem_range.mpr (mem_cartesianReducedExponents_iff.mp ν.property none)
    have hν' : (fun a ↦ ν.val (some a)) ∈ cartesianReducedExponents A' :=
      mem_cartesianReducedExponents_iff.mpr fun a ↦
        mem_cartesianReducedExponents_iff.mp ν.property (some a)
    have heq : (⟨optionCons (ν.val none) (fun a ↦ ν.val (some a)),
        optionCons_mem_cartesianReducedExponents (Finset.mem_range.mp hν0) hν'⟩ :
        cartesianReducedExponents A) = ν := by
      ext i
      cases i <;> rfl
    rw [← heq]
    exact hcoeff_zero (ν.val none) hν0 (fun a ↦ ν.val (some a)) hν'

/-- For any subset $L \subseteq \mathrm{cartesianReducedExponents}\, A$, the evaluated monomials
`{cartesianEvalLinearMap A (cartesianMonomial F ν) | ν ∈ L}` are $F$-linearly independent. -/
theorem linearIndependent_cartesianMonomialEval_of_subset {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (A : ι → Set F) [∀ i, Fintype (A i)] {L : Set (ι → ℕ)}
    (hL : L ⊆ cartesianReducedExponents A) :
    LinearIndependent F (fun ν : L ↦ cartesianEvalLinearMap A (cartesianMonomial F ν.val)) :=
  (linearIndependent_cartesianMonomialEval A).comp
    (fun ν : L ↦ (⟨ν.val, hL ν.property⟩ : cartesianReducedExponents A))
    fun _ _ h ↦ by simpa [Subtype.ext_iff] using h

/-- The canonical monomial $F$-basis of `cartesianCode A L` whenever
$L \subseteq \mathrm{cartesianReducedExponents}\, A$. -/
def cartesianCodeBasis {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] {L : Set (ι → ℕ)} (hL : L ⊆ cartesianReducedExponents A) :
    Module.Basis L F (cartesianCode A L) :=
  (Module.Basis.span (linearIndependent_cartesianMonomialEval_of_subset A hL)).map
    (LinearEquiv.ofEq _ _ (by rw [cartesianCode_def, Set.image_eq_range]))

@[simp]
theorem coe_cartesianCodeBasis_apply {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] {L : Set (ι → ℕ)}
    (hL : L ⊆ cartesianReducedExponents A) (ν : L) :
    (cartesianCodeBasis A hL ν : ↥(cartesianSet A) → F) =
      cartesianEvalLinearMap A (cartesianMonomial F ν.val) := by
  simp [cartesianCodeBasis]

/-- When $L \subseteq \mathrm{cartesianReducedExponents}\, A$ carries a `Fintype` instance,
`cartesianCode A L` has exact $F$-dimension `Fintype.card L`. -/
theorem finrank_cartesianCode_eq_card {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] {L : Set (ι → ℕ)} [Fintype L]
    (hL : L ⊆ cartesianReducedExponents A) :
    Module.finrank F (cartesianCode A L) = Fintype.card L := by
  rw [Module.finrank_eq_card_basis (cartesianCodeBasis A hL)]

/-- **Exact dimension of a monomial Cartesian code**: over any field $F$, for any finite index
set $\iota$, finite subsets $A : \iota \to \mathrm{Set}\, F$, and reduced exponent set
$L \subseteq \mathrm{cartesianReducedExponents}\, A$, we have
$\dim_F C_A(L) = \lvert L\rvert$ (`L.ncard`). -/
theorem finrank_cartesianCode {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] {L : Set (ι → ℕ)}
    (hL : L ⊆ cartesianReducedExponents A) :
    Module.finrank F (cartesianCode A L) = L.ncard := by
  have hL_fin : L.Finite := (cartesianReducedExponents A).finite_toSet.subset hL
  have : Finite L := hL_fin.to_subtype
  let _ : Fintype L := Fintype.ofFinite L
  rw [finrank_cartesianCode_eq_card A hL, Set.ncard_eq_toFinset_card _ hL_fin,
    Set.Finite.card_toFinset]

/-- Evaluating all $A$-reduced monomials spans the entire function space
`↥(cartesianSet A) → F`. -/
theorem cartesianCode_reducedExponents_eq_top {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] :
    cartesianCode A (cartesianReducedExponents A) = ⊤ := by
  classical
  let _ : Fintype ↥(cartesianSet A) := Fintype.ofEquiv _ (cartesianSetEquivPi A).symm
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_cartesianCode A Subset.rfl, Set.ncard_coe_finset,
    card_cartesianReducedExponents, Module.finrank_fintype_fun_eq_card, card_cartesianSet]

end LinearIndependenceAndDimension

/-! ### 5. Reduced evaluation isomorphism and canonical remainder operator -/

section ReducedEvaluationAndReduction

/-- Over a field $F$, restricting `cartesianEvalLinearMap A` to the reduced monomial span
`cartesianSpanOfExponents F (cartesianReducedExponents A)` yields an $F$-linear isomorphism onto
`↥(cartesianSet A) → F`. -/
def cartesianReducedEvalEquiv {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] :
    cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ)) ≃ₗ[F]
      (↥(cartesianSet A) → F) := by
  classical
  let _ : Fintype ↥(cartesianSet A) := Fintype.ofEquiv _ (cartesianSetEquivPi A).symm
  have : Module.Finite F
      (cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ))) :=
    Module.Finite.of_basis (cartesianSpanOfExponentsBasis F _)
  have hsurj : Function.Surjective
      ((cartesianEvalLinearMap A).domRestrict
        (cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ)))) := by
    rw [← LinearMap.range_eq_top, ← cartesianCode_eq_range_domRestrict]
    exact cartesianCode_reducedExponents_eq_top A
  have hfinrank :
      Module.finrank F (cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ))) =
        Module.finrank F (↥(cartesianSet A) → F) := by
    rw [finrank_cartesianSpanOfExponents F (cartesianReducedExponents A).finite_toSet,
      Set.ncard_coe_finset, card_cartesianReducedExponents, Module.finrank_fintype_fun_eq_card,
      card_cartesianSet]
  exact LinearEquiv.ofBijective
    ((cartesianEvalLinearMap A).domRestrict
      (cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ))))
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hsurj, hsurj⟩

@[simp, grind =]
theorem cartesianReducedEvalEquiv_apply {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)]
    (f : cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ)))
    (P : ↥(cartesianSet A)) :
    cartesianReducedEvalEquiv A f P = MvPolynomial.eval P.val f.val :=
  (rfl)

/-- For any reduced exponent set $L \subseteq \mathrm{cartesianReducedExponents}\, A$, polynomial
evaluation yields an $F$-linear encoding isomorphism
`cartesianSpanOfExponents F L ≃ₗ[F] cartesianCode A L`. -/
def cartesianEvalEquiv {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] {L : Set (ι → ℕ)} (hL : L ⊆ cartesianReducedExponents A) :
    cartesianSpanOfExponents F L ≃ₗ[F] cartesianCode A L :=
  LinearEquiv.ofBijective
    (((cartesianEvalLinearMap A).domRestrict (cartesianSpanOfExponents F L)).codRestrict
      (cartesianCode A L) fun f ↦ by
      rw [cartesianCode_eq_map_cartesianSpanOfExponents]
      exact Submodule.mem_map_of_mem f.property)
    ⟨fun f g hfg ↦ by
      have hsub : cartesianSpanOfExponents F L ≤
          cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ)) :=
        cartesianSpanOfExponents_mono F hL
      have heq : cartesianReducedEvalEquiv A ⟨f.val, hsub f.property⟩ =
          cartesianReducedEvalEquiv A ⟨g.val, hsub g.property⟩ := by
        ext P
        exact congrFun (congrArg Subtype.val hfg) P
      have hval : (⟨f.val, hsub f.property⟩ :
          cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ))).val = g.val :=
        congrArg Subtype.val ((cartesianReducedEvalEquiv A).injective heq)
      exact Subtype.ext hval,
    fun ⟨c, hc⟩ ↦ by
      rw [cartesianCode_eq_map_cartesianSpanOfExponents, Submodule.mem_map] at hc
      obtain ⟨f, hf, rfl⟩ := hc
      exact ⟨⟨f, hf⟩, Subtype.ext rfl⟩⟩

@[simp, grind =]
theorem cartesianEvalEquiv_apply {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] {L : Set (ι → ℕ)}
    (hL : L ⊆ cartesianReducedExponents A)
    (f : cartesianSpanOfExponents F L) (P : ↥(cartesianSet A)) :
    (cartesianEvalEquiv A hL f : ↥(cartesianSet A) → F) P = MvPolynomial.eval P.val f.val :=
  (rfl)

/-- The **canonical reduced remainder operator**
`cartesianReduce A : MvPolynomial ι F →ₗ[F] MvPolynomial ι F`, which sends any multivariate
polynomial $f$ to the unique polynomial in
`cartesianSpanOfExponents F (cartesianReducedExponents A)` having the same evaluation on
`cartesianSet A`. -/
def cartesianReduce {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] : MvPolynomial ι F →ₗ[F] MvPolynomial ι F :=
  (cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ))).subtype.comp
    ((cartesianReducedEvalEquiv A).symm.toLinearMap.comp (cartesianEvalLinearMap A))

/-- Definitional composition formula for `CodingTheory.cartesianReduce`. -/
theorem cartesianReduce_def {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] :
    cartesianReduce A =
      (cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ))).subtype.comp
        ((cartesianReducedEvalEquiv A).symm.toLinearMap.comp (cartesianEvalLinearMap A)) :=
  (rfl)

/-- Every reduced remainder `cartesianReduce A f` lies in the $A$-reduced monomial span
`cartesianSpanOfExponents F (cartesianReducedExponents A)`. -/
theorem cartesianReduce_mem {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] (f : MvPolynomial ι F) :
    cartesianReduce A f ∈
      cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ)) :=
  ((cartesianReducedEvalEquiv A).symm (cartesianEvalLinearMap A f)).property

/-- Reducing a polynomial preserves its evaluation on `cartesianSet A`. -/
@[simp]
theorem cartesianEvalLinearMap_cartesianReduce {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] (f : MvPolynomial ι F) :
    cartesianEvalLinearMap A (cartesianReduce A f) = cartesianEvalLinearMap A f := by
  change cartesianReducedEvalEquiv A
      ((cartesianReducedEvalEquiv A).symm (cartesianEvalLinearMap A f)) =
    cartesianEvalLinearMap A f
  exact (cartesianReducedEvalEquiv A).apply_symm_apply (cartesianEvalLinearMap A f)

/-- `cartesianReduce A` fixes every polynomial already lying in the $A$-reduced monomial span. -/
theorem cartesianReduce_eq_self_of_mem {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] {f : MvPolynomial ι F}
    (hf : f ∈ cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ))) :
    cartesianReduce A f = f := by
  have heval : cartesianEvalLinearMap A f = cartesianReducedEvalEquiv A ⟨f, hf⟩ := rfl
  change (((cartesianReducedEvalEquiv A).symm (cartesianEvalLinearMap A f)).val) = f
  rw [heval, (cartesianReducedEvalEquiv A).symm_apply_apply ⟨f, hf⟩]

/-- `cartesianReduce A` is an idempotent $F$-linear projection:
`cartesianReduce A (cartesianReduce A f) = cartesianReduce A f`. -/
@[simp]
theorem cartesianReduce_idem {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (A : ι → Set F)
    [∀ i, Fintype (A i)] (f : MvPolynomial ι F) :
    cartesianReduce A (cartesianReduce A f) = cartesianReduce A f :=
  cartesianReduce_eq_self_of_mem A (cartesianReduce_mem A f)

/-- The kernel of `cartesianReduce A` coincides with the kernel of `cartesianEvalLinearMap A`. -/
@[simp]
theorem cartesianReduce_eq_zero_iff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : ι → Set F) [∀ i, Fintype (A i)] {f : MvPolynomial ι F} :
    cartesianReduce A f = 0 ↔ cartesianEvalLinearMap A f = 0 := by
  constructor
  · intro h
    rw [← cartesianEvalLinearMap_cartesianReduce A f, h, map_zero]
  · intro h
    change (((cartesianReducedEvalEquiv A).symm (cartesianEvalLinearMap A f)).val) = 0
    rw [h, map_zero, ZeroMemClass.coe_zero]

/-- **Code membership via canonical reduction**: for any reduced exponent set
$L \subseteq \mathrm{cartesianReducedExponents}\, A$ and any polynomial
$f \in F[X_i : i \in \iota]$, the evaluation of $f$ belongs to `cartesianCode A L` if and only if
its canonical remainder `cartesianReduce A f` lies in `cartesianSpanOfExponents F L`. -/
theorem eval_mem_cartesianCode_iff_cartesianReduce_mem {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (A : ι → Set F) [∀ i, Fintype (A i)] {L : Set (ι → ℕ)}
    (hL : L ⊆ cartesianReducedExponents A) (f : MvPolynomial ι F) :
    cartesianEvalLinearMap A f ∈ cartesianCode A L ↔
      cartesianReduce A f ∈ cartesianSpanOfExponents F L := by
  constructor
  · intro hf
    rw [cartesianCode_eq_map_cartesianSpanOfExponents, Submodule.mem_map] at hf
    obtain ⟨g, hgL, hgf⟩ := hf
    have hg_red : g ∈ cartesianSpanOfExponents F (cartesianReducedExponents A : Set (ι → ℕ)) :=
      cartesianSpanOfExponents_mono F hL hgL
    have heq_red : cartesianReduce A f = cartesianReduce A g := by
      change (((cartesianReducedEvalEquiv A).symm (cartesianEvalLinearMap A f)).val) =
        (((cartesianReducedEvalEquiv A).symm (cartesianEvalLinearMap A g)).val)
      rw [hgf]
    rw [heq_red, cartesianReduce_eq_self_of_mem A hg_red]
    exact hgL
  · intro hred
    rw [← cartesianEvalLinearMap_cartesianReduce A f,
      cartesianCode_eq_map_cartesianSpanOfExponents]
    exact Submodule.mem_map_of_mem hred

end ReducedEvaluationAndReduction

/-! ### 6. Permutation automorphisms of monomial Cartesian codes -/

section PermutationAutomorphisms

/-- Any coordinate permutation $\pi : \mathrm{cartesianSet}\, A \simeq \mathrm{cartesianSet}\, A$
that maps `cartesianCode A L` into itself via $c \mapsto c \circ \pi$ defines an element
`LinearEquiv.funCongrLeft F F π` of `TauCeti.permutationAut (cartesianCode A L)`. -/
theorem funCongrLeft_mem_permutationAut_cartesianCode {F ι : Type*} [Field F] [Fintype ι]
    (A : ι → Set F) [Finite ↥(cartesianSet A)] (L : Set (ι → ℕ))
    (π : ↥(cartesianSet A) ≃ ↥(cartesianSet A))
    (hπ : ∀ c ∈ cartesianCode A L, LinearEquiv.funCongrLeft F F π c ∈ cartesianCode A L) :
    LinearEquiv.funCongrLeft F F π ∈ TauCeti.permutationAut (cartesianCode A L) := by
  let _ : Fintype ↥(cartesianSet A) := Fintype.ofFinite _
  refine mem_permutationAut.mpr ⟨funCongrLeft_mem_permutationGroup π.symm, ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.mpr hπ) ?_
  exact LinearEquiv.finrank_map_eq
    (LinearEquiv.funCongrLeft F F π) (cartesianCode A L)

/-- Characterization of when a coordinate permutation of `cartesianSet A` induces a permutation
automorphism $c \mapsto c \circ \pi$ of `cartesianCode A L`. -/
theorem funCongrLeft_mem_permutationAut_cartesianCode_iff {F ι : Type*} [Field F] [Fintype ι]
    (A : ι → Set F) [Finite ↥(cartesianSet A)] (L : Set (ι → ℕ))
    (π : ↥(cartesianSet A) ≃ ↥(cartesianSet A)) :
    LinearEquiv.funCongrLeft F F π ∈ TauCeti.permutationAut (cartesianCode A L) ↔
      ∀ c ∈ cartesianCode A L, LinearEquiv.funCongrLeft F F π c ∈ cartesianCode A L := by
  refine ⟨fun h c hc ↦ apply_mem_of_mem_permutationAut h hc,
    funCongrLeft_mem_permutationAut_cartesianCode A L π⟩

end PermutationAutomorphisms

/-! ### 7. Concrete 2-variable affine Cartesian code witness over `ZMod 5` -/

section ConcreteWitness

local instance instFactPrimeFiveCartesian : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Sample 2-coordinate subset family over $\mathbb{F}_5$ given by $A_0 = \{0, 1, 2\}$ and
$A_1 = \{0, 1\}$. -/
def sampleCartesianFactors : Fin 2 → Set (ZMod 5)
  | 0 => ({0, 1, 2} : Finset (ZMod 5))
  | 1 => ({0, 1} : Finset (ZMod 5))

private instance instFintypeSampleCartesianFactors :
    ∀ i : Fin 2, Fintype ↥(sampleCartesianFactors i)
  | 0 => Finset.fintypeCoeSort _
  | 1 => Finset.fintypeCoeSort _

/-- Sample divisibility-closed exponent set $\{(0, 0), (1, 0), (0, 1)\} \subseteq \mathbb{N}^2$. -/
def sampleCartesianExponents : Finset (Fin 2 → ℕ) :=
  {![0, 0], ![1, 0], ![0, 1]}

private lemma sampleCartesianExponents_subset :
    (sampleCartesianExponents : Set (Fin 2 → ℕ)) ⊆
      cartesianReducedExponents sampleCartesianFactors := by
  intro ν hν
  simp only [sampleCartesianExponents, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hν
  rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
  intro i
  fin_cases i <;> rcases hν with rfl | rfl | rfl <;> decide

/-- Non-vacuity witness: a 2-variable affine Cartesian code over $\mathbb{F}_5$ on
$A_0 = \{0, 1, 2\}$ and $A_1 = \{0, 1\}$ with exponent set $\{(0, 0), (1, 0), (0, 1)\}$ has
dimension $3$. -/
theorem finrank_cartesianCode_zmod_five_example :
    Module.finrank (ZMod 5)
      (cartesianCode sampleCartesianFactors (sampleCartesianExponents : Set (Fin 2 → ℕ))) = 3 := by
  rw [finrank_cartesianCode_eq_card sampleCartesianFactors sampleCartesianExponents_subset]
  decide

/-- The concrete 2-variable affine Cartesian code over $\mathbb{F}_5$ is nontrivial. -/
theorem nontrivial_cartesianCode_zmod_five_example :
    Nontrivial
      (cartesianCode sampleCartesianFactors (sampleCartesianExponents : Set (Fin 2 → ℕ))) := by
  refine Module.nontrivial_of_finrank_pos (R := ZMod 5) ?_
  rw [finrank_cartesianCode_zmod_five_example]
  omega

end ConcreteWitness

end CodingTheory
