module

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Order.RelSeries
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generalized Reed–Muller Codes, Reduced Polynomials, and Homogeneous Quotients

This module develops generalized $q$-ary Reed–Muller codes $\mathcal{R}_q(r, n)$ over a finite
field $F$ ($q = \lvert F\rvert$), reduced multivariate polynomials in $n$ variables, polynomial
evaluation (`TauCeti.reducedMvPolyEvalEquiv` and `TauCeti.ker_evalFuncLinearMap_eq_fieldIdeal`),
monomial bases, and homogeneous Reed–Muller quotients
$H_q(r, n) = \mathcal{R}_q(r, n) / \mathcal{R}_q(r - 1, n)$, together with concrete $\mathbb{F}_2$
dimension and `[Nontrivial]` witnesses.

## Main declarations

* `TauCeti.reducedExponents`, `TauCeti.reducedExponents_def`, `TauCeti.mem_reducedExponents_iff`,
  `TauCeti.card_reducedExponents`, `TauCeti.reducedExponentsOfSum`,
  `TauCeti.reducedExponentsOfSum_def`, `TauCeti.mem_reducedExponentsOfSum_iff`,
  `TauCeti.exists_mem_reducedExponentsOfSum`,
  `TauCeti.reducedExponentsOfSum_eq_boundedWeakCompositions`, `TauCeti.complementExponent`,
  `TauCeti.complementExponent_def`, `TauCeti.complementExponent_apply`,
  `TauCeti.complementExponent_mem_reducedExponents`,
  `TauCeti.complementExponent_complementExponent`,
  `TauCeti.complementExponent_mem_reducedExponentsOfSum`.
* `TauCeti.monomialFun`, `TauCeti.monomialFun_def`, `TauCeti.monomialFun_apply`,
  `TauCeti.monomialFun_zero`, `TauCeti.monomialFun_add`.
* `TauCeti.evalFuncLinearMap`, `TauCeti.evalFuncLinearMap_def`,
  `TauCeti.evalFuncLinearMap_apply`, `TauCeti.evalFuncLinearMap_monomial_one`,
  `TauCeti.reducedMvPolySubmodule`, `TauCeti.reducedMvPolySubmodule_def`,
  `TauCeti.mem_reducedMvPolySubmodule_iff`, `TauCeti.mem_reducedMvPolySubmodule_iff_degreeOf_lt`,
  `TauCeti.reducedMvPolyBasis`, `TauCeti.coe_reducedMvPolyBasis_apply`,
  `TauCeti.instFiniteReducedMvPolySubmodule`, `TauCeti.finrank_reducedMvPolySubmodule`,
  `TauCeti.surjective_evalFuncLinearMap_domRestrict`, `TauCeti.reducedMvPolyEvalEquiv`,
  `TauCeti.reducedMvPolyEvalEquiv_apply`, `TauCeti.eval_reducedMvPolyEvalEquiv_symm`,
  `TauCeti.ker_evalFuncLinearMap_eq_fieldIdeal`, `TauCeti.ker_evalFuncLinearMap`,
  `TauCeti.monomialFunBasis`, `TauCeti.monomialFunBasis_apply`.
* `TauCeti.reducedExponentsLE`, `TauCeti.reducedExponentsLE_def`,
  `TauCeti.mem_reducedExponentsLE_iff`, `TauCeti.reedMullerCode`, `TauCeti.reedMullerCode_def`,
  `TauCeti.reedMullerCode_of_neg`, `TauCeti.reedMullerCode_neg_one`,
  `TauCeti.reedMullerCode_mono`, `TauCeti.reedMullerCode_lt_succ`,
  `TauCeti.reedMullerCodeLTSeries`, `TauCeti.reedMullerCodeLTSeries_length`,
  `TauCeti.reedMullerCodeLTSeries_apply`, `TauCeti.reedMullerCodeLTSeries_head`,
  `TauCeti.reedMullerCodeLTSeries_last`, `TauCeti.monomialFun_mem_reedMullerCode`,
  `TauCeti.reedMullerCode_eq_top_of_le`,
  `TauCeti.monomialFun_mem_reedMullerCode_pred_of_ge_card`,
  `TauCeti.monomialFun_mem_reedMullerCode_of_sum_le`,
  `TauCeti.eval_mem_reedMullerCode_of_totalDegree_le`, `TauCeti.reedMullerCodeBasis`,
  `TauCeti.coe_reedMullerCodeBasis_apply`, `TauCeti.finrank_reedMullerCode`.
* `TauCeti.reedMullerQuotient`, `TauCeti.mem_reducedExponentsLE_of_mem_ofSum`,
  `TauCeti.reedMullerQuotientMonomial`, `TauCeti.reedMullerQuotientMonomial_def`,
  `TauCeti.reedMullerQuotientBasis`, `TauCeti.reedMullerQuotientBasis_apply`,
  `TauCeti.instFiniteReedMullerQuotient`, `TauCeti.finrank_reedMullerQuotient`,
  `TauCeti.reedMullerQuotientDualBasis`, `TauCeti.reedMullerQuotientDualBasis_apply`,
  `TauCeti.finrank_reedMullerCode_zmod_two_one_two`,
  `TauCeti.nontrivial_reedMullerCode_zmod_two_one_two`.

## References

* Xiang-dong Hou, *Some Algebraic Questions about the Reed-Muller Code*, arXiv:2209.00169 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MvPolynomial Submodule
open scoped BigOperators

namespace TauCeti

/-! ### 1. Reduced exponents and monomial functions -/

section ExponentsAndMonomials

/-- The finite set of $q$-reduced exponent tuples $i \in \mathbb{N}^n$ satisfying $i_j < q$ for
every coordinate $j \in \mathrm{Fin}\, n$. -/
def reducedExponents (q n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.range q

/-- Explicit `Fintype.piFinset` formula for `TauCeti.reducedExponents`. -/
theorem reducedExponents_def (q n : ℕ) :
    reducedExponents q n = Fintype.piFinset fun _ : Fin n ↦ Finset.range q :=
  (rfl)

@[simp, grind =]
theorem mem_reducedExponents_iff {q n : ℕ} {i : Fin n → ℕ} :
    i ∈ reducedExponents q n ↔ ∀ j, i j < q := by
  simp [reducedExponents]

/-- The number of $q$-reduced exponent tuples in $n$ variables is $q^n$. -/
@[simp]
theorem card_reducedExponents (q n : ℕ) :
    #(reducedExponents q n) = q ^ n := by
  simp [reducedExponents]

/-- The finite set of $q$-reduced exponent tuples $i \in \mathbb{N}^n$ of total degree
$\sum_j i_j = r$. -/
def reducedExponentsOfSum (q n r : ℕ) : Finset (Fin n → ℕ) :=
  (reducedExponents q n).filter fun i ↦ ∑ j, i j = r

/-- Explicit filter formula for `TauCeti.reducedExponentsOfSum`. -/
theorem reducedExponentsOfSum_def (q n r : ℕ) :
    reducedExponentsOfSum q n r = (reducedExponents q n).filter fun i ↦ ∑ j, i j = r :=
  (rfl)

@[simp, grind =]
theorem mem_reducedExponentsOfSum_iff {q n r : ℕ} {i : Fin n → ℕ} :
    i ∈ reducedExponentsOfSum q n r ↔ (∀ j, i j < q) ∧ ∑ j, i j = r := by
  simp [reducedExponentsOfSum]

/-- When `1 ≤ q` and `r ≤ n * (q - 1)`, there exists a $q$-reduced exponent tuple of total sum
`r`. -/
theorem exists_mem_reducedExponentsOfSum {q n r : ℕ} (hq : 1 ≤ q) (hr : r ≤ n * (q - 1)) :
    ∃ i : Fin n → ℕ, i ∈ reducedExponentsOfSum q n r := by
  induction n generalizing r with
  | zero =>
    refine ⟨Fin.elim0, mem_reducedExponentsOfSum_iff.mpr ⟨fun j ↦ j.elim0, ?_⟩⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ n ih =>
    let k := min r (q - 1)
    have hk_lt : k < q := by omega
    have hrem : r - k ≤ n * (q - 1) := by
      have hmul : (n + 1) * (q - 1) = (q - 1) + n * (q - 1) := by ring
      omega
    obtain ⟨i', hi'⟩ := ih hrem
    rcases mem_reducedExponentsOfSum_iff.mp hi' with ⟨hi'_lt, hi'_sum⟩
    refine ⟨Fin.cons k i', mem_reducedExponentsOfSum_iff.mpr ⟨?_, ?_⟩⟩
    · exact Fin.cases hk_lt hi'_lt
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hi'_sum]
      omega

/-- When $1 \le q$, $q$-reduced exponent tuples of total sum $r$ coincide with capacity-bounded weak
compositions of $r$ under constant capacity $q - 1$. -/
theorem reducedExponentsOfSum_eq_boundedWeakCompositions {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    reducedExponentsOfSum q n r =
      Combinatorics.boundedWeakCompositions (fun _ : Fin n ↦ q - 1) r := by
  ext i
  simp only [mem_reducedExponentsOfSum_iff, Combinatorics.mem_boundedWeakCompositions_iff]
  refine and_congr_left' (forall_congr' fun j ↦ ?_)
  omega

/-- Coordinatewise $(q - 1)$-complement $j \mapsto q - 1 - i_j$ of an exponent tuple
$i : \mathrm{Fin}\, n \to \mathbb{N}$. -/
def complementExponent (q : ℕ) {n : ℕ} (i : Fin n → ℕ) : Fin n → ℕ :=
  fun j ↦ q - 1 - i j

/-- Definitional formula for `TauCeti.complementExponent`. -/
theorem complementExponent_def (q : ℕ) {n : ℕ} (i : Fin n → ℕ) :
    complementExponent q i = fun j ↦ q - 1 - i j :=
  (rfl)

@[simp, grind =]
theorem complementExponent_apply (q : ℕ) {n : ℕ} (i : Fin n → ℕ) (j : Fin n) :
    complementExponent q i j = q - 1 - i j :=
  (rfl)

/-- For $1 \le q$, the $(q - 1)$-complement of any tuple lies in `reducedExponents q n`. -/
theorem complementExponent_mem_reducedExponents {q n : ℕ} (hq : 1 ≤ q) (i : Fin n → ℕ) :
    complementExponent q i ∈ reducedExponents q n := by
  rw [mem_reducedExponents_iff]
  intro j
  rw [complementExponent_apply]
  omega

/-- Taking `complementExponent q` twice is the identity on `reducedExponents q n`. -/
@[simp]
theorem complementExponent_complementExponent {q n : ℕ} {i : Fin n → ℕ}
    (hi : i ∈ reducedExponents q n) :
    complementExponent q (complementExponent q i) = i := by
  have hlt := mem_reducedExponents_iff.mp hi
  ext j
  have hj := hlt j
  simp only [complementExponent_apply]
  omega

/-- For $1 \le q$ and $r + r' = n(q - 1)$, `complementExponent q` maps
`reducedExponentsOfSum q n r` into `reducedExponentsOfSum q n r'`. -/
theorem complementExponent_mem_reducedExponentsOfSum {q n r r' : ℕ} (hq : 1 ≤ q)
    (hrr' : r + r' = n * (q - 1)) {i : Fin n → ℕ} (hi : i ∈ reducedExponentsOfSum q n r) :
    complementExponent q i ∈ reducedExponentsOfSum q n r' := by
  rcases mem_reducedExponentsOfSum_iff.mp hi with ⟨hlt, hsum⟩
  refine mem_reducedExponentsOfSum_iff.mpr
    ⟨mem_reducedExponents_iff.mp (complementExponent_mem_reducedExponents hq i), ?_⟩
  have hadd : (∑ j : Fin n, complementExponent q i j) + ∑ j : Fin n, i j = n * (q - 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        complementExponent q i j + i j = q - 1 := by
      intro j _
      have hj := hlt j
      rw [complementExponent_apply]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  omega

/-- The monomial function $x \mapsto \prod_{j = 0}^{n - 1} x_j^{i_j}$ on $F^n$ attached to an
exponent tuple $i : \mathrm{Fin}\, n \to \mathbb{N}$. Over a commutative semiring this coincides
with the unordered product $\prod_{j : \mathrm{Fin}\, n} x_j^{i_j}$. -/
def monomialFun (F : Type*) [Semiring F] {n : ℕ} (i : Fin n → ℕ) : (Fin n → F) → F :=
  fun x ↦ ((List.finRange n).map fun j ↦ x j ^ i j).prod

/-- Definitional formula for `TauCeti.monomialFun`. -/
theorem monomialFun_def (F : Type*) [Semiring F] {n : ℕ} (i : Fin n → ℕ) :
    monomialFun F i = fun x ↦ ((List.finRange n).map fun j ↦ x j ^ i j).prod :=
  (rfl)

/-- Over a commutative semiring, `monomialFun F i x` equals `∏ j : Fin n, x j ^ i j`. -/
@[simp, grind =]
theorem monomialFun_apply (F : Type*) [CommSemiring F] {n : ℕ} (i : Fin n → ℕ) (x : Fin n → F) :
    monomialFun F i x = ∏ j : Fin n, x j ^ i j := by
  rw [monomialFun, Fin.prod_univ_def]

/-- At the zero exponent tuple, `monomialFun F 0` is the constant function `1`. -/
@[simp]
theorem monomialFun_zero (F : Type*) [Semiring F] {n : ℕ} :
    monomialFun F (0 : Fin n → ℕ) = 1 := by
  ext x
  simp [monomialFun]

/-- Over a commutative semiring, `monomialFun` converts addition of exponent tuples into pointwise
multiplication of functions. -/
theorem monomialFun_add (F : Type*) [CommSemiring F] {n : ℕ} (i i' : Fin n → ℕ) :
    monomialFun F (i + i') = monomialFun F i * monomialFun F i' := by
  ext x
  simp [pow_add, Finset.prod_mul_distrib]

end ExponentsAndMonomials

/-! ### 2. Reduced multivariate polynomials and unique representation over a finite field -/

section ReducedMvPoly

/-- Multivariate polynomial evaluation packaged as an $F$-linear map
$\mathrm{MvPolynomial}\,(\mathrm{Fin}\, n)\, F \to_F ((\mathrm{Fin}\, n \to F) \to F)$. -/
def evalFuncLinearMap (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin n) F →ₗ[F] ((Fin n → F) → F) where
  toFun f x := MvPolynomial.eval x f
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp [MvPolynomial.smul_eval]

/-- Definitional formula for `TauCeti.evalFuncLinearMap`. -/
theorem evalFuncLinearMap_def (F : Type*) [CommSemiring F] (n : ℕ) :
    evalFuncLinearMap F n =
      { toFun := fun f x ↦ MvPolynomial.eval x f
        map_add' := fun f g ↦ by ext x; simp
        map_smul' := fun c f ↦ by ext x; simp [MvPolynomial.smul_eval] } :=
  (rfl)

@[simp, grind =]
theorem evalFuncLinearMap_apply (F : Type*) [CommSemiring F] (n : ℕ)
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) :
    evalFuncLinearMap F n f x = MvPolynomial.eval x f :=
  (rfl)

/-- Evaluating a monic multivariate monomial `MvPolynomial.monomial d 1` gives `monomialFun F d`. -/
theorem evalFuncLinearMap_monomial_one (F : Type*) [CommSemiring F] {n : ℕ}
    (d : Fin n →₀ ℕ) :
    evalFuncLinearMap F n (MvPolynomial.monomial d 1) = monomialFun F d := by
  ext x
  rw [evalFuncLinearMap_apply, MvPolynomial.eval_monomial, one_mul, monomialFun_apply]
  exact Finsupp.prod_fintype d (fun j e ↦ x j ^ e) (fun _ ↦ pow_zero _)

/-- The $F$-submodule of reduced multivariate polynomials in $n$ variables over a finite field $F$,
consisting of polynomials whose nonzero monomials have degree strictly less than $|F|$ in each
variable. -/
def reducedMvPolySubmodule (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Submodule F (MvPolynomial (Fin n) F) where
  carrier := {f | ∀ d ∈ f.support, ∀ j : Fin n, d j < Fintype.card F}
  zero_mem' := by simp
  add_mem' {f g} hf hg d hd j := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hdf | hdg
    · exact hf d hdf j
    · exact hg d hdg j
  smul_mem' c {f} hf d hd j := hf d (MvPolynomial.support_smul hd) j

/-- Definitional carrier formula for `TauCeti.reducedMvPolySubmodule`. -/
theorem reducedMvPolySubmodule_def (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (reducedMvPolySubmodule F n : Set (MvPolynomial (Fin n) F)) =
      {f | ∀ d ∈ f.support, ∀ j : Fin n, d j < Fintype.card F} :=
  (rfl)

@[simp, grind =]
theorem mem_reducedMvPolySubmodule_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} :
    f ∈ reducedMvPolySubmodule F n ↔ ∀ d ∈ f.support, ∀ j : Fin n, d j < Fintype.card F :=
  (Iff.rfl)

/-- Characterization of `reducedMvPolySubmodule F n` via coordinatewise `degreeOf`. -/
theorem mem_reducedMvPolySubmodule_iff_degreeOf_lt {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} :
    f ∈ reducedMvPolySubmodule F n ↔ ∀ j : Fin n, f.degreeOf j < Fintype.card F := by
  rw [mem_reducedMvPolySubmodule_iff]
  exact ⟨fun hf j ↦ (MvPolynomial.degreeOf_lt_iff Fintype.card_pos).mpr fun d hd ↦ hf d hd j,
    fun hf d hd j ↦ (MvPolynomial.degreeOf_lt_iff Fintype.card_pos).mp (hf j) d hd⟩

/-- Basis of `reducedMvPolySubmodule F n` consisting of reduced monic monomials
`MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.1) 1`. -/
def reducedMvPolyBasis (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Module.Basis {i // i ∈ reducedExponents (Fintype.card F) n} F (reducedMvPolySubmodule F n) :=
  Module.Basis.ofRepr
    { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun i ↦
        f.val.coeff (Finsupp.equivFunOnFinite.symm i.val)
      invFun := fun c ↦
        ⟨∑ i : {i // i ∈ reducedExponents (Fintype.card F) n},
            c i • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.val) (1 : F),
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ fun d hd j ↦ by
            have hd' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
            subst hd'; simpa using mem_reducedExponents_iff.mp i.property j⟩
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun r f ↦ by ext i; simp
      left_inv := fun f ↦ by
        ext d; classical
        simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
          MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        by_cases hd : ∀ j : Fin n, d j < Fintype.card F
        · let i₀ : {i // i ∈ reducedExponents (Fintype.card F) n} :=
            ⟨d, mem_reducedExponents_iff.mpr hd⟩
          rw [Fintype.sum_eq_single i₀]
          · have heq : Finsupp.equivFunOnFinite.symm i₀.val = d := by ext j; rfl
            simp [heq]
          · intro i hne
            have hne' : Finsupp.equivFunOnFinite.symm i.val ≠ d := fun h ↦
              hne (Subtype.ext (funext fun j ↦ DFunLike.congr_fun h j))
            simp [hne'.symm]
        · rw [MvPolynomial.notMem_support_iff.mp (fun hmem ↦ hd (f.property d hmem))]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne' : Finsupp.equivFunOnFinite.symm i.val ≠ d := fun h ↦
            hd fun j ↦ (DFunLike.congr_fun h j).symm ▸ mem_reducedExponents_iff.mp i.property j
          simp [hne'.symm]
      right_inv := fun c ↦ by
        ext i; classical
        change (∑ x : {i // i ∈ reducedExponents (Fintype.card F) n},
            c x • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm x.val) (1 : F)).coeff
              (Finsupp.equivFunOnFinite.symm i.val) = c i
        simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
          MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Fintype.sum_eq_single i]
        · simp
        · intro i' hne
          simp [hne.symm] }

@[simp]
theorem coe_reducedMvPolyBasis_apply (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (i : {i // i ∈ reducedExponents (Fintype.card F) n}) :
    ((reducedMvPolyBasis F n i : reducedMvPolySubmodule F n) : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.val) 1 := by
  classical
  change ∑ i' : {i // i ∈ reducedExponents (Fintype.card F) n},
      (Finsupp.single i (1 : F)) i' •
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i'.val) (1 : F) =
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.val) 1
  rw [Fintype.sum_eq_single i (fun i' hne ↦ by rw [Finsupp.single_eq_of_ne hne, zero_smul])]
  simp

/-- `reducedMvPolySubmodule F n` is finite-dimensional over $F$. -/
instance instFiniteReducedMvPolySubmodule (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Module.Finite F (reducedMvPolySubmodule F n) :=
  Module.Finite.of_basis (reducedMvPolyBasis F n)

/-- The dimension of `reducedMvPolySubmodule F n` over a finite field $F$ is $|F|^n$. -/
@[simp]
theorem finrank_reducedMvPolySubmodule (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Module.finrank F (reducedMvPolySubmodule F n) = Fintype.card F ^ n := by
  rw [Module.finrank_eq_card_basis (reducedMvPolyBasis F n), Fintype.card_coe,
    card_reducedExponents]

private lemma degreeOf_sub_le {R σ : Type*} [CommRing R] (k : σ) (p q : MvPolynomial σ R) :
    (p - q).degreeOf k ≤ max (p.degreeOf k) (q.degreeOf k) := by
  rw [MvPolynomial.degreeOf_le_iff]; intro d hd; classical
  rw [sub_eq_add_neg] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hp | hq
  · exact le_max_of_le_left ((MvPolynomial.degreeOf_le_iff.mp le_rfl) d hp)
  · exact le_max_of_le_right ((MvPolynomial.degreeOf_le_iff.mp le_rfl) d (by simpa using hq))

private lemma lagrangeIndicator_mem_reducedMvPolySubmodule {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (a : Fin n → F) :
    (∏ j : Fin n,
        (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1))) ∈
      reducedMvPolySubmodule F n := by
  rw [mem_reducedMvPolySubmodule_iff_degreeOf_lt]
  intro k
  have hfactor : ∀ j : Fin n,
      (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1)).degreeOf k ≤
        if j = k then Fintype.card F - 1 else 0 := by
    intro j
    have h1 := degreeOf_sub_le k (1 : MvPolynomial (Fin n) F)
      ((MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1))
    rw [MvPolynomial.degreeOf_one, zero_max] at h1
    have hpow :
        ((MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1)).degreeOf k ≤
          (Fintype.card F - 1) * (MvPolynomial.X j - MvPolynomial.C (a j)).degreeOf k := by
      rw [MvPolynomial.degreeOf_def, MvPolynomial.degreeOf_def]
      simpa [Multiset.count_nsmul] using Multiset.count_le_of_le k
        (MvPolynomial.degrees_pow_le
          (p := MvPolynomial.X j - MvPolynomial.C (a j)) (n := Fintype.card F - 1))
    have hlin : (MvPolynomial.X j - MvPolynomial.C (a j)).degreeOf k ≤
        (MvPolynomial.X j : MvPolynomial (Fin n) F).degreeOf k := by
      simpa [MvPolynomial.degreeOf_C] using
        degreeOf_sub_le k (MvPolynomial.X j : MvPolynomial (Fin n) F) (MvPolynomial.C (a j))
    refine (h1.trans hpow).trans ?_
    split_ifs with hjk
    · subst hjk
      have hX : (MvPolynomial.X j : MvPolynomial (Fin n) F).degreeOf j ≤ 1 :=
        (MvPolynomial.degreeOf_le_totalDegree _ _).trans (by simp)
      simpa using Nat.mul_le_mul_left (Fintype.card F - 1) (hlin.trans hX)
    · have hX0 : (MvPolynomial.X j : MvPolynomial (Fin n) F).degreeOf k = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_X]
        simp [Finsupp.single_eq_of_ne (Ne.symm hjk)]
      simp [Nat.eq_zero_of_le_zero (hlin.trans (by rw [hX0]))]
  have hprod :
      (∏ j : Fin n,
          (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1))).degreeOf k ≤
        ∑ j : Fin n,
          (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1)).degreeOf k := by
    rw [MvPolynomial.degreeOf_def]
    refine (Multiset.count_le_of_le k MvPolynomial.degrees_prod_le).trans ?_
    rw [Multiset.count_sum']
    exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ (MvPolynomial.degreeOf_def k _).symm)
  have hsum :
      (∑ j : Fin n,
          (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1)).degreeOf k) ≤
        Fintype.card F - 1 := by
    refine (Finset.sum_le_sum fun j _ ↦ hfactor j).trans ?_
    simp
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  exact (hprod.trans hsum).trans_lt (by omega)

private lemma eval_lagrangeIndicator {F : Type*} [Field F] [Fintype F] {n : ℕ}
    [DecidableEq F] (a x : Fin n → F) :
    MvPolynomial.eval x
      (∏ j : Fin n,
        (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1))) =
      if x = a then 1 else 0 := by
  rw [MvPolynomial.eval_prod]
  by_cases hxa : x = a
  · subst hxa
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [zero_pow (by omega), sub_zero]
  · rw [ite_eq_right hxa]
    have hex : ∃ j : Fin n, x j ≠ a j := by
      by_contra hall; push Not at hall; exact hxa (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [FiniteField.pow_card_sub_one_eq_one (x j₀ - a j₀) (sub_ne_zero.mpr hj₀), sub_self]

/-- Restricting `evalFuncLinearMap F n` to `reducedMvPolySubmodule F n` is surjective onto all
functions `(Fin n → F) → F`, proved via Lagrange indicator polynomials. -/
theorem surjective_evalFuncLinearMap_domRestrict (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Function.Surjective ((evalFuncLinearMap F n).domRestrict (reducedMvPolySubmodule F n)) := by
  classical
  intro g
  refine ⟨∑ a : Fin n → F, g a •
    ⟨∏ j : Fin n, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (Fintype.card F - 1)),
      lagrangeIndicator_mem_reducedMvPolySubmodule a⟩, ?_⟩
  ext x
  simp only [LinearMap.domRestrict_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    evalFuncLinearMap_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single x]
  · rw [eval_lagrangeIndicator, ite_eq_left rfl, mul_one]
  · intro a hne
    rw [eval_lagrangeIndicator, ite_eq_right (Ne.symm hne), mul_zero]

/-- Over a finite field $F$, restricting multivariate polynomial evaluation to
`reducedMvPolySubmodule F n` yields an $F$-linear equivalence onto the full function space
`(Fin n → F) → F`. -/
def reducedMvPolyEvalEquiv (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    reducedMvPolySubmodule F n ≃ₗ[F] ((Fin n → F) → F) :=
  LinearEquiv.ofBijective
    ((evalFuncLinearMap F n).domRestrict (reducedMvPolySubmodule F n))
    ⟨by
      have hfinrank : Module.finrank F (reducedMvPolySubmodule F n) =
          Module.finrank F ((Fin n → F) → F) := by
        rw [finrank_reducedMvPolySubmodule, Module.finrank_fintype_fun_eq_card, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr
        (surjective_evalFuncLinearMap_domRestrict F n),
      surjective_evalFuncLinearMap_domRestrict F n⟩

@[simp]
theorem reducedMvPolyEvalEquiv_apply (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (f : reducedMvPolySubmodule F n) (x : Fin n → F) :
    reducedMvPolyEvalEquiv F n f x = MvPolynomial.eval x f.val :=
  (rfl)

@[simp]
theorem eval_reducedMvPolyEvalEquiv_symm (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (g : (Fin n → F) → F) (x : Fin n → F) :
    MvPolynomial.eval x ((reducedMvPolyEvalEquiv F n).symm g).val = g x := by
  change reducedMvPolyEvalEquiv F n ((reducedMvPolyEvalEquiv F n).symm g) x = g x
  rw [LinearEquiv.apply_symm_apply]

private lemma exists_reduced_mod_fieldIdeal {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) :
    ∃ r ∈ reducedMvPolySubmodule F n,
      f - r ∈ Ideal.span
        (Set.range fun j : Fin n ↦ MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j) := by
  let I : Ideal (MvPolynomial (Fin n) F) :=
    Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j)
  have hpow : ∀ (j : Fin n) (e : ℕ), ∃ e' : ℕ, e' < Fintype.card F ∧
      (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ e -
        (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ e' ∈ I := by
    intro j e
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      by_cases hlt : e < Fintype.card F
      · exact ⟨e, hlt, by simp⟩
      · have hge : Fintype.card F ≤ e := le_of_not_gt hlt
        have hpos : 2 ≤ Fintype.card F := Fintype.one_lt_card
        obtain ⟨e', he', hrI⟩ := ih (e - Fintype.card F + 1) (by omega)
        have hgen :
            (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ Fintype.card F - MvPolynomial.X j ∈ I :=
          Ideal.subset_span ⟨j, rfl⟩
        have hdecomp :
            (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ e - MvPolynomial.X j ^ e' =
              MvPolynomial.X j ^ (e - Fintype.card F) *
                  (MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j) +
                (MvPolynomial.X j ^ (e - Fintype.card F + 1) - MvPolynomial.X j ^ e') := by
          conv_lhs => rw [← Nat.sub_add_cancel hge, pow_add]
          rw [pow_succ]; ring
        exact ⟨e', he', hdecomp ▸ Ideal.add_mem I (Ideal.mul_mem_left I _ hgen) hrI⟩
  have hprod : ∀ (d : Fin n → ℕ) (s : Finset (Fin n)), ∃ d' : Fin n → ℕ,
      (∀ k : Fin n, if k ∈ s then d' k < Fintype.card F else d' k = 0) ∧
      (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ d j) -
        (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ d' j) ∈ I := by
    intro d s
    induction s using Finset.cons_induction with
    | empty => exact ⟨fun _ ↦ 0, fun _ ↦ by simp, by simp⟩
    | cons j s hjs ih =>
      obtain ⟨e', he', heI⟩ := hpow j (d j)
      obtain ⟨d', hd', hdI⟩ := ih
      refine ⟨Function.update d' j e', fun k ↦ ?_, ?_⟩
      · by_cases hkj : k = j
        · subst hkj; simpa using he'
        · simp [hkj, hd' k]
      · rw [Finset.prod_cons, Finset.prod_cons, Function.update_self]
        have hprod_eq :
            (∏ x ∈ s, (MvPolynomial.X x : MvPolynomial (Fin n) F) ^ Function.update d' j e' x) =
              ∏ x ∈ s, MvPolynomial.X x ^ d' x :=
          Finset.prod_congr rfl fun x hx ↦ by
            have hxj : x ≠ j := fun h ↦ hjs (h ▸ hx)
            rw [Function.update_of_ne hxj]
        rw [hprod_eq]
        have hdiff :
            (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ d j *
                  (∏ x ∈ s, MvPolynomial.X x ^ d x) -
                MvPolynomial.X j ^ e' * (∏ x ∈ s, MvPolynomial.X x ^ d' x) =
              (MvPolynomial.X j ^ d j - MvPolynomial.X j ^ e') *
                  (∏ x ∈ s, MvPolynomial.X x ^ d x) +
                MvPolynomial.X j ^ e' *
                  ((∏ x ∈ s, MvPolynomial.X x ^ d x) - (∏ x ∈ s, MvPolynomial.X x ^ d' x)) := by
          ring
        exact hdiff ▸ Ideal.add_mem I (Ideal.mul_mem_right _ I heI) (Ideal.mul_mem_left I _ hdI)
  refine MvPolynomial.induction_on' f (fun d c ↦ ?_) (fun p q ⟨rp, hrp, hpI⟩ ⟨rq, hrq, hqI⟩ ↦ ?_)
  · obtain ⟨d', hd', hdI⟩ := hprod d Finset.univ
    let d'₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm d'
    have hmon_eq : ∀ (m : Fin n →₀ ℕ) (a : F), MvPolynomial.monomial m a =
        MvPolynomial.C a * ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ m j := by
      intro m a; rw [MvPolynomial.monomial_eq]; congr 1
      exact Finsupp.prod_fintype _ (fun j e ↦ MvPolynomial.X j ^ e) (fun _ ↦ pow_zero _)
    refine ⟨MvPolynomial.monomial d'₀ c, fun m hm k ↦ ?_, ?_⟩
    · have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst hm'
      simpa [d'₀] using hd' k
    · rw [hmon_eq d c, hmon_eq d'₀ c, ← mul_sub]
      exact Ideal.mul_mem_left I _ hdI
  · refine ⟨rp + rq, Submodule.add_mem _ hrp hrq, ?_⟩
    exact (show p + q - (rp + rq) = (p - rp) + (q - rq) by ring) ▸ Ideal.add_mem I hpI hqI

/-- The kernel of multivariate polynomial evaluation on $F^n$ (viewed as an ideal of
`MvPolynomial (Fin n) F` via `RingHom.ker`) is generated by the field polynomials
$X_j^{|F|} - X_j$ for $j \in \mathrm{Fin}\, n$. -/
theorem ker_evalFuncLinearMap_eq_fieldIdeal (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    RingHom.ker (MvPolynomial.aeval (R := F) (S₁ := (Fin n → F) → F)
      (fun j x ↦ x j)).toRingHom =
      Ideal.span
        (Set.range fun j : Fin n ↦ MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j) := by
  let φ : MvPolynomial (Fin n) F →ₐ[F] ((Fin n → F) → F) := MvPolynomial.aeval (fun j x ↦ x j)
  have hφ_apply : ∀ (f : MvPolynomial (Fin n) F) (x : Fin n → F), φ f x = MvPolynomial.eval x f :=
    fun f x ↦ by induction f using MvPolynomial.induction_on with
      | C a => simp [φ] | add p q hp hq => simp [map_add, hp, hq] | mul_X p j hp => simp [φ, hp]
  let I : Ideal (MvPolynomial (Fin n) F) :=
    Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j)
  have hle : I ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker]; ext x
    change φ (MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j) x = 0
    rw [hφ_apply]; simp [FiniteField.pow_card]
  refine le_antisymm (fun f hf ↦ ?_) hle
  rw [RingHom.mem_ker] at hf
  obtain ⟨r, hr_mem, hfrI⟩ := exists_reduced_mod_fieldIdeal f
  have hr_ker : r ∈ RingHom.ker φ.toRingHom := by
    simpa using Ideal.sub_mem (RingHom.ker φ.toRingHom) hf (hle hfrI)
  rw [RingHom.mem_ker] at hr_ker
  have hr0 : (⟨r, hr_mem⟩ : reducedMvPolySubmodule F n) = 0 :=
    (reducedMvPolyEvalEquiv F n).injective <| by
      ext x; rw [reducedMvPolyEvalEquiv_apply, ← hφ_apply]; exact congrFun hr_ker x
  have hr0_val : r = 0 := congrArg Subtype.val hr0
  simpa [hr0_val] using hfrI

/-- Linear-map formulation of `ker_evalFuncLinearMap_eq_fieldIdeal`: the kernel of
`evalFuncLinearMap F n` equals the underlying $F$-submodule of the ideal generated by
$X_j^{|F|} - X_j$. -/
theorem ker_evalFuncLinearMap (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    LinearMap.ker (evalFuncLinearMap F n) =
      (Ideal.span
        (Set.range fun j : Fin n ↦
          MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j)).restrictScalars F := by
  ext f
  rw [LinearMap.mem_ker]
  change evalFuncLinearMap F n f = 0 ↔
    f ∈ Ideal.span
      (Set.range fun j : Fin n ↦ MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j)
  rw [← ker_evalFuncLinearMap_eq_fieldIdeal F n, RingHom.mem_ker]
  have hφ : (MvPolynomial.aeval (R := F) (S₁ := (Fin n → F) → F) (fun j x ↦ x j)).toRingHom f =
      evalFuncLinearMap F n f := by
    induction f using MvPolynomial.induction_on with
    | C a => ext x; simp
    | add p q hp hq => ext x; simpa using congrArg₂ (· + ·) (congrFun hp x) (congrFun hq x)
    | mul_X p j hp =>
      ext x; have hpx := congrFun hp x
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.aeval_X,
        Pi.mul_apply, evalFuncLinearMap_apply, MvPolynomial.eval_X] at hpx ⊢
      rw [hpx]
  rw [hφ]

/-- Basis of all functions `(Fin n → F) → F` over a finite field $F$ given by the reduced monomial
functions `monomialFun F i.1` for `i ∈ reducedExponents (Fintype.card F) n`. -/
def monomialFunBasis (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Module.Basis {i // i ∈ reducedExponents (Fintype.card F) n} F ((Fin n → F) → F) :=
  (reducedMvPolyBasis F n).map (reducedMvPolyEvalEquiv F n)

@[simp, grind =]
theorem monomialFunBasis_apply (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (i : {i // i ∈ reducedExponents (Fintype.card F) n}) :
    monomialFunBasis F n i = monomialFun F i.val := by
  ext x
  rw [monomialFunBasis, Module.Basis.map_apply, reducedMvPolyEvalEquiv_apply,
    coe_reducedMvPolyBasis_apply]
  simpa using congrFun (evalFuncLinearMap_monomial_one F (Finsupp.equivFunOnFinite.symm i.val)) x

end ReducedMvPoly

/-! ### 3. Generalized $q$-ary Reed–Muller codes and homogeneous quotients -/

section ReedMullerCode

/-- The finite set of $q$-reduced exponent tuples $i \in \mathbb{N}^n$ with integer-cast total
degree `(∑ j, i j : ℤ) ≤ r`. -/
def reducedExponentsLE (q : ℕ) (r : ℤ) (n : ℕ) : Finset (Fin n → ℕ) :=
  (reducedExponents q n).filter fun i ↦ (∑ j, i j : ℤ) ≤ r

/-- Definitional filter formula for `TauCeti.reducedExponentsLE`. -/
theorem reducedExponentsLE_def (q : ℕ) (r : ℤ) (n : ℕ) :
    reducedExponentsLE q r n = (reducedExponents q n).filter fun i ↦ (∑ j, i j : ℤ) ≤ r :=
  (rfl)

@[simp, grind =]
theorem mem_reducedExponentsLE_iff {q n : ℕ} {r : ℤ} {i : Fin n → ℕ} :
    i ∈ reducedExponentsLE q r n ↔ (∀ j, i j < q) ∧ (∑ j, i j : ℤ) ≤ r := by
  simp [reducedExponentsLE]

/-- The **generalized $q$-ary Reed–Muller code** $\mathcal{R}_q(r, n)$ of order $r \in \mathbb{Z}$
in $n$ variables over a finite field $F$ ($q = |F|$), defined as the $F$-span of all reduced
monomial functions of total degree at most $r$. -/
def reedMullerCode (F : Type*) [Field F] [Fintype F] (r : ℤ) (n : ℕ) :
    LinearCode F (Fin n → F) :=
  Submodule.span F
    ((monomialFun F) '' (reducedExponentsLE (Fintype.card F) r n : Set (Fin n → ℕ)))

/-- Definitional formula for `TauCeti.reedMullerCode` as the span of reduced monomial functions
with total degree at most $r$. -/
theorem reedMullerCode_def (F : Type*) [Field F] [Fintype F] (r : ℤ) (n : ℕ) :
    reedMullerCode F r n =
      Submodule.span F
        ((monomialFun F) '' (reducedExponentsLE (Fintype.card F) r n : Set (Fin n → ℕ))) :=
  (rfl)

/-- When `r < 0`, no nonnegative exponent sum is at most `r`, so `reedMullerCode F r n = ⊥`. -/
theorem reedMullerCode_of_neg (F : Type*) [Field F] [Fintype F] {r : ℤ} (hr : r < 0) (n : ℕ) :
    reedMullerCode F r n = ⊥ := by
  rw [reedMullerCode_def]
  have hemp : (reducedExponentsLE (Fintype.card F) r n : Set (Fin n → ℕ)) = ∅ := by
    ext i; simp only [Finset.mem_coe, mem_reducedExponentsLE_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro _ hle
    have hnonneg : (0 : ℤ) ≤ (∑ j, i j : ℤ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    omega
  rw [hemp, Set.image_empty, Submodule.span_empty]

/-- At order `-1`, `reedMullerCode F (-1) n` is the zero code `⊥`. -/
@[simp]
theorem reedMullerCode_neg_one (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    reedMullerCode F (-1) n = ⊥ :=
  reedMullerCode_of_neg F (by omega) n

/-- Generalized Reed–Muller codes are monotone in the degree order `r : ℤ`. -/
@[gcongr]
theorem reedMullerCode_mono (F : Type*) [Field F] [Fintype F] {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂)
    (n : ℕ) :
    reedMullerCode F r₁ n ≤ reedMullerCode F r₂ n := by
  rw [reedMullerCode_def, reedMullerCode_def]
  refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
  simp only [Finset.mem_coe, mem_reducedExponentsLE_iff] at hi ⊢
  exact ⟨hi.1, hi.2.trans hr⟩

/-- Any reduced monomial function `monomialFun F i` with `i ∈ reducedExponents (Fintype.card F) n`
and `(∑ j, i j : ℤ) ≤ r` belongs to `reedMullerCode F r n`. -/
theorem monomialFun_mem_reedMullerCode (F : Type*) [Field F] [Fintype F] {r : ℤ} {n : ℕ}
    {i : Fin n → ℕ} (hi : i ∈ reducedExponents (Fintype.card F) n)
    (hsum : (∑ j, i j : ℤ) ≤ r) :
    monomialFun F i ∈ reedMullerCode F r n := by
  rw [reedMullerCode_def]
  exact Submodule.subset_span ⟨i, mem_reducedExponentsLE_iff.mpr ⟨mem_reducedExponents_iff.mp hi,
    hsum⟩, rfl⟩

/-- When `(n * (Fintype.card F - 1) : ℤ) ≤ r`, every reduced exponent tuple has total degree
at most `r`, so `reedMullerCode F r n` is the full ambient space `⊤`. -/
theorem reedMullerCode_eq_top_of_le (F : Type*) [Field F] [Fintype F] {r : ℤ} {n : ℕ}
    (hr : (n * (Fintype.card F - 1) : ℤ) ≤ r) :
    reedMullerCode F r n = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  rw [← (monomialFunBasis F n).sum_repr g]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [monomialFunBasis_apply]
  refine monomialFun_mem_reedMullerCode F i.property (le_trans ?_ hr)
  calc
    (∑ j : Fin n, (i.val j : ℤ)) ≤ ∑ _j : Fin n, ((Fintype.card F : ℤ) - 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hj := mem_reducedExponents_iff.mp i.property j
        omega
    _ = (n * (Fintype.card F - 1) : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private def reduceExponentCoord (q e : ℕ) : ℕ :=
  if e = 0 then 0 else (e - 1) % (q - 1) + 1

private lemma reduceExponentCoord_lt {q e : ℕ} (hq : 2 ≤ q) :
    reduceExponentCoord q e < q := by
  unfold reduceExponentCoord; split_ifs with he
  · omega
  · have := Nat.mod_lt (e - 1) (show 0 < q - 1 by omega); omega

private lemma reduceExponentCoord_le {q e : ℕ} : reduceExponentCoord q e ≤ e := by
  unfold reduceExponentCoord; split_ifs with he
  · omega
  · have := Nat.mod_le (e - 1) (q - 1); omega

private lemma pow_reduceExponentCoord_eq {F : Type*} [Field F] [Fintype F] (x : F) (e : ℕ) :
    x ^ reduceExponentCoord (Fintype.card F) e = x ^ e := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  unfold reduceExponentCoord; split_ifs with he
  · subst he; rfl
  · by_cases hx : x = 0
    · subst hx; rw [zero_pow (by omega), zero_pow he]
    · have hdiv := Nat.mod_add_div (e - 1) (Fintype.card F - 1)
      have he1 : (e - 1) % (Fintype.card F - 1) + 1 +
          (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) = e := by omega
      calc
        x ^ ((e - 1) % (Fintype.card F - 1) + 1)
          = x ^ ((e - 1) % (Fintype.card F - 1) + 1) *
              (x ^ (Fintype.card F - 1)) ^ ((e - 1) / (Fintype.card F - 1)) := by
            rw [FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]
        _ = x ^ e := by rw [← pow_mul, ← pow_add, he1]

/-- **Degree drop under finite-field exponent reduction**: if an exponent tuple `i` satisfies
`∑ j, i j ≤ r` and has at least one unreduced coordinate `Fintype.card F ≤ i j`, then its monomial
function `monomialFun F i` already lies in the strictly lower-order code
`reedMullerCode F ((r : ℤ) - 1) n`. -/
theorem monomialFun_mem_reedMullerCode_pred_of_ge_card (F : Type*) [Field F] [Fintype F]
    {r n : ℕ} {i : Fin n → ℕ} (hsum : ∑ j, i j ≤ r) (hge : ∃ j, Fintype.card F ≤ i j) :
    monomialFun F i ∈ reedMullerCode F ((r : ℤ) - 1) n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let i' : Fin n → ℕ := fun j ↦ reduceExponentCoord (Fintype.card F) (i j)
  have hfun_eq : monomialFun F i = monomialFun F i' := by
    ext x; simp only [monomialFun_apply, i']
    exact Finset.prod_congr rfl fun j _ ↦ (pow_reduceExponentCoord_eq (x j) (i j)).symm
  rcases hge with ⟨j₀, hj₀⟩
  have hlt_j₀ : i' j₀ < i j₀ := lt_of_lt_of_le (reduceExponentCoord_lt hq) hj₀
  have hlt_sum : ∑ j : Fin n, i' j < ∑ j : Fin n, i j :=
    Finset.sum_lt_sum (fun j _ ↦ reduceExponentCoord_le) ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩
  rw [hfun_eq]
  refine monomialFun_mem_reedMullerCode F
    (mem_reducedExponents_iff.mpr fun j ↦ reduceExponentCoord_lt hq) ?_
  rw [← Nat.cast_sum]
  omega

/-- For any exponent tuple `i : Fin n → ℕ` with `∑ j, i j ≤ r` (not necessarily reduced),
`monomialFun F i` belongs to `reedMullerCode F (r : ℤ) n`. -/
theorem monomialFun_mem_reedMullerCode_of_sum_le (F : Type*) [Field F] [Fintype F]
    {r n : ℕ} {i : Fin n → ℕ} (hsum : ∑ j, i j ≤ r) :
    monomialFun F i ∈ reedMullerCode F (r : ℤ) n := by
  by_cases hred : ∀ j, i j < Fintype.card F
  · refine monomialFun_mem_reedMullerCode F (mem_reducedExponents_iff.mpr hred) ?_
    rw [← Nat.cast_sum]; exact Int.ofNat_le.mpr hsum
  · push Not at hred
    exact reedMullerCode_mono F (by omega) n
      (monomialFun_mem_reedMullerCode_pred_of_ge_card F hsum hred)

/-- Every multivariate polynomial `f : MvPolynomial (Fin n) F` of total degree `f.totalDegree ≤ r`
evaluates to a codeword in `reedMullerCode F (r : ℤ) n`. -/
theorem eval_mem_reedMullerCode_of_totalDegree_le (F : Type*) [Field F] [Fintype F]
    {r n : ℕ} {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ r) :
    evalFuncLinearMap F n f ∈ reedMullerCode F (r : ℤ) n := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hmon : MvPolynomial.monomial d (f.coeff d) = f.coeff d • MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, evalFuncLinearMap_monomial_one]
  refine Submodule.smul_mem _ _ (monomialFun_mem_reedMullerCode_of_sum_le F ?_)
  have hdeg : (d.sum fun _ e ↦ e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
  have hsum_eq : (d.sum fun _ e ↦ e) = ∑ j : Fin n, d j :=
    Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
  omega

/-- Basis of `reedMullerCode F r n` indexed by reduced exponent tuples of total degree at most
`r`. -/
def reedMullerCodeBasis (F : Type*) [Field F] [Fintype F] (r : ℤ) (n : ℕ) :
    Module.Basis {i // i ∈ reducedExponentsLE (Fintype.card F) r n} F (reedMullerCode F r n) := by
  let emb : {i // i ∈ reducedExponentsLE (Fintype.card F) r n} →
      {i // i ∈ reducedExponents (Fintype.card F) n} :=
    fun i ↦ ⟨i.val, mem_reducedExponents_iff.mpr (mem_reducedExponentsLE_iff.mp i.property).1⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : {i // i ∈ reducedExponents _ n} → _) hab)
  have hli : LinearIndependent F
      (fun i : {i // i ∈ reducedExponentsLE (Fintype.card F) r n} ↦ monomialFun F i.val) := by
    have hcomp : (fun i : {i // i ∈ reducedExponentsLE
        (Fintype.card F) r n} ↦ monomialFun F i.val) =
        (monomialFunBasis F n) ∘ emb := by ext i x; simp [emb]
    exact hcomp ▸ (monomialFunBasis F n).linearIndependent.comp emb hemb_inj
  have hspan : Submodule.span F
      (Set.range fun i : {i // i ∈ reducedExponentsLE (Fintype.card F) r n} ↦ monomialFun F i.val) =
      reedMullerCode F r n := by rw [reedMullerCode_def]; congr 1; ext g; simp
  exact (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

@[simp]
theorem coe_reedMullerCodeBasis_apply (F : Type*) [Field F] [Fintype F] (r : ℤ) (n : ℕ)
    (i : {i // i ∈ reducedExponentsLE (Fintype.card F) r n}) :
    ((reedMullerCodeBasis F r n i : reedMullerCode F r n) : (Fin n → F) → F) =
      monomialFun F i.val := by
  simp [reedMullerCodeBasis]

/-- Exact dimension of the generalized Reed–Muller code `reedMullerCode F r n`: the number of
$|F|$-reduced exponent tuples in $n$ variables of total sum at most $r$. -/
@[simp]
theorem finrank_reedMullerCode (F : Type*) [Field F] [Fintype F] (r : ℤ) (n : ℕ) :
    Module.finrank F (reedMullerCode F r n) =
      #((reducedExponents (Fintype.card F) n).filter fun i ↦ (∑ j, i j : ℤ) ≤ r) := by
  rw [Module.finrank_eq_card_basis (reedMullerCodeBasis F r n), Fintype.card_coe,
    reducedExponentsLE_def]

/-- The **homogeneous Reed–Muller quotient**
$H_q(r, n) = \mathcal{R}_q(r, n) / \mathcal{R}_q(r - 1, n)$ for $r, n \in \mathbb{N}$. -/
abbrev reedMullerQuotient (F : Type*) [Field F] [Fintype F] (r n : ℕ) :=
  ↥(reedMullerCode F (r : ℤ) n) ⧸
    Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n)

/-- Every reduced exponent tuple of exact sum `r` lies in `reducedExponentsLE q (r : ℤ) n`. -/
theorem mem_reducedExponentsLE_of_mem_ofSum {q n r : ℕ} {i : Fin n → ℕ}
    (hi : i ∈ reducedExponentsOfSum q n r) :
    i ∈ reducedExponentsLE q (r : ℤ) n := by
  rcases mem_reducedExponentsOfSum_iff.mp hi with ⟨hlt, hsum⟩
  refine mem_reducedExponentsLE_iff.mpr ⟨hlt, ?_⟩
  rw [← Nat.cast_sum, hsum]

/-- Image in `reedMullerQuotient F r n` of a reduced monomial function `monomialFun F i` of exact
degree $r$. -/
def reedMullerQuotientMonomial (F : Type*) [Field F] [Fintype F] (r n : ℕ)
    (i : Fin n → ℕ) (hi : i ∈ reducedExponentsOfSum (Fintype.card F) n r) :
    reedMullerQuotient F r n :=
  Submodule.Quotient.mk
    ⟨monomialFun F i,
      monomialFun_mem_reedMullerCode F
        (mem_reducedExponents_iff.mpr (mem_reducedExponentsOfSum_iff.mp hi).1)
        (mem_reducedExponentsLE_iff.mp (mem_reducedExponentsLE_of_mem_ofSum hi)).2⟩

/-- Definitional formula for `TauCeti.reedMullerQuotientMonomial`. -/
theorem reedMullerQuotientMonomial_def (F : Type*) [Field F] [Fintype F] (r n : ℕ)
    (i : Fin n → ℕ) (hi : i ∈ reducedExponentsOfSum (Fintype.card F) n r) :
    reedMullerQuotientMonomial F r n i hi =
      Submodule.Quotient.mk
        ⟨monomialFun F i,
          monomialFun_mem_reedMullerCode F
            (mem_reducedExponents_iff.mpr (mem_reducedExponentsOfSum_iff.mp hi).1)
            (mem_reducedExponentsLE_iff.mp (mem_reducedExponentsLE_of_mem_ofSum hi)).2⟩ :=
  (rfl)

/-- Basis of `reedMullerQuotient F r n` consisting of the classes of reduced monomials of exact
total degree $r$. -/
def reedMullerQuotientBasis (F : Type*) [Field F] [Fintype F] (r n : ℕ) :
    Module.Basis {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r} F
      (reedMullerQuotient F r n) := by
  let S := Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n)
  let b := reedMullerCodeBasis F (r : ℤ) n
  let liftPred : {i // i ∈ reducedExponentsLE (Fintype.card F) ((r : ℤ) - 1) n} →
      {i // i ∈ reducedExponentsLE (Fintype.card F) (r : ℤ) n} := fun j ↦
    ⟨j.val, by
      rcases mem_reducedExponentsLE_iff.mp j.property with ⟨hlt, hle⟩
      exact mem_reducedExponentsLE_iff.mpr ⟨hlt, by omega⟩⟩
  let proj : reedMullerCode F (r : ℤ) n →ₗ[F]
      ({i // i ∈ reducedExponentsOfSum (Fintype.card F) n r} →₀ F) :=
    { toFun := fun g ↦ Finsupp.equivFunOnFinite.symm fun i ↦
        b.repr g ⟨i.val, mem_reducedExponentsLE_of_mem_ofSum i.property⟩
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp }
  have hS_span : S ≤ Submodule.span F (Set.range fun j ↦ b (liftPred j)) := by
    rintro ⟨g, hg⟩ hg_pred
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hg_pred
    have hrepr := (reedMullerCodeBasis F ((r : ℤ) - 1) n).sum_repr ⟨g, hg_pred⟩
    have hg_eq : (⟨g, hg⟩ : reedMullerCode F (r : ℤ) n) =
        ∑ j, (reedMullerCodeBasis F ((r : ℤ) - 1) n).repr ⟨g, hg_pred⟩ j • b (liftPred j) := by
      ext x; have hx := congrFun (congrArg Subtype.val hrepr) x
      simpa [coe_reedMullerCodeBasis_apply, b, liftPred] using hx.symm
    exact hg_eq ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hproj_ker : S ≤ LinearMap.ker proj := by
    refine hS_span.trans ?_; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]; ext i; classical
    change b.repr (b (liftPred j)) ⟨i.val, mem_reducedExponentsLE_of_mem_ofSum i.property⟩ = 0
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro heq
    have hval : i.val = j.val :=
      congrArg (Subtype.val : {i // i ∈ reducedExponentsLE _ _ n} → _) heq
    have hj_le := (mem_reducedExponentsLE_iff.mp j.property).2
    have hi_eq := (mem_reducedExponentsOfSum_iff.mp i.property).2
    rw [← hval, ← Nat.cast_sum, hi_eq] at hj_le; omega
  let toRepr : reedMullerQuotient F r n →ₗ[F]
      ({i // i ∈ reducedExponentsOfSum (Fintype.card F) n r} →₀ F) := S.liftQ proj hproj_ker
  have hmk_eq : ∀ i : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r},
      reedMullerQuotientMonomial F r n i.val i.property =
        Submodule.Quotient.mk (p :=
            S) (b ⟨i.val, mem_reducedExponentsLE_of_mem_ofSum i.property⟩) := by
    intro i; rw [reedMullerQuotientMonomial_def]
    exact congrArg (Submodule.Quotient.mk (p := S)) (by ext x; simp [b])
  refine Module.Basis.ofRepr
    { toLinearMap := toRepr
      invFun := fun c ↦ ∑ i, c i • reedMullerQuotientMonomial F r n i.val i.property
      left_inv := fun q ↦ by
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective S q
        change (∑ i, toRepr (Submodule.Quotient.mk g) i •
            reedMullerQuotientMonomial F r n i.val i.property) = Submodule.Quotient.mk g
        have hsum_mk : (∑ i, toRepr (Submodule.Quotient.mk g) i •
            reedMullerQuotientMonomial F r n i.val i.property) =
          S.mkQ (∑ i, toRepr (Submodule.Quotient.mk g) i •
            b ⟨i.val, mem_reducedExponentsLE_of_mem_ofSum i.property⟩) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, S.mkQ_apply, hmk_eq]
        rw [hsum_mk, S.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
        have hg_sum := b.sum_repr g
        have hsplit : (∑ i, toRepr (Submodule.Quotient.mk g) i •
            b ⟨i.val, mem_reducedExponentsLE_of_mem_ofSum i.property⟩) - g =
          - ∑ j, if ∑ k, j.val k = r then 0 else b.repr g j • b j := by
          ext x; have hx_g := congrFun (congrArg Subtype.val hg_sum) x
          simp only [Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_sum,
            Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
            Pi.smul_apply, coe_reedMullerCodeBasis_apply, b] at hx_g ⊢
          rw [← hx_g]
          have hsum_split : (∑ j, b.repr g j • monomialFun F j.val x) =
              (∑ j, if ∑ k, j.val k = r then b.repr g j • monomialFun F j.val x else 0) +
                (∑ j, if ∑ k, j.val k = r then 0 else b.repr g j • monomialFun F j.val x) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
          have hfirst : (∑ i, toRepr (Submodule.Quotient.mk g) i • monomialFun F i.val x) =
              ∑ j, if ∑ k, j.val k = r then b.repr g j • monomialFun F j.val x else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij
                (fun i _ ↦ ⟨i.val, mem_reducedExponentsLE_of_mem_ofSum i.property⟩)
              (fun i _ ↦ by simp [(mem_reducedExponentsOfSum_iff.mp i.property).2])
              (fun i₁ _ i₂ _ h ↦ Subtype.ext
                (congrArg (Subtype.val : {i // i ∈ reducedExponentsLE _ _ n} → _) h))
              (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, mem_reducedExponentsOfSum_iff.mpr
              ⟨(mem_reducedExponentsLE_iff.mp j.property).1, hj⟩⟩, Finset.mem_univ _, rfl⟩
          have hsecond : (∑ j, (if ∑ k, j.val k = r then (0 : reedMullerCode F (r : ℤ) n)
                else b.repr g j • b j).val x) =
              ∑ j, if ∑ k, j.val k = r then 0 else b.repr g j • monomialFun F j.val x :=
            Finset.sum_congr rfl fun j _ ↦ by by_cases hsum_r : ∑ k, j.val k =
                r <;> simp [hsum_r, b]
          rw [hsecond, hfirst, hsum_split]; ring
        rw [hsplit, Submodule.coe_neg]; refine Submodule.neg_mem _ ?_
        rw [Submodule.coe_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hjr : ∑ k, j.val k = r
        · simp [hjr]
        · rw [ite_eq_right hjr, Submodule.coe_smul_of_tower, coe_reedMullerCodeBasis_apply]
          rcases mem_reducedExponentsLE_iff.mp j.property with ⟨hlt, hle⟩
          rw [← Nat.cast_sum] at hle
          refine Submodule.smul_mem _ _
            (monomialFun_mem_reedMullerCode F (mem_reducedExponents_iff.mpr hlt) ?_)
          rw [← Nat.cast_sum]; omega
      right_inv := fun c ↦ by
        ext i₀; classical
        let evalAt :
            ({i // i ∈ reducedExponentsOfSum (Fintype.card F) n r} →₀ F) →ₗ[F] F :=
          FunLike.evalLinearMap F
            ({i // i ∈ reducedExponentsOfSum (Fintype.card F) n r} →₀ F) i₀
        change evalAt (toRepr (∑ i, c i • reedMullerQuotientMonomial F r n i.val i.property)) = c i₀
        rw [map_sum, map_sum, Fintype.sum_eq_single i₀]
        · rw [map_smul, map_smul, smul_eq_mul, hmk_eq]
          have hdiag : evalAt (toRepr (Submodule.Quotient.mk (p := S)
              (b ⟨i₀.val, mem_reducedExponentsLE_of_mem_ofSum i₀.property⟩))) = 1 := by
            change b.repr (b _) _ = 1; simp
          rw [hdiag, mul_one]
        · intro i hne
          rw [map_smul, map_smul, smul_eq_mul, hmk_eq]
          have hoff : evalAt (toRepr (Submodule.Quotient.mk (p := S)
              (b ⟨i.val, mem_reducedExponentsLE_of_mem_ofSum i.property⟩))) = 0 := by
            change b.repr (b _) _ = 0
            rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
            exact fun heq ↦ hne (Subtype.ext
              (congrArg (Subtype.val : {i // i ∈ reducedExponentsLE _ _ n} → _) heq.symm))
          rw [hoff, mul_zero] }

@[simp, grind =]
theorem reedMullerQuotientBasis_apply (F : Type*) [Field F] [Fintype F] (r n : ℕ)
    (i : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r}) :
    reedMullerQuotientBasis F r n i = reedMullerQuotientMonomial F r n i.val i.property := by
  classical
  change ∑ i' : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r},
      (Finsupp.single i (1 : F)) i' • reedMullerQuotientMonomial F r n i'.val i'.property =
    reedMullerQuotientMonomial F r n i.val i.property
  rw [Fintype.sum_eq_single i (fun i' hne ↦ by rw [Finsupp.single_eq_of_ne hne, zero_smul])]
  simp

/-- `reedMullerQuotient F r n` is finite-dimensional over $F$. -/
instance instFiniteReedMullerQuotient (F : Type*) [Field F] [Fintype F] (r n : ℕ) :
    Module.Finite F (reedMullerQuotient F r n) :=
  Module.Finite.of_basis (reedMullerQuotientBasis F r n)

/-- Exact dimension of the homogeneous Reed–Muller quotient `reedMullerQuotient F r n`: the number
of $|F|$-reduced exponent tuples in $n$ variables summing to $r$. -/
@[simp]
theorem finrank_reedMullerQuotient (F : Type*) [Field F] [Fintype F] (r n : ℕ) :
    Module.finrank F (reedMullerQuotient F r n) =
      #(reducedExponentsOfSum (Fintype.card F) n r) := by
  rw [Module.finrank_eq_card_basis (reedMullerQuotientBasis F r n), Fintype.card_coe]

/-- Dual-indexed basis of `reedMullerQuotient F r' n` when `r + r' = n * (Fintype.card F - 1)`,
sending `i ∈ reducedExponentsOfSum (Fintype.card F) n r` to
`(-1 : F) ^ n • reedMullerQuotientMonomial F r' n (complementExponent (Fintype.card F) i.1) ...`. -/
def reedMullerQuotientDualBasis (F : Type*) [Field F] [Fintype F] {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) :
    Module.Basis {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r} F
      (reedMullerQuotient F r' n) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  let e : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r} ≃
      {j // j ∈ reducedExponentsOfSum (Fintype.card F) n r'} :=
    { toFun := fun i ↦ ⟨complementExponent (Fintype.card F) i.val,
        complementExponent_mem_reducedExponentsOfSum hq hrr' i.property⟩
      invFun := fun j ↦ ⟨complementExponent (Fintype.card F) j.val,
        complementExponent_mem_reducedExponentsOfSum hq (by omega) j.property⟩
      left_inv := fun i ↦ Subtype.ext <| complementExponent_complementExponent
        (mem_reducedExponents_iff.mpr (mem_reducedExponentsOfSum_iff.mp i.property).1)
      right_inv := fun j ↦ Subtype.ext <| complementExponent_complementExponent
        (mem_reducedExponents_iff.mpr (mem_reducedExponentsOfSum_iff.mp j.property).1) }
  let u : Fˣ := (-1 : Fˣ) ^ n
  let scaleEquiv : reedMullerQuotient F r' n ≃ₗ[F] reedMullerQuotient F r' n :=
    { toFun := fun v ↦ (u : F) • v
      invFun := fun v ↦ (↑u⁻¹ : F) • v
      left_inv := fun v ↦ by simp [smul_smul]
      right_inv := fun v ↦ by simp [smul_smul]
      map_add' := fun x y ↦ smul_add (u : F) x y
      map_smul' := fun c x ↦ smul_comm (u : F) c x }
  exact ((reedMullerQuotientBasis F r' n).reindex e.symm).map scaleEquiv

@[simp, grind =]
theorem reedMullerQuotientDualBasis_apply (F : Type*) [Field F] [Fintype F] {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1))
    (i : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r}) :
    reedMullerQuotientDualBasis F hrr' i =
      (-1 : F) ^ n •
        reedMullerQuotientMonomial F r' n (complementExponent (Fintype.card F) i.val)
          (complementExponent_mem_reducedExponentsOfSum Fintype.card_pos hrr' i.property) := by
  simp [reedMullerQuotientDualBasis]

/-- For every `r ≤ n * (Fintype.card F - 1)`, the inclusion
`reedMullerCode F ((r : ℤ) - 1) n ≤ reedMullerCode F (r : ℤ) n` is strict. -/
theorem reedMullerCode_lt_succ (F : Type*) [Field F] [Fintype F] {r n : ℕ}
    (hr : r ≤ n * (Fintype.card F - 1)) :
    reedMullerCode F ((r : ℤ) - 1) n < reedMullerCode F (r : ℤ) n := by
  refine lt_of_le_of_ne (reedMullerCode_mono F (by omega) n) fun heq ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_reducedExponentsOfSum Fintype.card_pos hr
  have hmem :
      (⟨monomialFun F i,
        monomialFun_mem_reedMullerCode F
          (mem_reducedExponents_iff.mpr (mem_reducedExponentsOfSum_iff.mp hi).1)
          (mem_reducedExponentsLE_iff.mp (mem_reducedExponentsLE_of_mem_ofSum hi)).2⟩ :
        reedMullerCode F (r : ℤ) n) ∈
      Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n) := by
    rw [Submodule.mem_comap, Submodule.coe_subtype, heq]
    exact monomialFun_mem_reedMullerCode F
      (mem_reducedExponents_iff.mpr (mem_reducedExponentsOfSum_iff.mp hi).1)
      (mem_reducedExponentsLE_iff.mp (mem_reducedExponentsLE_of_mem_ofSum hi)).2
  have hzero : reedMullerQuotientBasis F r n ⟨i, hi⟩ = 0 := by
    rw [reedMullerQuotientBasis_apply, reedMullerQuotientMonomial_def]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
  exact (reedMullerQuotientBasis F r n).ne_zero ⟨i, hi⟩ hzero

/-- Strictly ascending Reed–Muller code filtration
`⊥ = R_q(-1, n) < R_q(0, n) < ⋯ < R_q(n(q - 1), n) = ⊤` packaged as an `LTSeries` of length
`n * (Fintype.card F - 1) + 1`. -/
@[expose]
def reedMullerCodeLTSeries (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    LTSeries (LinearCode F (Fin n → F)) where
  length := n * (Fintype.card F - 1) + 1
  toFun k := reedMullerCode F ((k : ℤ) - 1) n
  step k := by
    have hsucc : ((k.succ : ℕ) : ℤ) - 1 = (k.val : ℤ) := by
      simp only [Fin.val_succ]
      omega
    change reedMullerCode F ((k.val : ℤ) - 1) n < reedMullerCode F (((k.succ : ℕ) : ℤ) - 1) n
    rw [hsucc]
    exact reedMullerCode_lt_succ F (Nat.lt_succ_iff.mp k.isLt)

@[simp]
theorem reedMullerCodeLTSeries_length (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (reedMullerCodeLTSeries F n).length = n * (Fintype.card F - 1) + 1 :=
  rfl

@[simp, grind =]
theorem reedMullerCodeLTSeries_apply (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (k : Fin ((reedMullerCodeLTSeries F n).length + 1)) :
    reedMullerCodeLTSeries F n k = reedMullerCode F ((k : ℤ) - 1) n :=
  rfl

@[simp]
theorem reedMullerCodeLTSeries_head (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (reedMullerCodeLTSeries F n).head = ⊥ := by
  rw [RelSeries.head, reedMullerCodeLTSeries_apply]
  simp

@[simp]
theorem reedMullerCodeLTSeries_last (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (reedMullerCodeLTSeries F n).last = ⊤ := by
  change reedMullerCode F
    (((Fin.last (n * (Fintype.card F - 1) + 1) : ℕ) : ℤ) - 1) n = ⊤
  refine reedMullerCode_eq_top_of_le F ?_
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_mul,
    Nat.cast_sub hq, le_refl]

end ReedMullerCode

/-! ### 4. Concrete non-vacuity witnesses -/

section Witnesses

/-- Over $\mathbb{F}_2$ in $n = 2$ variables, the first-order Reed–Muller code
`reedMullerCode (ZMod 2) 1 2` has dimension $3$. -/
theorem finrank_reedMullerCode_zmod_two_one_two :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 2) = 3 := by
  rw [finrank_reedMullerCode, ZMod.card]
  decide

/-- Over $\mathbb{F}_2$ in $n = 2$ variables, `reedMullerCode (ZMod 2) 1 2` is a nontrivial
linear code. -/
theorem nontrivial_reedMullerCode_zmod_two_one_two :
    Nontrivial (reedMullerCode (ZMod 2) 1 2) :=
  (Module.finrank_pos_iff (R := ZMod 2)).mp
    (by rw [finrank_reedMullerCode_zmod_two_one_two]; omega)

end Witnesses

end TauCeti
