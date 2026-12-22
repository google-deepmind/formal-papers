/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# The Multigraded Rees Algebra, `(ι →₀ ℕ)`- and `(ι →₀ ℤ)`-Gradings, and Functoriality

Given a commutative semiring (or ring) `R` and an indexed family of ideals `L : ι → Ideal R`, the
multigraded Rees algebra `Ideal.multiReesAlgebra L` is the `R`-subalgebra of `MvPolynomial ι R`
consisting of polynomials whose `ν`-th coefficient (`ν : ι →₀ ℕ`) lies in
`Ideal.multiReesAlgebra.idealPow L ν = ∏ i ∈ ν.support, L i ^ ν i`.

This module develops `Ideal.multiReesAlgebra.idealPow`, constructs `Ideal.multiReesAlgebra L` with
its natural `(ι →₀ ℕ)`-grading `Ideal.multiReesAlgebra.grade L` and extended `(ι →₀ ℤ)`-grading
`Ideal.multiReesAlgebra.intGrading L`, identifies their degree-zero pieces with `R` compatibly with
`HomogeneousLocalization.fromZeroRingHom`, proves graded functoriality along ring and algebra
homomorphisms, and shows that non-zero-divisors of `R` remain non-zero-divisors in every
homogeneous localization of `Ideal.multiReesAlgebra L`.

## Main definitions

* `Ideal.multiReesAlgebra.idealPow`: multi-ideal power `∏ i ∈ ν.support, L i ^ ν i`.
* `Ideal.multiReesAlgebra`: the multigraded Rees `R`-subalgebra of `MvPolynomial ι R`.
* `Ideal.multiReesAlgebra.single`, `Ideal.multiReesAlgebra.monomialDegOne`: homogeneous monomial
  elements `r X^ν` and degree-one generators `r Xᵢ`.
* `Ideal.multiReesAlgebra.grade`, `Ideal.multiReesAlgebra.gradedAlgebra`,
  `Ideal.multiReesAlgebra.gradeZeroEquiv`: natural `(ι →₀ ℕ)`-grading and degree-zero equivalence
  with `R`.
* `Ideal.multiReesAlgebra.intGrading`, `Ideal.multiReesAlgebra.intGradedAlgebra`,
  `Ideal.multiReesAlgebra.intGradingZeroEquiv`: extended `(ι →₀ ℤ)`-grading supported on the
  nonnegative orthant and degree-zero equivalence with `R`.
* `Ideal.multiReesAlgebra.inclusionAlgHom`, `Ideal.multiReesAlgebra.congr`,
  `Ideal.multiReesAlgebra.mapRingHom`, `Ideal.multiReesAlgebra.mapGradedRingHom`,
  `Ideal.multiReesAlgebra.mapGradeGradedRingHom`, `Ideal.multiReesAlgebra.mapAlgHom`,
  `Ideal.multiReesAlgebra.mapGradedAlgHom`, `Ideal.multiReesAlgebra.mapGradeGradedAlgHom`:
  functorial homomorphisms along ideal inclusions, ring homomorphisms, and algebra maps.

## Main results

* `Ideal.multiReesAlgebra.idealPow_add`, `Ideal.multiReesAlgebra.idealPow_mono`,
  `Ideal.multiReesAlgebra.idealPow_map`: multiplicativity, monotonicity, and ideal-extension
  compatibility of multi-ideal powers.
* `Ideal.multiReesAlgebra.isInternal_grade`, `Ideal.multiReesAlgebra.isInternal_intGrading`:
  internal direct-sum decompositions for the `(ι →₀ ℕ)`- and `(ι →₀ ℤ)`-gradings.
* `Ideal.multiReesAlgebra.fromZeroRingHom_comp_intGradingZeroEquiv_symm`,
  `Ideal.multiReesAlgebra.fromZeroRingHom_comp_gradeZeroEquiv_symm`: compatibility of the
  degree-zero isomorphisms with `HomogeneousLocalization.fromZeroRingHom`.
* `Ideal.multiReesAlgebra.congr_comp_mapRingHom_id`,
  `Ideal.multiReesAlgebra.congr_comp_mapRingHom_comp` (and graded variants): functorial identity
  and composition laws.
* `Ideal.multiReesAlgebra.algebraMap_mem_nonZeroDivisors`,
  `Ideal.multiReesAlgebra.algebraMap_homogeneousLocalization_mem_nonZeroDivisors`,
  `Ideal.multiReesAlgebra.algebraMap_homogeneousLocalization_grade_mem_nonZeroDivisors`:
  preservation of non-zero-divisors in `Ideal.multiReesAlgebra L` and in arbitrary homogeneous
  localizations.

## References

* W. V. Vasconcelos, *Arithmetic of Blowup Algebras*, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511574726.
* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, Cambridge University
  Press, 2006, ISBN 978-0-521-68860-4.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer, 2011,
  doi:10.1007/978-0-85729-106-6.
* A. Conca and E. De Negri, *M-Sequences, Graph Ideals, and Ladder Ideals of Linear Type*,
  Journal of Algebra 211 (1999), 599–624, doi:10.1006/jabr.1998.7740.
* A. Mayeux, *Projective blowups: a formal and multicentered proof*, arXiv:2609.28489 (2026)
  (source licensed under CC BY 4.0).

## Tags

Rees algebra, multigraded Rees algebra, blowup algebra, homogeneous localization
-/

public section

open DirectSum

noncomputable section

universe u v

namespace Ideal

/-! ### Multi-ideal powers -/

namespace multiReesAlgebra

section IdealPow

variable {R : Type u} {ι : Type v} [CommSemiring R]

/-- Multi-ideal power `∏ i ∈ ν.support, L i ^ ν i` for `L : ι → Ideal R` and `ν : ι →₀ ℕ`. -/
@[expose] def idealPow (L : ι → Ideal R) (ν : ι →₀ ℕ) : Ideal R := ν.prod fun i k ↦ L i ^ k

lemma idealPow_def (L : ι → Ideal R) (ν : ι →₀ ℕ) :
    idealPow L ν = ν.prod fun i k ↦ L i ^ k := rfl

@[simp, grind =]
theorem idealPow_zero (L : ι → Ideal R) : idealPow L 0 = ⊤ := by
  rw [idealPow_def, Finsupp.prod_zero_index, Ideal.one_eq_top]

/-- The unit `1 : R` lies in `idealPow L 0`. -/
theorem one_mem_idealPow_zero (L : ι → Ideal R) : (1 : R) ∈ idealPow L 0 := by
  rw [idealPow_zero]; exact Submodule.mem_top

@[simp, grind =]
theorem idealPow_single (L : ι → Ideal R) (i : ι) (k : ℕ) :
    idealPow L (Finsupp.single i k) = L i ^ k := by
  rw [idealPow_def, Finsupp.prod_single_index (by rw [pow_zero, Ideal.one_eq_top])]

@[grind =]
theorem idealPow_single_one (L : ι → Ideal R) (i : ι) :
    idealPow L (Finsupp.single i 1) = L i := by rw [idealPow_single, pow_one]

/-- Additivity in the exponent turns multi-ideal powers into ideal products. -/
theorem idealPow_add (L : ι → Ideal R) (μ ν : ι →₀ ℕ) :
    idealPow L (μ + ν) = idealPow L μ * idealPow L ν := by
  rw [idealPow_def, Finsupp.prod_add_index' (fun _ ↦ by rw [pow_zero, Ideal.one_eq_top])
    (fun _ _ _ ↦ pow_add _ _ _)]; rfl

/-- Multi-ideal powers `idealPow L` form a `(ι →₀ ℕ)`-graded multiplicative family of ideals. -/
instance instGradedMonoidIdealPow (L : ι → Ideal R) : SetLike.GradedMonoid (idealPow L) where
  one_mem := one_mem_idealPow_zero L
  mul_mem μ ν _ _ hx hy := (idealPow_add L μ ν).symm ▸ Ideal.mul_mem_mul hx hy

/-- Pointwise ideal inclusion `L i ≤ L' i` implies `idealPow L ν ≤ idealPow L' ν`. -/
@[gcongr]
theorem idealPow_mono {L L' : ι → Ideal R} (h : ∀ i, L i ≤ L' i) (ν : ι →₀ ℕ) :
    idealPow L ν ≤ idealPow L' ν := by
  classical
  simp only [idealPow_def, Finsupp.prod]
  induction ν.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (Ideal.pow_right_mono (h a) (ν a)) ih

/-- Pushing forward an ideal family along `φ : R →+* S` commutes with `idealPow`. -/
theorem idealPow_map {S : Type*} [CommSemiring S] (L : ι → Ideal R) (φ : R →+* S) (ν : ι →₀ ℕ) :
    (idealPow L ν).map φ = idealPow (fun i ↦ (L i).map φ) ν := by
  simp only [idealPow_def, Finsupp.prod]
  change Ideal.mapHom φ (∏ i ∈ ν.support, L i ^ ν i) = _
  rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow]; rfl

end IdealPow

end multiReesAlgebra

/-! ### The multigraded Rees subalgebra -/

section SubalgebraDef

variable {R : Type u} {ι : Type v} [CommSemiring R]

/-- The multigraded Rees algebra of an indexed family of ideals `L : ι → Ideal R`, realized as the
`R`-subalgebra of `MvPolynomial ι R` consisting of polynomials whose `ν`-th coefficient belongs to
`Ideal.multiReesAlgebra.idealPow L ν = ∏ i ∈ ν.support, L i ^ ν i` for every `ν : ι →₀ ℕ`. -/
@[expose] def multiReesAlgebra (L : ι → Ideal R) : Subalgebra R (MvPolynomial ι R) where
  carrier := {f | ∀ ν : ι →₀ ℕ, f.coeff ν ∈ multiReesAlgebra.idealPow L ν}
  mul_mem' {f g} hf hg ν := by
    classical
    rw [MvPolynomial.coeff_mul]; refine Submodule.sum_mem _ fun x hx ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hx, multiReesAlgebra.idealPow_add]
    exact Ideal.mul_mem_mul (hf x.1) (hg x.2)
  one_mem' ν := by
    classical
    rw [MvPolynomial.coeff_one]; split_ifs with h
    · exact h ▸ multiReesAlgebra.one_mem_idealPow_zero L
    · exact zero_mem _
  add_mem' {f g} hf hg ν := by
    rw [AddMonoidAlgebra.coeff_add, _root_.add_apply]; exact add_mem (hf ν) (hg ν)
  zero_mem' _ := zero_mem _
  algebraMap_mem' r ν := by
    classical
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]; split_ifs with h
    · subst h; rw [multiReesAlgebra.idealPow_zero]; exact Submodule.mem_top
    · exact zero_mem _

end SubalgebraDef

namespace multiReesAlgebra

section BasicAPI

variable {R : Type u} {ι : Type v} [CommSemiring R]

lemma coe_def (L : ι → Ideal R) :
    (multiReesAlgebra L : Set (MvPolynomial ι R)) =
      {f | ∀ ν : ι →₀ ℕ, f.coeff ν ∈ idealPow L ν} := rfl

@[grind =]
theorem mem_iff {L : ι → Ideal R} {f : MvPolynomial ι R} :
    f ∈ multiReesAlgebra L ↔ ∀ ν : ι →₀ ℕ, f.coeff ν ∈ idealPow L ν := Iff.rfl

/-- Support characterization of membership in `multiReesAlgebra L`. -/
theorem mem_iff_support {L : ι → Ideal R} {f : MvPolynomial ι R} :
    f ∈ multiReesAlgebra L ↔ ∀ ν ∈ f.support, f.coeff ν ∈ idealPow L ν := by
  rw [mem_iff]; refine ⟨fun h ν _ ↦ h ν, fun h ν ↦ ?_⟩
  by_cases hν : ν ∈ f.support
  · exact h ν hν
  · rw [MvPolynomial.notMem_support_iff.mp hν]; exact zero_mem _

@[grind =]
theorem algebraMap_apply (L : ι → Ideal R) (f : multiReesAlgebra L) :
    algebraMap (multiReesAlgebra L) (MvPolynomial ι R) f = (f : MvPolynomial ι R) := rfl

/-- The `ν`-th polynomial coefficient of an element of `multiReesAlgebra L` lies in
`idealPow L ν`. -/
theorem coeff_mem {L : ι → Ideal R} (f : multiReesAlgebra L) (ν : ι →₀ ℕ) :
    (f : MvPolynomial ι R).coeff ν ∈ idealPow L ν := mem_iff.mp f.property ν

/-- A monomial `MvPolynomial.monomial ν r` lies in `multiReesAlgebra L` iff `r ∈ idealPow L ν`. -/
@[grind =]
theorem monomial_mem_iff {L : ι → Ideal R} {ν : ι →₀ ℕ} {r : R} :
    MvPolynomial.monomial ν r ∈ multiReesAlgebra L ↔ r ∈ idealPow L ν := by
  classical
  rw [mem_iff]; refine ⟨fun h ↦ ?_, fun hr μ ↦ ?_⟩
  · have hν := h ν
    rwa [← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hν
  · rw [MvPolynomial.coeff_monomial]; split_ifs with h
    · exact h ▸ hr
    · exact zero_mem _

/-- The homogeneous monomial `r t^ν` in `multiReesAlgebra L` for `r ∈ idealPow L ν`. -/
@[expose] def single {L : ι → Ideal R} {ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν) :
    multiReesAlgebra L :=
  ⟨MvPolynomial.monomial ν r, monomial_mem_iff.mpr hr⟩

lemma single_def {L : ι → Ideal R} {ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν) :
    single hr = ⟨MvPolynomial.monomial ν r, monomial_mem_iff.mpr hr⟩ := rfl

@[simp, grind =]
theorem coe_single {L : ι → Ideal R} {ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν) :
    (single hr : MvPolynomial ι R) = MvPolynomial.monomial ν r := rfl

/-- The `ν`-th coefficient of `single hr` at degree `ν` is `r`. -/
theorem coeff_single_same {L : ι → Ideal R} {ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν) :
    ((single hr : MvPolynomial ι R).coeff ν) = r := by
  simp [← MvPolynomial.single_eq_monomial]

/-- Every coefficient of `single hr` at a multidegree `μ ≠ ν` vanishes. -/
theorem coeff_single_of_ne {L : ι → Ideal R} {μ ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν)
    (hμν : μ ≠ ν) : ((single hr : MvPolynomial ι R).coeff μ) = 0 := by
  simp [← MvPolynomial.single_eq_monomial, hμν]

/-- Formula for the `μ`-th coefficient of `single hr`. -/
theorem coeff_single [DecidableEq ι] {L : ι → Ideal R} {μ ν : ι →₀ ℕ} {r : R}
    (hr : r ∈ idealPow L ν) :
    ((single hr : MvPolynomial ι R).coeff μ) = if ν = μ then r else 0 := by
  rw [coe_single, MvPolynomial.coeff_monomial]
  exact if_congr eq_comm rfl rfl

@[simp]
theorem single_zero_eq_algebraMap {L : ι → Ideal R} {r : R} (hr : r ∈ idealPow L 0) :
    single hr = algebraMap R (multiReesAlgebra L) r := by
  ext1; rw [coe_single, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.C_apply]

/-- Multiplication of homogeneous monomials in `multiReesAlgebra L`. -/
theorem single_mul_single {L : ι → Ideal R} {μ ν : ι →₀ ℕ} {r s : R}
    (hr : r ∈ idealPow L μ) (hs : s ∈ idealPow L ν) :
    single hr * single hs = single (SetLike.mul_mem_graded hr hs) := by
  ext1; simp [MvPolynomial.monomial_mul_monomial]

/-- Congruence of `single` along an equality of multidegrees. -/
theorem single_congr {L : ι → Ideal R} {μ ν : ι →₀ ℕ} (hμν : μ = ν) {r : R}
    (hμ : r ∈ idealPow L μ) (hν : r ∈ idealPow L ν) : single hμ = single hν := by subst hμν; rfl

/-- The degree-`eᵢ` monomial `r Xᵢ` in `multiReesAlgebra L` for `r ∈ L i`. -/
@[expose] def monomialDegOne (L : ι → Ideal R) (i : ι) {r : R} (hr : r ∈ L i) :
    multiReesAlgebra L :=
  single (ν := Finsupp.single i 1) ((idealPow_single_one L i).symm ▸ hr)

lemma monomialDegOne_def (L : ι → Ideal R) (i : ι) {r : R} (hr : r ∈ L i) :
    monomialDegOne L i hr =
      single (ν := Finsupp.single i 1) ((idealPow_single_one L i).symm ▸ hr) := rfl

@[simp, grind =]
theorem coe_monomialDegOne (L : ι → Ideal R) (i : ι) {r : R} (hr : r ∈ L i) :
    (monomialDegOne L i hr : MvPolynomial ι R) = MvPolynomial.monomial (Finsupp.single i 1) r :=
  rfl

/-- Decomposition of `f : multiReesAlgebra L` over its polynomial support. -/
theorem as_sum_support {L : ι → Ideal R} (f : multiReesAlgebra L) :
    f = ∑ ν ∈ (f : MvPolynomial ι R).support, single (coeff_mem f ν) := by
  ext1; rw [AddSubmonoidClass.coe_finsetSum]; simp_rw [coe_single]
  exact (f : MvPolynomial ι R).as_sum

end BasicAPI

/-! ### Natural `(ι →₀ ℕ)`-grading of `multiReesAlgebra L` -/

section NaturalGrading

variable {R : Type u} {ι : Type v} [CommSemiring R]

/-- Homogeneous degree-`ν` submodule `{r t^ν | r ∈ idealPow L ν}` of `multiReesAlgebra L`. -/
@[expose] def grade (L : ι → Ideal R) (ν : ι →₀ ℕ) : Submodule R (multiReesAlgebra L) :=
  Submodule.comap (multiReesAlgebra L).val.toLinearMap
    (Submodule.map (MvPolynomial.monomial ν) (idealPow L ν))

lemma grade_def (L : ι → Ideal R) (ν : ι →₀ ℕ) :
    grade L ν = Submodule.comap (multiReesAlgebra L).val.toLinearMap
      (Submodule.map (MvPolynomial.monomial ν) (idealPow L ν)) := rfl

/-- Membership in `grade L ν` means being `MvPolynomial.monomial ν r` with `r ∈ idealPow L ν`. -/
theorem mem_grade_iff {L : ι → Ideal R} {ν : ι →₀ ℕ} {f : multiReesAlgebra L} :
    f ∈ grade L ν ↔ ∃ r ∈ idealPow L ν, MvPolynomial.monomial ν r = (f : MvPolynomial ι R) := by
  simp [grade]

/-- An element `f` lies in `grade L ν` iff it equals its own `ν`-th homogeneous monomial. -/
theorem mem_grade_iff_single_coeff {L : ι → Ideal R} {ν : ι →₀ ℕ} {f : multiReesAlgebra L} :
    f ∈ grade L ν ↔ single (coeff_mem f ν) = f := by
  rw [mem_grade_iff]
  refine ⟨?_, fun h ↦ ⟨(f : MvPolynomial ι R).coeff ν, coeff_mem f ν, congrArg Subtype.val h⟩⟩
  rintro ⟨r, _, hfr⟩
  have hc : (f : MvPolynomial ι R).coeff ν = r := by
    rw [← hfr, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  exact Subtype.ext (by rw [coe_single, hc, hfr])

@[simp]
theorem single_mem_grade {L : ι → Ideal R} {ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν) :
    single hr ∈ grade L ν := mem_grade_iff.mpr ⟨r, hr, rfl⟩

@[simp]
theorem monomialDegOne_mem_grade (L : ι → Ideal R) (i : ι) {r : R} (hr : r ∈ L i) :
    monomialDegOne L i hr ∈ grade L (Finsupp.single i 1) := single_mem_grade _

/-- Away from multidegree `ν`, all polynomial coefficients of an element of `grade L ν` vanish. -/
theorem coeff_eq_zero_of_mem_grade {L : ι → Ideal R} {μ ν : ι →₀ ℕ} {f : multiReesAlgebra L}
    (hf : f ∈ grade L ν) (hμν : μ ≠ ν) : (f : MvPolynomial ι R).coeff μ = 0 := by
  have heq := congrArg (fun g : multiReesAlgebra L ↦ (g : MvPolynomial ι R).coeff μ)
    (mem_grade_iff_single_coeff.mp hf)
  rw [← heq, coeff_single_of_ne (coeff_mem f ν) hμν]

/-- The homogeneous submodules `grade L` form a `(ι →₀ ℕ)`-graded multiplicative family. -/
instance instGradedMonoidGrade (L : ι → Ideal R) : SetLike.GradedMonoid (grade L) where
  one_mem := mem_grade_iff.mpr ⟨1, one_mem_idealPow_zero L, rfl⟩
  mul_mem μ ν f g hf hg := by
    obtain ⟨a, ha, hfa⟩ := mem_grade_iff.mp hf; obtain ⟨b, hb, hgb⟩ := mem_grade_iff.mp hg
    exact mem_grade_iff.mpr ⟨a * b, SetLike.mul_mem_graded ha hb, by
      rw [Subalgebra.coe_mul, ← hfa, ← hgb, MvPolynomial.monomial_mul_monomial]⟩

private def gradeComponent (L : ι → Ideal R) (ν : ι →₀ ℕ) (f : multiReesAlgebra L) : grade L ν :=
  ⟨single (coeff_mem f ν), single_mem_grade (coeff_mem f ν)⟩

private lemma gradeComponent_add (L : ι → Ideal R) (ν : ι →₀ ℕ) (f g : multiReesAlgebra L) :
    gradeComponent L ν (f + g) = gradeComponent L ν f + gradeComponent L ν g := by
  ext1; ext1; simp [gradeComponent, AddMonoidAlgebra.coeff_add]

private lemma gradeComponent_of_mem [DecidableEq ι] {L : ι → Ideal R} {μ ν : ι →₀ ℕ}
    {f : multiReesAlgebra L} (hf : f ∈ grade L μ) :
    gradeComponent L ν f = if h : μ = ν then h ▸ ⟨f, hf⟩ else 0 := by
  split_ifs with h
  · subst h; exact Subtype.ext (mem_grade_iff_single_coeff.mp hf)
  · ext1; ext1; simp [gradeComponent, coeff_eq_zero_of_mem_grade hf (Ne.symm h)]

private def decomposeAux [DecidableEq ι] (L : ι → Ideal R) (f : multiReesAlgebra L) :
    ⨁ ν : ι →₀ ℕ, grade L ν :=
  ∑ ν ∈ (f : MvPolynomial ι R).support, DirectSum.of (fun ν ↦ grade L ν) ν (gradeComponent L ν f)

private lemma decomposeAux_apply [DecidableEq ι] (L : ι → Ideal R) (f : multiReesAlgebra L)
    (ν : ι →₀ ℕ) : decomposeAux L f ν = gradeComponent L ν f := by
  classical
  rw [decomposeAux, DFinsupp.finsetSum_apply]; simp_rw [DirectSum.of_apply]
  rw [Finset.sum_dite_eq']; split_ifs with h
  · rfl
  · ext1; ext1; simp [gradeComponent, MvPolynomial.notMem_support_iff.mp h]

private lemma coe_decomposeAux [DecidableEq ι] (L : ι → Ideal R) (f : multiReesAlgebra L) :
    DirectSum.coeAddMonoidHom (grade L) (decomposeAux L f) = f := by
  rw [decomposeAux, map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]; exact (as_sum_support f).symm

private lemma decomposeAux_coe [DecidableEq ι] (L : ι → Ideal R) (x : ⨁ ν : ι →₀ ℕ, grade L ν) :
    decomposeAux L (DirectSum.coeAddMonoidHom (grade L) x) = x := by
  ext ν : 1; rw [decomposeAux_apply]
  induction x using DirectSum.induction_on with
  | zero => ext1; ext1; simp [gradeComponent]
  | of _ y => rw [DirectSum.coeAddMonoidHom_of, gradeComponent_of_mem y.property,
    DirectSum.of_apply]
  | add _ _ hx hy => rw [map_add, gradeComponent_add, hx, hy, DFinsupp.add_apply]

/-- `multiReesAlgebra L` is the internal `(ι →₀ ℕ)`-graded direct sum of `grade L ν`. -/
theorem isInternal_grade [DecidableEq ι] (L : ι → Ideal R) : DirectSum.IsInternal (grade L) :=
  Function.bijective_iff_has_inverse.mpr ⟨decomposeAux L, decomposeAux_coe L, coe_decomposeAux L⟩

/-- Internal `(ι →₀ ℕ)`-graded `R`-algebra structure on `multiReesAlgebra L`. -/
instance gradedAlgebra [DecidableEq ι] (L : ι → Ideal R) : GradedAlgebra (grade L) :=
  (isInternal_grade L).gradedAlgebra

@[simp]
theorem coe_decompose_grade_apply [DecidableEq ι] (L : ι → Ideal R) (f : multiReesAlgebra L)
    (ν : ι →₀ ℕ) :
    ((DirectSum.decompose (grade L) f ν : multiReesAlgebra L) : MvPolynomial ι R) =
      MvPolynomial.monomial ν ((f : MvPolynomial ι R).coeff ν) := by
  rw [show DirectSum.decompose (grade L) f = decomposeAux L f from (isInternal_grade L).1
    (by rw [coe_decomposeAux]; exact (DirectSum.decompose (grade L)).symm_apply_apply f),
    decomposeAux_apply]; rfl

private lemma zero_grade_left_inv {L : ι → Ideal R} {f : multiReesAlgebra L} (hf : f ∈ grade L 0) :
    algebraMap R (multiReesAlgebra L) ((f : MvPolynomial ι R).coeff 0) = f := by
  obtain ⟨r, -, hr⟩ := mem_grade_iff.mp hf
  have hc : (f : MvPolynomial ι R).coeff 0 = r := by
    simp [← hr, ← MvPolynomial.single_eq_monomial]
  ext1; rw [Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.C_apply, hc, hr]

private lemma zero_grade_map_mul {L : ι → Ideal R} {f g : multiReesAlgebra L}
    (hf : f ∈ grade L 0) (hg : g ∈ grade L 0) :
    ((f * g : multiReesAlgebra L) : MvPolynomial ι R).coeff 0 =
      (f : MvPolynomial ι R).coeff 0 * (g : MvPolynomial ι R).coeff 0 := by
  obtain ⟨a, _, ha⟩ := mem_grade_iff.mp hf; obtain ⟨b, _, hb⟩ := mem_grade_iff.mp hg
  rw [Subalgebra.coe_mul, ← ha, ← hb, MvPolynomial.monomial_mul_monomial, zero_add]
  simp [← MvPolynomial.single_eq_monomial]

/-- The degree-zero piece `grade L 0` is canonically `R`-algebra isomorphic to `R`. -/
@[expose] def gradeZeroEquiv (L : ι → Ideal R) : grade L 0 ≃ₐ[R] R where
  toFun x := ((x : multiReesAlgebra L) : MvPolynomial ι R).coeff 0
  invFun r := algebraMap R (grade L 0) r
  left_inv x := by exact Subtype.ext (zero_grade_left_inv x.property)
  right_inv r := by simp [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  map_mul' x y := by exact zero_grade_map_mul x.property y.property
  map_add' x y := by simp [AddMonoidAlgebra.coeff_add]
  map_smul' r x := by simp

@[simp, grind =]
theorem gradeZeroEquiv_apply (L : ι → Ideal R) (x : grade L 0) :
    gradeZeroEquiv L x = ((x : multiReesAlgebra L) : MvPolynomial ι R).coeff 0 := rfl

@[simp, grind =]
theorem gradeZeroEquiv_symm_apply (L : ι → Ideal R) (r : R) :
    (gradeZeroEquiv L).symm r = algebraMap R (grade L 0) r := rfl

/-- Coercion of `(gradeZeroEquiv L).symm r` to `MvPolynomial ι R` is `MvPolynomial.C r`. -/
theorem coe_gradeZeroEquiv_symm (L : ι → Ideal R) (r : R) :
    (((gradeZeroEquiv L).symm r : multiReesAlgebra L) : MvPolynomial ι R) = MvPolynomial.C r := rfl

end NaturalGrading

/-! ### Extended `(ι →₀ ℤ)`-grading of `multiReesAlgebra L` -/

section IntegerGrading

variable {R : Type u} {ι : Type v} [CommSemiring R]

/-- Canonical additive embedding `(ι →₀ ℕ) →+ (ι →₀ ℤ)` induced by `ℕ ↪ ℤ`. -/
@[expose] def natToIntHom : (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

@[simp, grind =]
theorem natToIntHom_apply (ν : ι →₀ ℕ) (i : ι) : natToIntHom ν i = (ν i : ℤ) := rfl

/-- The canonical embedding `natToIntHom` is injective. -/
theorem natToIntHom_injective : Function.Injective (natToIntHom (ι := ι)) :=
  Finsupp.mapRange_injective _ Nat.cast_zero fun _ _ h ↦ Int.ofNat.inj h

/-- Every coordinate of `natToIntHom ν` is nonnegative. -/
theorem nonneg_natToIntHom (ν : ι →₀ ℕ) (i : ι) : 0 ≤ natToIntHom ν i := Int.natCast_nonneg (ν i)

/-- Coordinatewise truncation `(ι →₀ ℤ) → (ι →₀ ℕ)` via `Int.toNat`. -/
@[expose] def intToNatTrunc (d : ι →₀ ℤ) : ι →₀ ℕ := d.mapRange Int.toNat rfl

@[simp, grind =]
theorem intToNatTrunc_apply (d : ι →₀ ℤ) (i : ι) : intToNatTrunc d i = (d i).toNat := rfl

@[simp]
theorem intToNatTrunc_natToIntHom (ν : ι →₀ ℕ) : intToNatTrunc (natToIntHom ν) = ν := by ext; simp

/-- On coordinatewise nonnegative integer multidegrees, `natToIntHom ∘ intToNatTrunc` is the
identity. -/
theorem natToIntHom_intToNatTrunc {d : ι →₀ ℤ} (hd : ∀ i, 0 ≤ d i) :
    natToIntHom (intToNatTrunc d) = d := by ext i; exact Int.toNat_of_nonneg (hd i)

@[simp]
theorem intToNatTrunc_zero : intToNatTrunc (0 : ι →₀ ℤ) = 0 := by ext; simp

/-- On coordinatewise nonnegative integer multidegrees, `intToNatTrunc` is additive. -/
theorem intToNatTrunc_add {d₁ d₂ : ι →₀ ℤ} (h₁ : ∀ i, 0 ≤ d₁ i) (h₂ : ∀ i, 0 ≤ d₂ i) :
    intToNatTrunc (d₁ + d₂) = intToNatTrunc d₁ + intToNatTrunc d₂ := by
  ext i; simp [Int.toNat_add (h₁ i) (h₂ i)]

/-- The `(ι →₀ ℤ)`-graded piece `intGrading L d` of `multiReesAlgebra L`, supported on nonnegative
multidegrees `∀ i, 0 ≤ d i` and `⊥` elsewhere. -/
@[expose] def intGrading (L : ι → Ideal R) (d : ι →₀ ℤ) : Submodule R (multiReesAlgebra L) :=
  ⨆ (_ : ∀ i, 0 ≤ d i), grade L (intToNatTrunc d)

lemma intGrading_def (L : ι → Ideal R) (d : ι →₀ ℤ) :
    intGrading L d = ⨆ (_ : ∀ i, 0 ≤ d i), grade L (intToNatTrunc d) := rfl

/-- On a coordinatewise nonnegative multidegree `d`, `intGrading L d` equals
`grade L (intToNatTrunc d)`. -/
theorem intGrading_of_nonneg (L : ι → Ideal R) {d : ι →₀ ℤ} (hd : ∀ i, 0 ≤ d i) :
    intGrading L d = grade L (intToNatTrunc d) := iSup_pos hd

@[simp, grind =]
theorem intGrading_natToInt (L : ι → Ideal R) (ν : ι →₀ ℕ) :
    intGrading L (natToIntHom ν) = grade L ν := by
  rw [intGrading_of_nonneg L (nonneg_natToIntHom ν), intToNatTrunc_natToIntHom]

/-- Whenever `d : ι →₀ ℤ` has a negative coordinate, `intGrading L d = ⊥`. -/
theorem intGrading_of_neg (L : ι → Ideal R) {d : ι →₀ ℤ} (hd : ∃ i, d i < 0) :
    intGrading L d = ⊥ := iSup_neg fun h ↦ let ⟨i, hi⟩ := hd; absurd (h i) (not_le_of_gt hi)

@[simp]
theorem intGrading_zero (L : ι → Ideal R) : intGrading L 0 = grade L 0 := by
  rw [← map_zero (natToIntHom (ι := ι)), intGrading_natToInt]

/-- Characterization of membership in `intGrading L d`. -/
theorem mem_intGrading_iff {L : ι → Ideal R} {d : ι →₀ ℤ} {f : multiReesAlgebra L} :
    f ∈ intGrading L d ↔ f = 0 ∨ ∃ ν : ι →₀ ℕ, natToIntHom ν = d ∧ f ∈ grade L ν := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · by_cases hd : ∀ i, 0 ≤ d i
    · rw [intGrading_of_nonneg L hd] at hf
      exact Or.inr ⟨intToNatTrunc d, natToIntHom_intToNatTrunc hd, hf⟩
    · rw [intGrading_def, iSup_neg hd] at hf; exact Or.inl hf
  · rintro (rfl | ⟨ν, rfl, hf⟩)
    · exact zero_mem _
    · rwa [intGrading_natToInt]

/-- Membership in `intGrading L d` reduces to `grade L (intToNatTrunc d)` when `d` is
coordinatewise nonnegative. -/
theorem mem_intGrading_iff_of_nonneg {L : ι → Ideal R} {d : ι →₀ ℤ} (hd : ∀ i, 0 ≤ d i)
    {f : multiReesAlgebra L} :
    f ∈ intGrading L d ↔ f ∈ grade L (intToNatTrunc d) := by rw [intGrading_of_nonneg L hd]

/-- A homogeneous monomial `single hr` lies in `intGrading L (natToIntHom ν)`. -/
theorem single_mem_intGrading {L : ι → Ideal R} {ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν) :
    single hr ∈ intGrading L (natToIntHom ν) := by
  rw [intGrading_natToInt]; exact single_mem_grade hr

/-- A degree-one generator `monomialDegOne L i hr` lies in
`intGrading L (natToIntHom (Finsupp.single i 1))`. -/
theorem monomialDegOne_mem_intGrading (L : ι → Ideal R) (i : ι) {r : R} (hr : r ∈ L i) :
    monomialDegOne L i hr ∈ intGrading L (natToIntHom (Finsupp.single i 1)) :=
  single_mem_intGrading _

/-- The `(ι →₀ ℤ)`-indexed family `intGrading L` is a graded multiplicative family. -/
instance instGradedMonoidIntGrading (L : ι → Ideal R) : SetLike.GradedMonoid (intGrading L) where
  one_mem := intGrading_zero L ▸ SetLike.GradedOne.one_mem
  mul_mem d₁ d₂ f g hf hg := by
    by_cases h₁ : ∀ i, 0 ≤ d₁ i
    · by_cases h₂ : ∀ i, 0 ≤ d₂ i
      · have h₁₂ : ∀ i, 0 ≤ (d₁ + d₂) i := fun i ↦ add_nonneg (h₁ i) (h₂ i)
        rw [intGrading_of_nonneg L h₁] at hf; rw [intGrading_of_nonneg L h₂] at hg
        rw [intGrading_of_nonneg L h₁₂, intToNatTrunc_add h₁ h₂]
        exact SetLike.mul_mem_graded hf hg
      · rw [intGrading_def, iSup_neg h₂] at hg
        rw [(Submodule.mem_bot R).mp hg, mul_zero]; exact zero_mem _
    · rw [intGrading_def, iSup_neg h₁] at hf
      rw [(Submodule.mem_bot R).mp hf, zero_mul]; exact zero_mem _

private def toIntDS [DecidableEq ι] (L : ι → Ideal R) :
    (⨁ ν : ι →₀ ℕ, grade L ν) →+ (⨁ d : ι →₀ ℤ, intGrading L d) :=
  DirectSum.toAddMonoid fun ν ↦ (DirectSum.of (fun d ↦ intGrading L d) (natToIntHom ν)).comp
    ⟨⟨fun x ↦ ⟨x.val, (intGrading_natToInt L ν).symm ▸ x.property⟩, rfl⟩, fun _ _ ↦ rfl⟩

private def toNatDS [DecidableEq ι] (L : ι → Ideal R) :
    (⨁ d : ι →₀ ℤ, intGrading L d) →+ (⨁ ν : ι →₀ ℕ, grade L ν) := by
  classical
  exact DirectSum.toAddMonoid fun d ↦ if hd : ∀ i, 0 ≤ d i then
    (DirectSum.of (fun ν ↦ grade L ν) (intToNatTrunc d)).comp
      ⟨⟨fun x ↦ ⟨x.val, (intGrading_of_nonneg L hd) ▸ x.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  else 0

private lemma coe_toIntDS [DecidableEq ι] (L : ι → Ideal R) (x : ⨁ ν : ι →₀ ℕ, grade L ν) :
    DirectSum.coeAddMonoidHom (intGrading L) (toIntDS L x) =
      DirectSum.coeAddMonoidHom (grade L) x := by
  induction x using DirectSum.induction_on with
  | zero => simp | of _ _ => simp [toIntDS] | add _ _ hx hy => simp [map_add, hx, hy]

private lemma directSum_of_congr {κ M : Type*} [DecidableEq κ] [AddCommMonoid M] [Module R M]
    {A : κ → Submodule R M} {i j : κ} (hij : i = j) {a : A i} {b : A j} (hab : (a : M) = b) :
    DirectSum.of (fun k ↦ A k) i a = DirectSum.of (fun k ↦ A k) j b := by
  subst hij; congr 1; exact Subtype.ext hab

private lemma toNatDS_toIntDS [DecidableEq ι] (L : ι → Ideal R) (x : ⨁ ν : ι →₀ ℕ, grade L ν) :
    toNatDS L (toIntDS L x) = x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp | add _ _ hx hy => simp [map_add, hx, hy]
  | of ν _ =>
    simp only [toIntDS, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, toNatDS]; split_ifs with hd
    · simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact directSum_of_congr (intToNatTrunc_natToIntHom ν) rfl
    · exact absurd (nonneg_natToIntHom ν) hd

private lemma toIntDS_toNatDS [DecidableEq ι] (L : ι → Ideal R) (y : ⨁ d : ι →₀ ℤ, intGrading L d) :
    toIntDS L (toNatDS L y) = y := by
  classical
  induction y using DirectSum.induction_on with
  | zero => simp | add _ _ hx hy => simp [map_add, hx, hy]
  | of d z =>
    by_cases hd : ∀ i, 0 ≤ d i
    · simp only [toNatDS, DirectSum.toAddMonoid_of]; split_ifs
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, toIntDS, DirectSum.toAddMonoid_of]
      exact directSum_of_congr (natToIntHom_intToNatTrunc hd) rfl
    · have hz0 : z = 0 :=
        Subtype.ext ((Submodule.mem_bot R).mp (((intGrading_def L d).trans
          (iSup_neg hd)) ▸ z.property))
      subst hz0; simp

private lemma coe_toIntDS_natToInt [DecidableEq ι] (L : ι → Ideal R)
    (x : ⨁ ν : ι →₀ ℕ, grade L ν) (ν : ι →₀ ℕ) :
    (toIntDS L x (natToIntHom ν) : multiReesAlgebra L) = (x ν : multiReesAlgebra L) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | of μ _ =>
    simp only [toIntDS, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hμν : μ = ν
    · subst hμν; simp [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hμν (natToIntHom_injective h.symm)),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hμν)]; rfl

/-- `multiReesAlgebra L` is the internal `(ι →₀ ℤ)`-graded direct sum of `intGrading L d`. -/
theorem isInternal_intGrading [DecidableEq ι] (L : ι → Ideal R) :
    DirectSum.IsInternal (intGrading L) := by
  have hbij : Function.Bijective (toIntDS L) :=
    Function.bijective_iff_has_inverse.mpr ⟨toNatDS L, toNatDS_toIntDS L, toIntDS_toNatDS L⟩
  refine (Function.Bijective.of_comp_iff (DirectSum.coeAddMonoidHom (intGrading L)) hbij).mp ?_
  rw [show DirectSum.coeAddMonoidHom (intGrading L) ∘ toIntDS L =
    DirectSum.coeAddMonoidHom (grade L) from funext (coe_toIntDS L)]
  exact isInternal_grade L

/-- Internal `(ι →₀ ℤ)`-graded `R`-algebra structure on `multiReesAlgebra L`. -/
instance intGradedAlgebra [DecidableEq ι] (L : ι → Ideal R) :
    GradedAlgebra (intGrading L) :=
  (isInternal_intGrading L).gradedAlgebra

@[simp]
theorem coe_decompose_intGrading_natToInt [DecidableEq ι] (L : ι → Ideal R)
    (f : multiReesAlgebra L) (ν : ι →₀ ℕ) :
    ((DirectSum.decompose (intGrading L) f (natToIntHom ν) : multiReesAlgebra L) :
        MvPolynomial ι R) = MvPolynomial.monomial ν ((f : MvPolynomial ι R).coeff ν) := by
  have hdec : DirectSum.decompose (intGrading L) f = toIntDS L (DirectSum.decompose (grade L) f) :=
    (isInternal_intGrading L).1 <| by
      rw [coe_toIntDS]; exact ((DirectSum.decompose (intGrading L)).symm_apply_apply f).trans
        ((DirectSum.decompose (grade L)).symm_apply_apply f).symm
  rw [hdec, coe_toIntDS_natToInt, coe_decompose_grade_apply]

/-- Homogeneous components of `f` under `intGrading L` vanish at any degree with a negative
coordinate. -/
theorem coe_decompose_intGrading_of_neg [DecidableEq ι] (L : ι → Ideal R)
    (f : multiReesAlgebra L) {d : ι →₀ ℤ} (hd : ∃ i, d i < 0) :
    (DirectSum.decompose (intGrading L) f d : multiReesAlgebra L) = 0 :=
  (Submodule.mem_bot R).mp (intGrading_of_neg L hd ▸ (DirectSum.decompose
    (intGrading L) f d).property)

/-- The degree-zero piece `intGrading L 0` is canonically `R`-algebra isomorphic to `R`. -/
@[expose] def intGradingZeroEquiv (L : ι → Ideal R) : intGrading L 0 ≃ₐ[R] R where
  toFun x := ((x : multiReesAlgebra L) : MvPolynomial ι R).coeff 0
  invFun r := algebraMap R (intGrading L 0) r
  left_inv x := by exact Subtype.ext (zero_grade_left_inv (intGrading_zero L ▸ x.property))
  right_inv r := by simp [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  map_mul' x y := by
    exact zero_grade_map_mul (intGrading_zero L ▸ x.property) (intGrading_zero L ▸ y.property)
  map_add' x y := by simp [AddMonoidAlgebra.coeff_add]
  map_smul' r x := by simp

@[simp, grind =]
theorem intGradingZeroEquiv_apply (L : ι → Ideal R) (x : intGrading L 0) :
    intGradingZeroEquiv L x = ((x : multiReesAlgebra L) : MvPolynomial ι R).coeff 0 := rfl

@[simp, grind =]
theorem intGradingZeroEquiv_symm_apply (L : ι → Ideal R) (r : R) :
    (intGradingZeroEquiv L).symm r = algebraMap R (intGrading L 0) r := rfl

/-- Coercion of `(intGradingZeroEquiv L).symm r` to `MvPolynomial ι R` is `MvPolynomial.C r`. -/
theorem coe_intGradingZeroEquiv_symm (L : ι → Ideal R) (r : R) :
    (((intGradingZeroEquiv L).symm r : multiReesAlgebra L) : MvPolynomial ι R) =
      MvPolynomial.C r := rfl

end IntegerGrading

/-! ### Compatibility with `HomogeneousLocalization` -/

section HomogeneousLocalizationZeroCompat

variable {R : Type u} {ι : Type v} [CommRing R] [DecidableEq ι]

/-- Compatibility of `HomogeneousLocalization.fromZeroRingHom` with `intGradingZeroEquiv`. -/
theorem fromZeroRingHom_comp_intGradingZeroEquiv_symm (L : ι → Ideal R)
    (P : Submonoid (multiReesAlgebra L)) :
    (HomogeneousLocalization.fromZeroRingHom (intGrading L) P).comp
        (intGradingZeroEquiv L).symm.toAlgHom.toRingHom =
      algebraMap R (HomogeneousLocalization (intGrading L) P) := rfl

/-- Pointwise compatibility of `HomogeneousLocalization.fromZeroRingHom` with
`(intGradingZeroEquiv L).symm`. -/
theorem fromZeroRingHom_intGradingZeroEquiv_symm (L : ι → Ideal R)
    (P : Submonoid (multiReesAlgebra L)) (r : R) :
    HomogeneousLocalization.fromZeroRingHom (intGrading L) P ((intGradingZeroEquiv L).symm r) =
      algebraMap R (HomogeneousLocalization (intGrading L) P) r := rfl

/-- Applying `HomogeneousLocalization.fromZeroRingHom` on `intGrading L 0` factors through
`intGradingZeroEquiv L` and `algebraMap`. -/
theorem fromZeroRingHom_eq_algebraMap_intGradingZeroEquiv (L : ι → Ideal R)
    (P : Submonoid (multiReesAlgebra L)) (x : intGrading L 0) :
    HomogeneousLocalization.fromZeroRingHom (intGrading L) P x =
      algebraMap R (HomogeneousLocalization (intGrading L) P) (intGradingZeroEquiv L x) :=
  (congrArg (HomogeneousLocalization.fromZeroRingHom (intGrading L) P)
    ((intGradingZeroEquiv L).symm_apply_apply x)).symm

/-- Compatibility of `HomogeneousLocalization.fromZeroRingHom` with `gradeZeroEquiv`. -/
theorem fromZeroRingHom_comp_gradeZeroEquiv_symm (L : ι → Ideal R)
    (P : Submonoid (multiReesAlgebra L)) :
    (HomogeneousLocalization.fromZeroRingHom (grade L) P).comp
        (gradeZeroEquiv L).symm.toAlgHom.toRingHom =
      algebraMap R (HomogeneousLocalization (grade L) P) := rfl

/-- Pointwise compatibility of `HomogeneousLocalization.fromZeroRingHom` with
`(gradeZeroEquiv L).symm`. -/
theorem fromZeroRingHom_gradeZeroEquiv_symm (L : ι → Ideal R)
    (P : Submonoid (multiReesAlgebra L)) (r : R) :
    HomogeneousLocalization.fromZeroRingHom (grade L) P ((gradeZeroEquiv L).symm r) =
      algebraMap R (HomogeneousLocalization (grade L) P) r := rfl

/-- Applying `HomogeneousLocalization.fromZeroRingHom` on `grade L 0` factors through
`gradeZeroEquiv L` and `algebraMap`. -/
theorem fromZeroRingHom_eq_algebraMap_gradeZeroEquiv (L : ι → Ideal R)
    (P : Submonoid (multiReesAlgebra L)) (x : grade L 0) :
    HomogeneousLocalization.fromZeroRingHom (grade L) P x =
      algebraMap R (HomogeneousLocalization (grade L) P) (gradeZeroEquiv L x) :=
  (congrArg (HomogeneousLocalization.fromZeroRingHom (grade L) P)
    ((gradeZeroEquiv L).symm_apply_apply x)).symm

end HomogeneousLocalizationZeroCompat

/-! ### Graded functoriality along ring and algebra homomorphisms -/

section SameBase

variable {R : Type u} {ι : Type v} [CommSemiring R]

/-- Pointwise ideal inclusion `L i ≤ L' i` induces `multiReesAlgebra L ≤ multiReesAlgebra L'`. -/
@[gcongr]
theorem mono {L L' : ι → Ideal R} (h : ∀ i, L i ≤ L' i) :
    multiReesAlgebra L ≤ multiReesAlgebra L' := fun _ hf ν ↦ idealPow_mono h ν (hf ν)

/-- Canonical `R`-algebra inclusion `multiReesAlgebra L →ₐ[R] multiReesAlgebra L'`. -/
@[expose] def inclusionAlgHom {L L' : ι → Ideal R} (h : ∀ i, L i ≤ L' i) :
    multiReesAlgebra L →ₐ[R] multiReesAlgebra L' := Subalgebra.inclusion (mono h)

@[simp, grind =]
theorem coe_inclusionAlgHom {L L' : ι → Ideal R} (h : ∀ i, L i ≤ L' i) (f : multiReesAlgebra L) :
    (inclusionAlgHom h f : MvPolynomial ι R) = (f : MvPolynomial ι R) := rfl

/-- Canonical `R`-algebra equivalence `multiReesAlgebra L ≃ₐ[R] multiReesAlgebra L'` for `L = L'`.
-/
@[expose] def congr {L L' : ι → Ideal R} (h : L = L') :
    multiReesAlgebra L ≃ₐ[R] multiReesAlgebra L' :=
  Subalgebra.equivOfEq _ _ (congrArg multiReesAlgebra h)

@[simp, grind =]
theorem coe_congr_apply {L L' : ι → Ideal R} (h : L = L') (f : multiReesAlgebra L) :
    (congr h f : MvPolynomial ι R) = (f : MvPolynomial ι R) := rfl

/-- Transport along `L = L'` as a `(ι →₀ ℕ)`-graded ring homomorphism. -/
@[expose] def congrGrade {L L' : ι → Ideal R} (h : L = L') : grade L →+*ᵍ grade L' where
  toRingHom := (congr h).toAlgHom.toRingHom
  map_mem {_ _} hf := h ▸ hf

/-- Transport along `L = L'` as a `(ι →₀ ℤ)`-graded ring homomorphism. -/
@[expose] def congrIntGrading {L L' : ι → Ideal R} (h : L = L') :
    intGrading L →+*ᵍ intGrading L' where
  toRingHom := (congr h).toAlgHom.toRingHom
  map_mem {_ _} hf := h ▸ hf

end SameBase

section RingHomMap

variable {R : Type u} {S : Type*} {ι : Type v} [CommSemiring R] [CommSemiring S]

/-- Coefficientwise mapping along `φ : R →+* S` sends `multiReesAlgebra L` into
`multiReesAlgebra (fun i ↦ (L i).map φ)`. -/
theorem map_mem (L : ι → Ideal R) (φ : R →+* S) (f : multiReesAlgebra L) :
    MvPolynomial.map φ (f : MvPolynomial ι R) ∈ multiReesAlgebra (fun i ↦ (L i).map φ) := by
  rw [mem_iff]; intro ν; rw [MvPolynomial.coeff_map, ← idealPow_map]
  exact Ideal.mem_map_of_mem φ (coeff_mem f ν)

/-- Ring homomorphism `multiReesAlgebra L →+* multiReesAlgebra (fun i ↦ (L i).map φ)` induced by
`φ : R →+* S`. -/
@[expose] def mapRingHom (L : ι → Ideal R) (φ : R →+* S) :
    multiReesAlgebra L →+* multiReesAlgebra (fun i ↦ (L i).map φ) where
  toFun f := ⟨MvPolynomial.map φ (f : MvPolynomial ι R), map_mem L φ f⟩
  map_one' := Subtype.ext (map_one (MvPolynomial.map φ))
  map_mul' _ _ := Subtype.ext (map_mul (MvPolynomial.map φ) _ _)
  map_zero' := Subtype.ext (map_zero (MvPolynomial.map φ))
  map_add' _ _ := Subtype.ext (map_add (MvPolynomial.map φ) _ _)

@[simp, grind =]
theorem coe_mapRingHom_apply (L : ι → Ideal R) (φ : R →+* S) (f : multiReesAlgebra L) :
    (mapRingHom L φ f : MvPolynomial ι S) = MvPolynomial.map φ (f : MvPolynomial ι R) := rfl

@[simp, grind =]
theorem mapRingHom_single (L : ι → Ideal R) (φ : R →+* S) {ν : ι →₀ ℕ} {r : R}
    (hr : r ∈ idealPow L ν) :
    mapRingHom L φ (single hr) = single (idealPow_map L φ ν ▸ Ideal.mem_map_of_mem φ hr) := by
  ext1; rw [coe_mapRingHom_apply, coe_single, coe_single, MvPolynomial.map_monomial]

@[simp, grind =]
theorem mapRingHom_monomialDegOne (L : ι → Ideal R) (φ : R →+* S) (i : ι) {r : R}
    (hr : r ∈ L i) :
    mapRingHom L φ (monomialDegOne L i hr) =
      monomialDegOne (fun j ↦ (L j).map φ) i (Ideal.mem_map_of_mem φ hr) := by
  ext1; rw [coe_mapRingHom_apply, coe_monomialDegOne, coe_monomialDegOne, MvPolynomial.map_monomial]

@[simp]
theorem mapRingHom_algebraMap (L : ι → Ideal R) (φ : R →+* S) (r : R) :
    mapRingHom L φ (algebraMap R (multiReesAlgebra L) r) =
      algebraMap S (multiReesAlgebra fun i ↦ (L i).map φ) (φ r) := by ext1; simp

/-- `mapRingHom L φ` preserves the natural `(ι →₀ ℕ)`-grading. -/
theorem mapRingHom_mem_grade (L : ι → Ideal R) (φ : R →+* S) {ν : ι →₀ ℕ}
    {f : multiReesAlgebra L} (hf : f ∈ grade L ν) :
    mapRingHom L φ f ∈ grade (fun i ↦ (L i).map φ) ν := by
  obtain ⟨r, hr, hrf⟩ := mem_grade_iff.mp hf
  refine mem_grade_iff.mpr ⟨φ r, idealPow_map L φ ν ▸ Ideal.mem_map_of_mem φ hr, ?_⟩
  rw [coe_mapRingHom_apply, ← hrf, MvPolynomial.map_monomial]

/-- `mapRingHom L φ` preserves the extended `(ι →₀ ℤ)`-grading. -/
theorem mapRingHom_mem_intGrading (L : ι → Ideal R) (φ : R →+* S) {d : ι →₀ ℤ}
    {f : multiReesAlgebra L} (hf : f ∈ intGrading L d) :
    mapRingHom L φ f ∈ intGrading (fun i ↦ (L i).map φ) d := by
  by_cases hd : ∀ i, 0 ≤ d i
  · rw [mem_intGrading_iff_of_nonneg hd] at hf ⊢; exact mapRingHom_mem_grade L φ hf
  · rw [intGrading_def, iSup_neg hd] at hf
    rw [(Submodule.mem_bot R).mp hf, map_zero]; exact zero_mem _

/-- Graded ring homomorphism `intGrading L →+*ᵍ intGrading (fun i ↦ (L i).map φ)`. -/
@[expose] def mapGradedRingHom (L : ι → Ideal R) (φ : R →+* S) :
    intGrading L →+*ᵍ intGrading (fun i ↦ (L i).map φ) where
  toRingHom := mapRingHom L φ
  map_mem := mapRingHom_mem_intGrading L φ

/-- Graded ring homomorphism `grade L →+*ᵍ grade (fun i ↦ (L i).map φ)`. -/
@[expose] def mapGradeGradedRingHom (L : ι → Ideal R) (φ : R →+* S) :
    grade L →+*ᵍ grade (fun i ↦ (L i).map φ) where
  toRingHom := mapRingHom L φ
  map_mem := mapRingHom_mem_grade L φ

@[simp, grind =]
theorem mapGradedRingHom_apply (L : ι → Ideal R) (φ : R →+* S) (f : multiReesAlgebra L) :
    mapGradedRingHom L φ f = mapRingHom L φ f := rfl

@[simp, grind =]
theorem mapGradeGradedRingHom_apply (L : ι → Ideal R) (φ : R →+* S) (f : multiReesAlgebra L) :
    mapGradeGradedRingHom L φ f = mapRingHom L φ f := rfl

/-- Underlying polynomial identity law for `mapRingHom L (RingHom.id R)`. -/
theorem coe_mapRingHom_id (L : ι → Ideal R) (f : multiReesAlgebra L) :
    (mapRingHom L (RingHom.id R) f : MvPolynomial ι R) = (f : MvPolynomial ι R) :=
  MvPolynomial.map_id (f : MvPolynomial ι R)

/-- Functorial identity law for `mapRingHom` via `congr`. -/
theorem congr_comp_mapRingHom_id (L : ι → Ideal R) :
    (congr (funext fun i ↦ Ideal.map_id (L i))).toRingHom.comp (mapRingHom L (RingHom.id R)) =
      RingHom.id (multiReesAlgebra L) := RingHom.ext fun f ↦ Subtype.ext (coe_mapRingHom_id L f)

/-- Functorial identity law for `mapGradedRingHom` via `congrIntGrading`. -/
theorem congr_comp_mapGradedRingHom_id (L : ι → Ideal R) :
    (congrIntGrading (funext fun i ↦ Ideal.map_id (L i))).comp
        (mapGradedRingHom L (RingHom.id R)) = GradedRingHom.id (intGrading L) :=
  GradedRingHom.ext fun f ↦ Subtype.ext (coe_mapRingHom_id L f)

/-- Functorial identity law for `mapGradeGradedRingHom` via `congrGrade`. -/
theorem congr_comp_mapGradeGradedRingHom_id (L : ι → Ideal R) :
    (congrGrade (funext fun i ↦ Ideal.map_id (L i))).comp
        (mapGradeGradedRingHom L (RingHom.id R)) = GradedRingHom.id (grade L) :=
  GradedRingHom.ext fun f ↦ Subtype.ext (coe_mapRingHom_id L f)

section Comp

variable {T : Type*} [CommSemiring T]

/-- Underlying polynomial composition law for `mapRingHom`. -/
theorem coe_mapRingHom_comp (L : ι → Ideal R) (φ : R →+* S) (ψ : S →+* T)
    (f : multiReesAlgebra L) :
    (mapRingHom (fun i ↦ (L i).map φ) ψ (mapRingHom L φ f) : MvPolynomial ι T) =
      (mapRingHom L (ψ.comp φ) f : MvPolynomial ι T) := by
  rw [coe_mapRingHom_apply, coe_mapRingHom_apply, coe_mapRingHom_apply, MvPolynomial.map_map]

/-- Functorial composition law for `mapRingHom` via `congr`. -/
theorem congr_comp_mapRingHom_comp (L : ι → Ideal R) (φ : R →+* S) (ψ : S →+* T) :
    (congr (funext fun i ↦ Ideal.map_map (I := L i) φ ψ)).toRingHom.comp
        ((mapRingHom (fun i ↦ (L i).map φ) ψ).comp (mapRingHom L φ)) =
      mapRingHom L (ψ.comp φ) := RingHom.ext fun f ↦ Subtype.ext (coe_mapRingHom_comp L φ ψ f)

/-- Functorial composition law for `mapGradedRingHom` via `congrIntGrading`. -/
theorem congr_comp_mapGradedRingHom_comp (L : ι → Ideal R) (φ : R →+* S) (ψ : S →+* T) :
    (congrIntGrading (funext fun i ↦ Ideal.map_map (I := L i) φ ψ)).comp
        ((mapGradedRingHom (fun i ↦ (L i).map φ) ψ).comp (mapGradedRingHom L φ)) =
      mapGradedRingHom L (ψ.comp φ) :=
  GradedRingHom.ext fun f ↦ Subtype.ext (coe_mapRingHom_comp L φ ψ f)

/-- Functorial composition law for `mapGradeGradedRingHom` via `congrGrade`. -/
theorem congr_comp_mapGradeGradedRingHom_comp (L : ι → Ideal R) (φ : R →+* S) (ψ : S →+* T) :
    (congrGrade (funext fun i ↦ Ideal.map_map (I := L i) φ ψ)).comp
        ((mapGradeGradedRingHom (fun i ↦ (L i).map φ) ψ).comp (mapGradeGradedRingHom L φ)) =
      mapGradeGradedRingHom L (ψ.comp φ) :=
  GradedRingHom.ext fun f ↦ Subtype.ext (coe_mapRingHom_comp L φ ψ f)

end Comp

end RingHomMap

section AlgHomMap

variable {R : Type u} {ι : Type v} [CommSemiring R]

/-- Induced `R`-algebra homomorphism
`multiReesAlgebra L →ₐ[R] multiReesAlgebra (fun i ↦ (L i).map (algebraMap R S))`. -/
@[expose] def mapAlgHom (L : ι → Ideal R) (S : Type*) [CommSemiring S] [Algebra R S] :
    multiReesAlgebra L →ₐ[R] multiReesAlgebra (fun i ↦ (L i).map (algebraMap R S)) where
  __ := mapRingHom L (algebraMap R S)
  commutes' _ := Subtype.ext (by simp)

@[simp, grind =]
theorem coe_mapAlgHom_apply (L : ι → Ideal R) (S : Type*) [CommSemiring S] [Algebra R S]
    (f : multiReesAlgebra L) :
    (mapAlgHom L S f : MvPolynomial ι S) =
      MvPolynomial.map (algebraMap R S) (f : MvPolynomial ι R) := rfl

@[simp, grind =]
theorem mapAlgHom_single (L : ι → Ideal R) (S : Type*) [CommSemiring S] [Algebra R S]
    {ν : ι →₀ ℕ} {r : R} (hr : r ∈ idealPow L ν) :
    mapAlgHom L S (single hr) =
      single (idealPow_map L (algebraMap R S) ν ▸ Ideal.mem_map_of_mem (algebraMap R S) hr) :=
  mapRingHom_single L (algebraMap R S) hr

/-- Induced graded `R`-algebra homomorphism on `intGrading L` along `Algebra R S`. -/
@[expose] def mapGradedAlgHom [DecidableEq ι] (L : ι → Ideal R) (S : Type*) [CommSemiring S]
    [Algebra R S] :
    intGrading L →ₐᵍ[R]
      (fun d ↦ (intGrading (fun i ↦ (L i).map (algebraMap R S)) d).restrictScalars R) where
  __ := mapAlgHom L S
  map_mem hf := mapRingHom_mem_intGrading L (algebraMap R S) hf

/-- Induced graded `R`-algebra homomorphism on `grade L` along `Algebra R S`. -/
@[expose] def mapGradeGradedAlgHom [DecidableEq ι] (L : ι → Ideal R) (S : Type*) [CommSemiring S]
    [Algebra R S] :
    grade L →ₐᵍ[R]
      (fun ν ↦ (grade (fun i ↦ (L i).map (algebraMap R S)) ν).restrictScalars R) where
  __ := mapAlgHom L S
  map_mem hf := mapRingHom_mem_grade L (algebraMap R S) hf

end AlgHomMap

/-! ### Preservation of non-zero-divisors in homogeneous localizations -/

section NonZeroDivisors

variable {R : Type u} {ι : Type v} [CommRing R]

/-- Every non-zero-divisor `b` of `R` remains a non-zero-divisor in `multiReesAlgebra L`. -/
theorem algebraMap_mem_nonZeroDivisors (L : ι → Ideal R) {b : R} (hb : b ∈ nonZeroDivisors R) :
    algebraMap R (multiReesAlgebra L) b ∈ nonZeroDivisors (multiReesAlgebra L) := by
  rw [mem_nonZeroDivisors_iff_left]; intro f hf; ext1; ext ν
  have hc := congrArg (fun g : multiReesAlgebra L ↦ (g : MvPolynomial ι R).coeff ν) hf
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeff_C_mul, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
    _root_.zero_apply] at hc
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hb).mp hc

private lemma algebraMap_homogeneousLocalization_mem_nonZeroDivisors_aux {κ : Type*}
    [AddCommMonoid κ] [DecidableEq κ] (L : ι → Ideal R)
    (𝒜 : κ → Submodule R (multiReesAlgebra L)) [GradedAlgebra 𝒜]
    (P : Submonoid (multiReesAlgebra L)) {b : R} (hb : b ∈ nonZeroDivisors R) :
    algebraMap R (HomogeneousLocalization 𝒜 P) b ∈
      nonZeroDivisors (HomogeneousLocalization 𝒜 P) := by
  rw [mem_nonZeroDivisors_iff_left]; intro z hz
  apply HomogeneousLocalization.val_injective P
  have hval := congrArg HomogeneousLocalization.val hz
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_zero,
    HomogeneousLocalization.val_algebraMap,
    IsScalarTower.algebraMap_apply R (multiReesAlgebra L) (Localization P),
    ← Localization.mk_one_eq_algebraMap, HomogeneousLocalization.eq_num_div_den z,
    Localization.mk_mul, ← Localization.mk_zero (S := P) 1, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at hval
  obtain ⟨t, ht⟩ := hval
  simp only [OneMemClass.coe_one, one_mul, mul_zero] at ht
  rw [mul_left_comm] at ht
  have hmul := (mem_nonZeroDivisors_iff_left.mp (algebraMap_mem_nonZeroDivisors L hb)) _ ht
  rw [HomogeneousLocalization.eq_num_div_den z, HomogeneousLocalization.val_zero,
    ← Localization.mk_zero (S := P) 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨t, by simpa only [OneMemClass.coe_one, one_mul, mul_zero, sub_zero] using hmul⟩

/-- Every non-zero-divisor `b` of `R` maps to a non-zero-divisor in any homogeneous localization
`HomogeneousLocalization (intGrading L) P`. -/
theorem algebraMap_homogeneousLocalization_mem_nonZeroDivisors [DecidableEq ι] (L : ι → Ideal R)
    (P : Submonoid (multiReesAlgebra L)) {b : R} (hb : b ∈ nonZeroDivisors R) :
    algebraMap R (HomogeneousLocalization (intGrading L) P) b ∈
      nonZeroDivisors (HomogeneousLocalization (intGrading L) P) :=
  algebraMap_homogeneousLocalization_mem_nonZeroDivisors_aux L (intGrading L) P hb

/-- Every non-zero-divisor `b` of `R` maps to a non-zero-divisor in any homogeneous localization
`HomogeneousLocalization (grade L) P` with respect to the natural grading. -/
theorem algebraMap_homogeneousLocalization_grade_mem_nonZeroDivisors [DecidableEq ι]
    (L : ι → Ideal R) (P : Submonoid (multiReesAlgebra L)) {b : R} (hb : b ∈ nonZeroDivisors R) :
    algebraMap R (HomogeneousLocalization (grade L) P) b ∈
      nonZeroDivisors (HomogeneousLocalization (grade L) P) :=
  algebraMap_homogeneousLocalization_mem_nonZeroDivisors_aux L (grade L) P hb

end NonZeroDivisors

/-! ### Concrete example over `ℤ` -/

section ConcreteWitness

/-- Over `ℤ`, for `L = ((2), (3))` indexed by `Fin 2`, `2 X₀` and `3 X₁` lie in distinct
multidegrees `single 0 1` and `single 1 1`, neither `X₀` nor `X₁` lies in `multiReesAlgebra L`,
the homogeneous localization away from `2 X₀` is nontrivial, and `5 : ℤ` maps to a non-zero-divisor
in that homogeneous localization. -/
theorem witness_span_two_three_int :
    let L : Fin 2 → Ideal ℤ := fun i ↦ if i = 0 then Ideal.span {(2 : ℤ)} else Ideal.span {(3 : ℤ)}
    have h2 : (2 : ℤ) ∈ L 0 := by simp [L]
    have h3 : (3 : ℤ) ∈ L 1 := by simp [L]
    let x0 := monomialDegOne L 0 h2
    let x1 := monomialDegOne L 1 h3
    let P := Submonoid.powers x0
    x0 ∈ grade L (Finsupp.single 0 1) ∧ x1 ∈ grade L (Finsupp.single 1 1) ∧
      x0 ∈ intGrading L (natToIntHom (Finsupp.single 0 1)) ∧
      x1 ∈ intGrading L (natToIntHom (Finsupp.single 1 1)) ∧
      Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 ∧
      natToIntHom (Finsupp.single (0 : Fin 2) 1) ≠ natToIntHom (Finsupp.single 1 1) ∧
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ∉ multiReesAlgebra L ∧
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ∉ multiReesAlgebra L ∧
      Nontrivial (HomogeneousLocalization (intGrading L) P) ∧
      algebraMap ℤ (HomogeneousLocalization (intGrading L) P) 5 ∈
        nonZeroDivisors (HomogeneousLocalization (intGrading L) P) := by
  intro L h2 h3 x0 x1 P
  have hne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have h0 := congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 0) h; simp at h0
  have h5 : (5 : ℤ) ∈ nonZeroDivisors (ℤ) := mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)
  refine ⟨monomialDegOne_mem_grade L 0 h2, monomialDegOne_mem_grade L 1 h3,
    monomialDegOne_mem_intGrading L 0 h2, monomialDegOne_mem_intGrading L 1 h3, hne,
    fun h ↦ hne (natToIntHom_injective h), ?_, ?_, ?_,
    algebraMap_homogeneousLocalization_mem_nonZeroDivisors L P h5⟩
  · intro hm; have h1 := mem_iff.mp hm (Finsupp.single 0 1)
    rw [MvPolynomial.coeff_X_same, idealPow_single_one] at h1
    simp [L, Ideal.mem_span_singleton] at h1
  · intro hm; have h1 := mem_iff.mp hm (Finsupp.single 1 1)
    rw [MvPolynomial.coeff_X_same, idealPow_single_one] at h1
    simp [L, Ideal.mem_span_singleton] at h1
  · refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have hval := congrArg HomogeneousLocalization.val h01
    rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one,
      ← Localization.mk_zero (S := P) 1, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hval
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hval
    simp only [OneMemClass.coe_one, mul_zero, mul_one] at hk
    have hkpow : (x0 : MvPolynomial (Fin 2) ℤ) ^ k = 0 := by
      simpa [SubmonoidClass.coe_pow] using (congrArg Subtype.val hk).symm
    rw [coe_monomialDegOne, MvPolynomial.monomial_pow] at hkpow
    exact absurd (MvPolynomial.monomial_eq_zero.mp hkpow) (pow_ne_zero k (by decide))

end ConcreteWitness

end multiReesAlgebra

end Ideal

end
