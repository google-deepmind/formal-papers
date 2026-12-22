module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.ZMod.Defs

import TauCeti.Algebra.MvPolynomial.Variables

/-!
# Multiplicity-Free Multivariate Polynomials

A multivariate polynomial `f : MvPolynomial σ R` over a commutative semiring `R` is
*multiplicity-free* (`MvPolynomial.IsMultiplicityFree f`) if every monomial coefficient `f.coeff d`
equals `0` or `1`, equivalently if `f.coeff d = 1` for every exponent `d ∈ f.support`, or
equivalently if `f` equals the unweighted sum `∑ d ∈ f.support, monomial d 1`.

This module develops the general API for multiplicity-free multivariate polynomials:

1. **Core predicate and equivalent characterizations (`MvPolynomial.IsMultiplicityFree`,
   `MvPolynomial.isMultiplicityFree_def`, `MvPolynomial.isMultiplicityFree_iff`,
   `MvPolynomial.isMultiplicityFree_iff_forall_mem_support`,
   `MvPolynomial.isMultiplicityFree_iff_eq_sum_support`,
   `MvPolynomial.isMultiplicityFree_iff_forall_equivFunOnFinite`)**: coefficientwise `0`/`1`
   characterization, support-based characterization, indicator-sum representation, and equivalence
   with finite exponent tuples `e : σ → ℕ` under `[Finite σ]`.
2. **Basic polynomials and monomial-shift invariance (`MvPolynomial.isMultiplicityFree_zero`,
   `MvPolynomial.isMultiplicityFree_one`, `MvPolynomial.isMultiplicityFree_C_iff`,
   `MvPolynomial.isMultiplicityFree_X`, `MvPolynomial.isMultiplicityFree_X_pow`,
   `MvPolynomial.isMultiplicityFree_monomial_iff`, `MvPolynomial.isMultiplicityFree_monomial_one`,
   `MvPolynomial.isMultiplicityFree_monomial_one_mul_iff`,
   `MvPolynomial.isMultiplicityFree_mul_monomial_one_iff`,
   `MvPolynomial.isMultiplicityFree_X_mul_iff`, `MvPolynomial.isMultiplicityFree_X_pow_mul_iff`,
   `MvPolynomial.isMultiplicityFree_prod_X_pow_mul_iff`,
   `MvPolynomial.isMultiplicityFree_prod_univ_X_pow_mul_iff`)**: closure on standard generators and
   exact invariance under multiplication by any monic monomial.
3. **Scalar and variable functoriality (`MvPolynomial.IsMultiplicityFree.map`,
   `MvPolynomial.isMultiplicityFree_map_iff_of_injective`,
   `MvPolynomial.IsMultiplicityFree.rename_of_injective`,
   `MvPolynomial.isMultiplicityFree_rename_iff_of_injective`,
   `MvPolynomial.isMultiplicityFree_renameEquiv_iff`)**: preservation under ring homomorphisms and
   injective variable renamings, and reflection under injective scalar homomorphisms and injective
   renamings or equivalences.
4. **Disjoint-support sums, disjoint-variable products, and monomial sums
   (`MvPolynomial.isMultiplicityFree_add_of_disjoint_support`,
   `MvPolynomial.isMultiplicityFree_sum_of_pairwise_disjoint_support`,
   `MvPolynomial.IsMultiplicityFree.mul_of_disjoint_vars`,
   `MvPolynomial.isMultiplicityFree_sum_monomial_one_of_injOn`,
   `MvPolynomial.isMultiplicityFree_sum_monomial_one_iff`)**: exact splitting on disjoint-support
   sums, closure under products in disjoint variables, and characterization of multiplicity-free
   sums of monic monomials via `Set.InjOn` in characteristic zero.
5. **Non-vacuity and sharpness witnesses (`MvPolynomial.isMultiplicityFree_X_add_X_of_ne`,
   `MvPolynomial.not_isMultiplicityFree_two_mul_X`,
   `MvPolynomial.isMultiplicityFree_two_mul_X_zmod_two`,
   `MvPolynomial.isMultiplicityFree_sum_monomial_one_non_injOn_zmod_two`,
   `MvPolynomial.exists_isMultiplicityFree_and_not_isMultiplicityFree_int`)**: explicit positive
   and negative witnesses over `[CharZero R]` and `ℤ`, together with characteristic-`2` witnesses
   showing sharpness of `[CharZero R]`.

## Main declarations

* `MvPolynomial.IsMultiplicityFree`, `MvPolynomial.isMultiplicityFree_def`,
  `MvPolynomial.isMultiplicityFree_iff`, `MvPolynomial.IsMultiplicityFree.coeff_eq_zero_or_one`,
  `MvPolynomial.IsMultiplicityFree.coeff_eq_one_of_mem_support`,
  `MvPolynomial.isMultiplicityFree_iff_forall_mem_support`,
  `MvPolynomial.isMultiplicityFree_iff_eq_sum_support`,
  `MvPolynomial.isMultiplicityFree_iff_forall_equivFunOnFinite`: core predicate and equivalent
  characterizations.
* `MvPolynomial.isMultiplicityFree_of_subsingleton`, `MvPolynomial.isMultiplicityFree_zero`,
  `MvPolynomial.isMultiplicityFree_one`, `MvPolynomial.isMultiplicityFree_C_iff`,
  `MvPolynomial.isMultiplicityFree_X`, `MvPolynomial.isMultiplicityFree_X_pow`,
  `MvPolynomial.isMultiplicityFree_monomial_iff`, `MvPolynomial.isMultiplicityFree_monomial_one`,
  `MvPolynomial.isMultiplicityFree_prod_X_pow`, `MvPolynomial.isMultiplicityFree_prod_univ_X_pow`:
  basic multiplicity-free polynomials.
* `MvPolynomial.isMultiplicityFree_monomial_one_mul_iff`,
  `MvPolynomial.isMultiplicityFree_mul_monomial_one_iff`,
  `MvPolynomial.isMultiplicityFree_X_mul_iff`, `MvPolynomial.isMultiplicityFree_mul_X_iff`,
  `MvPolynomial.isMultiplicityFree_X_pow_mul_iff`,
  `MvPolynomial.isMultiplicityFree_mul_X_pow_iff`,
  `MvPolynomial.isMultiplicityFree_prod_X_pow_mul_iff`,
  `MvPolynomial.isMultiplicityFree_mul_prod_X_pow_iff`,
  `MvPolynomial.isMultiplicityFree_prod_univ_X_pow_mul_iff`,
  `MvPolynomial.isMultiplicityFree_mul_prod_univ_X_pow_iff`: invariance under monic monomial
  multiplication.
* `MvPolynomial.IsMultiplicityFree.map`, `MvPolynomial.isMultiplicityFree_map_iff_of_injective`,
  `MvPolynomial.IsMultiplicityFree.rename_of_injective`,
  `MvPolynomial.isMultiplicityFree_rename_iff_of_injective`,
  `MvPolynomial.isMultiplicityFree_renameEquiv_iff`: functoriality under scalar maps and variable
  renamings.
* `MvPolynomial.isMultiplicityFree_add_of_disjoint_support`,
  `MvPolynomial.isMultiplicityFree_sum_of_pairwise_disjoint_support`,
  `MvPolynomial.IsMultiplicityFree.mul_of_disjoint_vars`,
  `MvPolynomial.isMultiplicityFree_sum_monomial_one_of_injOn`,
  `MvPolynomial.isMultiplicityFree_sum_monomial_one_iff`: disjoint-support sums, disjoint-variable
  products, and monic monomial sums.
* `MvPolynomial.isMultiplicityFree_X_add_X_of_ne`, `MvPolynomial.not_isMultiplicityFree_two_mul_X`,
  `MvPolynomial.isMultiplicityFree_two_mul_X_zmod_two`,
  `MvPolynomial.isMultiplicityFree_sum_monomial_one_non_injOn_zmod_two`,
  `MvPolynomial.exists_isMultiplicityFree_and_not_isMultiplicityFree_int`: non-vacuity and
  sharpness witnesses.
-/

@[expose] public section

namespace MvPolynomial

section Core

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `f : MvPolynomial σ R` is multiplicity-free if every monomial
coefficient `f.coeff d` equals `0` or `1`. -/
def IsMultiplicityFree (f : MvPolynomial σ R) : Prop :=
  ∀ d : σ →₀ ℕ, f.coeff d = 0 ∨ f.coeff d = 1

/-- Definitional unfolding of `MvPolynomial.IsMultiplicityFree`. -/
lemma isMultiplicityFree_def (f : MvPolynomial σ R) :
    f.IsMultiplicityFree = ∀ d : σ →₀ ℕ, f.coeff d = 0 ∨ f.coeff d = 1 :=
  rfl

/-- Coefficientwise characterization of `MvPolynomial.IsMultiplicityFree`. -/
@[simp]
theorem isMultiplicityFree_iff (f : MvPolynomial σ R) :
    f.IsMultiplicityFree ↔ ∀ d : σ →₀ ℕ, f.coeff d = 0 ∨ f.coeff d = 1 :=
  Iff.rfl

/-- Every coefficient of a multiplicity-free polynomial is `0` or `1`. -/
theorem IsMultiplicityFree.coeff_eq_zero_or_one {f : MvPolynomial σ R}
    (hf : f.IsMultiplicityFree) (d : σ →₀ ℕ) : f.coeff d = 0 ∨ f.coeff d = 1 :=
  hf d

/-- Every exponent in the support of a multiplicity-free polynomial has coefficient `1`. -/
theorem IsMultiplicityFree.coeff_eq_one_of_mem_support {f : MvPolynomial σ R}
    (hf : f.IsMultiplicityFree) {d : σ →₀ ℕ} (hd : d ∈ f.support) : f.coeff d = 1 :=
  (hf d).resolve_left (mem_support_iff.mp hd)

/-- A multivariate polynomial is multiplicity-free if and only if every exponent in its support has
coefficient `1`. -/
theorem isMultiplicityFree_iff_forall_mem_support (f : MvPolynomial σ R) :
    f.IsMultiplicityFree ↔ ∀ d ∈ f.support, f.coeff d = 1 := by
  refine ⟨fun hf d hd ↦ hf.coeff_eq_one_of_mem_support hd, fun h d ↦ ?_⟩
  by_cases hd : d ∈ f.support
  · exact Or.inr (h d hd)
  · exact Or.inl (notMem_support_iff.mp hd)

/-- A multivariate polynomial is multiplicity-free if and only if it equals the sum of monic
monomials over its support. -/
theorem isMultiplicityFree_iff_eq_sum_support (f : MvPolynomial σ R) :
    f.IsMultiplicityFree ↔ f = ∑ d ∈ f.support, monomial d (1 : R) := by
  classical
  constructor
  · intro hf
    conv_lhs => rw [f.as_sum]
    exact Finset.sum_congr rfl fun d hd ↦ by rw [hf.coeff_eq_one_of_mem_support hd]
  · intro h d
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    simp only [coeff_sum, coeff_monomial]
    by_cases hd : d ∈ f.support
    · exact Or.inr (by simp [hd])
    · exact Or.inl (by simp [hd])

/-- For a finite variable type `σ`, a polynomial `f : MvPolynomial σ R` is multiplicity-free if
and only if its coefficient at `Finsupp.equivFunOnFinite.symm e` is `0` or `1` for every exponent
tuple `e : σ → ℕ`. -/
theorem isMultiplicityFree_iff_forall_equivFunOnFinite [Finite σ] (f : MvPolynomial σ R) :
    f.IsMultiplicityFree ↔
      ∀ e : σ → ℕ,
        f.coeff (Finsupp.equivFunOnFinite.symm e) = 0 ∨
          f.coeff (Finsupp.equivFunOnFinite.symm e) = 1 := by
  refine ⟨fun hf e ↦ hf _, fun h d ↦ ?_⟩
  simpa only [Equiv.symm_apply_apply] using h (Finsupp.equivFunOnFinite d)

end Core

section BasicClosure

variable {σ R : Type*} [CommSemiring R]

/-- Over a subsingleton coefficient semiring, every multivariate polynomial is multiplicity-free. -/
theorem isMultiplicityFree_of_subsingleton [Subsingleton R] (f : MvPolynomial σ R) :
    f.IsMultiplicityFree :=
  fun d ↦ Or.inl (Subsingleton.elim (f.coeff d) 0)

/-- The zero polynomial is multiplicity-free. -/
theorem isMultiplicityFree_zero : (0 : MvPolynomial σ R).IsMultiplicityFree :=
  fun d ↦ Or.inl (by simp)

/-- The constant polynomial `1` is multiplicity-free. -/
theorem isMultiplicityFree_one : (1 : MvPolynomial σ R).IsMultiplicityFree := by
  classical
  intro d
  rw [coeff_one]
  split_ifs <;> simp

/-- A monomial `monomial d c` is multiplicity-free if and only if `c = 0 ∨ c = 1`. -/
theorem isMultiplicityFree_monomial_iff (d : σ →₀ ℕ) (c : R) :
    (monomial d c).IsMultiplicityFree ↔ c = 0 ∨ c = 1 := by
  classical
  refine ⟨fun h ↦ by simpa [coeff_monomial] using h d, fun hc m ↦ ?_⟩
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · exact Or.inl rfl

/-- Every monic monomial `monomial d 1` is multiplicity-free. -/
theorem isMultiplicityFree_monomial_one (d : σ →₀ ℕ) :
    (monomial d (1 : R)).IsMultiplicityFree :=
  (isMultiplicityFree_monomial_iff d (1 : R)).mpr (Or.inr rfl)

/-- A constant polynomial `C c` is multiplicity-free if and only if `c = 0 ∨ c = 1`. -/
theorem isMultiplicityFree_C_iff (c : R) :
    (C c : MvPolynomial σ R).IsMultiplicityFree ↔ c = 0 ∨ c = 1 := by
  simpa only [C_apply] using isMultiplicityFree_monomial_iff (0 : σ →₀ ℕ) c

/-- Every indeterminate `X i` is multiplicity-free. -/
theorem isMultiplicityFree_X (i : σ) : (X i : MvPolynomial σ R).IsMultiplicityFree :=
  isMultiplicityFree_monomial_one (Finsupp.single i 1)

/-- Every variable power `X i ^ n` is multiplicity-free. -/
theorem isMultiplicityFree_X_pow (i : σ) (n : ℕ) :
    (X i ^ n : MvPolynomial σ R).IsMultiplicityFree := by
  rw [X_pow_eq_monomial]
  exact isMultiplicityFree_monomial_one (Finsupp.single i n)

/-- Every finite product of variable powers `∏ i ∈ s, X i ^ e i` is multiplicity-free. -/
theorem isMultiplicityFree_prod_X_pow (s : Finset σ) (e : σ → ℕ) :
    (∏ i ∈ s, (X i : MvPolynomial σ R) ^ e i).IsMultiplicityFree := by
  rw [prod_X_pow]
  exact isMultiplicityFree_monomial_one _

/-- For a `Fintype` of variables, every full product `∏ i : σ, X i ^ e i` is multiplicity-free. -/
theorem isMultiplicityFree_prod_univ_X_pow [Fintype σ] (e : σ → ℕ) :
    (∏ i : σ, (X i : MvPolynomial σ R) ^ e i).IsMultiplicityFree :=
  isMultiplicityFree_prod_X_pow Finset.univ e

end BasicClosure

section MonomialShift

variable {σ R : Type*} [CommSemiring R]

/-- Left multiplication by a monic monomial `monomial s 1` preserves and reflects
`IsMultiplicityFree`. -/
theorem isMultiplicityFree_monomial_one_mul_iff (s : σ →₀ ℕ) (f : MvPolynomial σ R) :
    (monomial s (1 : R) * f).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  constructor
  · intro h d
    simpa only [coeff_monomial_mul, one_mul] using h (s + d)
  · intro hf m
    rw [coeff_monomial_mul']
    split_ifs
    · simpa only [one_mul] using hf (m - s)
    · exact Or.inl rfl

/-- Right multiplication by a monic monomial `monomial s 1` preserves and reflects
`IsMultiplicityFree`. -/
theorem isMultiplicityFree_mul_monomial_one_iff (f : MvPolynomial σ R) (s : σ →₀ ℕ) :
    (f * monomial s (1 : R)).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  rw [mul_comm, isMultiplicityFree_monomial_one_mul_iff]

/-- Left multiplication by an indeterminate `X i` preserves and reflects `IsMultiplicityFree`. -/
theorem isMultiplicityFree_X_mul_iff (i : σ) (f : MvPolynomial σ R) :
    (X i * f).IsMultiplicityFree ↔ f.IsMultiplicityFree :=
  isMultiplicityFree_monomial_one_mul_iff (Finsupp.single i 1) f

/-- Right multiplication by an indeterminate `X i` preserves and reflects `IsMultiplicityFree`. -/
theorem isMultiplicityFree_mul_X_iff (f : MvPolynomial σ R) (i : σ) :
    (f * X i).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  rw [mul_comm, isMultiplicityFree_X_mul_iff]

/-- Left multiplication by a variable power `X i ^ n` preserves and reflects
`IsMultiplicityFree`. -/
theorem isMultiplicityFree_X_pow_mul_iff (i : σ) (n : ℕ) (f : MvPolynomial σ R) :
    (X i ^ n * f).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  rw [X_pow_eq_monomial]
  exact isMultiplicityFree_monomial_one_mul_iff (Finsupp.single i n) f

/-- Right multiplication by a variable power `X i ^ n` preserves and reflects
`IsMultiplicityFree`. -/
theorem isMultiplicityFree_mul_X_pow_iff (f : MvPolynomial σ R) (i : σ) (n : ℕ) :
    (f * X i ^ n).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  rw [mul_comm, isMultiplicityFree_X_pow_mul_iff]

/-- Left multiplication by a finite product of variable powers `∏ i ∈ s, X i ^ e i` preserves and
reflects `IsMultiplicityFree`. -/
theorem isMultiplicityFree_prod_X_pow_mul_iff (s : Finset σ) (e : σ → ℕ)
    (f : MvPolynomial σ R) :
    ((∏ i ∈ s, X i ^ e i) * f).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  rw [prod_X_pow]
  exact isMultiplicityFree_monomial_one_mul_iff _ f

/-- Right multiplication by a finite product of variable powers `∏ i ∈ s, X i ^ e i` preserves and
reflects `IsMultiplicityFree`. -/
theorem isMultiplicityFree_mul_prod_X_pow_iff (f : MvPolynomial σ R) (s : Finset σ)
    (e : σ → ℕ) :
    (f * ∏ i ∈ s, X i ^ e i).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  rw [mul_comm, isMultiplicityFree_prod_X_pow_mul_iff]

/-- Left multiplication by the full product `∏ i : σ, X i ^ e i` preserves and reflects
`IsMultiplicityFree` for a `Fintype` of variables. -/
theorem isMultiplicityFree_prod_univ_X_pow_mul_iff [Fintype σ] (e : σ → ℕ)
    (f : MvPolynomial σ R) :
    ((∏ i : σ, X i ^ e i) * f).IsMultiplicityFree ↔ f.IsMultiplicityFree :=
  isMultiplicityFree_prod_X_pow_mul_iff Finset.univ e f

/-- Right multiplication by the full product `∏ i : σ, X i ^ e i` preserves and reflects
`IsMultiplicityFree` for a `Fintype` of variables. -/
theorem isMultiplicityFree_mul_prod_univ_X_pow_iff [Fintype σ] (f : MvPolynomial σ R)
    (e : σ → ℕ) :
    (f * ∏ i : σ, X i ^ e i).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  rw [mul_comm, isMultiplicityFree_prod_univ_X_pow_mul_iff]

end MonomialShift

section Functoriality

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient map along any ring homomorphism preserves `IsMultiplicityFree`. -/
theorem IsMultiplicityFree.map {f : MvPolynomial σ R} (hf : f.IsMultiplicityFree)
    (φ : R →+* S) : (MvPolynomial.map φ f).IsMultiplicityFree := fun d ↦ by
  rw [coeff_map]
  rcases hf d with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [h, map_one])

/-- Coefficient map along an injective ring homomorphism preserves and reflects
`IsMultiplicityFree`. -/
theorem isMultiplicityFree_map_iff_of_injective {φ : R →+* S} (hφ : Function.Injective φ)
    (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  refine ⟨fun h d ↦ ?_, fun hf ↦ hf.map φ⟩
  rcases h d with h0 | h1
  · rw [coeff_map, ← map_zero φ] at h0
    exact Or.inl (hφ h0)
  · rw [coeff_map, ← map_one φ] at h1
    exact Or.inr (hφ h1)

/-- Variable renaming along an injective map preserves `IsMultiplicityFree`. -/
theorem IsMultiplicityFree.rename_of_injective {f : MvPolynomial σ R}
    (hf : f.IsMultiplicityFree) {g : σ → τ} (hg : Function.Injective g) :
    (rename g f).IsMultiplicityFree := fun d ↦ by
  by_cases hd : ∃ a : σ →₀ ℕ, a.mapDomain g = d
  · obtain ⟨a, rfl⟩ := hd
    rw [coeff_rename_mapDomain g hg f a]
    exact hf a
  · exact Or.inl (coeff_rename_eq_zero g f d fun a ha ↦ (hd ⟨a, ha⟩).elim)

/-- Variable renaming along an injective map preserves and reflects `IsMultiplicityFree`. -/
theorem isMultiplicityFree_rename_iff_of_injective {g : σ → τ} (hg : Function.Injective g)
    (f : MvPolynomial σ R) :
    (rename g f).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  refine ⟨fun h a ↦ ?_, fun hf ↦ hf.rename_of_injective hg⟩
  simpa only [coeff_rename_mapDomain g hg f a] using h (a.mapDomain g)

/-- Variable renaming along an equivalence preserves and reflects `IsMultiplicityFree`. -/
theorem isMultiplicityFree_renameEquiv_iff (e : σ ≃ τ) (f : MvPolynomial σ R) :
    (renameEquiv R e f).IsMultiplicityFree ↔ f.IsMultiplicityFree := by
  simpa only [renameEquiv_apply] using isMultiplicityFree_rename_iff_of_injective e.injective f

end Functoriality

section SumsAndProducts

variable {σ R ι : Type*} [CommSemiring R]

/-- The sum of two polynomials with disjoint supports is multiplicity-free if and only if both
summands are multiplicity-free. -/
theorem isMultiplicityFree_add_of_disjoint_support {f g : MvPolynomial σ R}
    (hfg : Disjoint f.support g.support) :
    (f + g).IsMultiplicityFree ↔ f.IsMultiplicityFree ∧ g.IsMultiplicityFree := by
  have hcoeff (d : σ →₀ ℕ) :
      (d ∈ f.support → (f + g).coeff d = f.coeff d) ∧
        (d ∈ g.support → (f + g).coeff d = g.coeff d) := by
    refine ⟨fun hdf ↦ ?_, fun hdg ↦ ?_⟩
    · have hg0 : g.coeff d = 0 := notMem_support_iff.mp (Finset.disjoint_left.mp hfg hdf)
      simp [hg0]
    · have hf0 : f.coeff d = 0 := notMem_support_iff.mp (Finset.disjoint_right.mp hfg hdg)
      simp [hf0]
  constructor
  · intro h
    refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
    · by_cases hdf : d ∈ f.support
      · rw [← (hcoeff d).1 hdf]
        exact h d
      · exact Or.inl (notMem_support_iff.mp hdf)
    · by_cases hdg : d ∈ g.support
      · rw [← (hcoeff d).2 hdg]
        exact h d
      · exact Or.inl (notMem_support_iff.mp hdg)
  · rintro ⟨hf, hg⟩ d
    by_cases hdf : d ∈ f.support
    · rw [(hcoeff d).1 hdf]
      exact hf d
    · have hf0 : f.coeff d = 0 := notMem_support_iff.mp hdf
      simpa [hf0] using hg d

/-- A finite sum of polynomials with pairwise disjoint supports is multiplicity-free if and only
if every summand is multiplicity-free. -/
theorem isMultiplicityFree_sum_of_pairwise_disjoint_support {s : Finset ι}
    {f : ι → MvPolynomial σ R}
    (hs : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).support (f j).support) :
    (∑ i ∈ s, f i).IsMultiplicityFree ↔ ∀ i ∈ s, (f i).IsMultiplicityFree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (f a).support (∑ i ∈ s, f i).support := by
      refine Finset.disjoint_left.mpr fun d hda hds ↦ ?_
      have hne : (∑ i ∈ s, (f i).coeff d) ≠ 0 := by
        simpa only [mem_support_iff, coeff_sum] using hds
      obtain ⟨i, his, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hne_ai : a ≠ i := fun h ↦ ha (h ▸ his)
      exact Finset.disjoint_left.mp
        (hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem his)) hne_ai)
        hda (mem_support_iff.mpr hi)
    have hs' : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).support (f j).support :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [Finset.sum_insert ha, isMultiplicityFree_add_of_disjoint_support hdisj, ih hs',
      Finset.forall_mem_insert]

/-- The product of two multiplicity-free polynomials in disjoint active variables is
multiplicity-free. -/
theorem IsMultiplicityFree.mul_of_disjoint_vars {f g : MvPolynomial σ R}
    (hfg : Disjoint f.vars g.vars) (hf : f.IsMultiplicityFree) (hg : g.IsMultiplicityFree) :
    (f * g).IsMultiplicityFree := by
  classical
  rw [isMultiplicityFree_iff_forall_mem_support]
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hd)
  rw [coeff_add_mul_of_disjoint_vars hfg
      (support_subset_vars_of_mem_support ha) (support_subset_vars_of_mem_support hb),
    hf.coeff_eq_one_of_mem_support ha, hg.coeff_eq_one_of_mem_support hb, one_mul]

/-- A finite sum of monic monomials indexed by an injective family of exponents is
multiplicity-free over every commutative semiring. -/
theorem isMultiplicityFree_sum_monomial_one_of_injOn {s : Finset ι} {w : ι → σ →₀ ℕ}
    (hw : Set.InjOn w s) : (∑ i ∈ s, monomial (w i) (1 : R)).IsMultiplicityFree := by
  have hpair :
      (s : Set ι).Pairwise fun i j ↦
        Disjoint (monomial (w i) (1 : R)).support (monomial (w j) (1 : R)).support := by
    intro i hi j hj hij
    have hwne : w i ≠ w j := fun h ↦ hij (hw hi hj h)
    exact Disjoint.mono support_monomial_subset support_monomial_subset
      (Finset.disjoint_singleton.mpr hwne)
  exact (isMultiplicityFree_sum_of_pairwise_disjoint_support hpair).mpr
    fun i _ ↦ isMultiplicityFree_monomial_one (w i)

/-- Over a commutative semiring of characteristic zero, a finite sum of monic monomials is
multiplicity-free if and only if the exponent map is injective on the index finset. -/
theorem isMultiplicityFree_sum_monomial_one_iff [CharZero R] {s : Finset ι} {w : ι → σ →₀ ℕ} :
    (∑ i ∈ s, monomial (w i) (1 : R)).IsMultiplicityFree ↔ Set.InjOn w s := by
  classical
  refine ⟨fun h i hi j hj hij ↦ ?_, isMultiplicityFree_sum_monomial_one_of_injOn⟩
  by_contra hne
  let t : Finset ι := s.filter fun k ↦ w i = w k
  have hcard_ge : 2 ≤ t.card := by
    have hsub : ({i, j} : Finset ι) ⊆ t := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hi, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hj, hij⟩
    calc
      2 = ({i, j} : Finset ι).card := (Finset.card_pair hne).symm
      _ ≤ t.card := Finset.card_le_card hsub
  have hcoeff : (∑ k ∈ s, monomial (w k) (1 : R)).coeff (w i) = (t.card : R) := by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_boole, t]
  have hval : (t.card : R) = 0 ∨ (t.card : R) = 1 := by
    simpa only [hcoeff] using h (w i)
  rcases hval with h0 | h1
  · have ht0 : t.card = 0 := Nat.cast_eq_zero.mp h0
    omega
  · have ht1 : t.card = 1 := Nat.cast_eq_one.mp h1
    omega

end SumsAndProducts

section Witnesses

variable {σ R : Type*} [CommSemiring R]

/-- For distinct variables `a ≠ b`, the sum `X a + X b` is multiplicity-free over every
commutative semiring. -/
theorem isMultiplicityFree_X_add_X_of_ne {a b : σ} (hab : a ≠ b) :
    (X a + X b : MvPolynomial σ R).IsMultiplicityFree := by
  have hne : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h ↦ by
    have h0 := DFunLike.congr_fun h a
    simp [hab] at h0
  have hdisj : Disjoint (X a : MvPolynomial σ R).support (X b : MvPolynomial σ R).support :=
    Disjoint.mono support_monomial_subset support_monomial_subset
      (Finset.disjoint_singleton.mpr hne)
  exact (isMultiplicityFree_add_of_disjoint_support hdisj).mpr
    ⟨isMultiplicityFree_X a, isMultiplicityFree_X b⟩

/-- Over any commutative semiring of characteristic zero, `2 * X a` is not multiplicity-free. -/
theorem not_isMultiplicityFree_two_mul_X [CharZero R] (a : σ) :
    ¬ (2 * X a : MvPolynomial σ R).IsMultiplicityFree := by
  intro h
  have hcoeff : (2 * X a : MvPolynomial σ R).coeff (Finsupp.single a 1) = 2 := by
    simp [two_mul, one_add_one_eq_two]
  have hval : (2 : R) = 0 ∨ (2 : R) = 1 := by
    simpa only [hcoeff] using h (Finsupp.single a 1)
  rcases hval with h0 | h1
  · exact two_ne_zero h0
  · simp at h1

/-- Over `ZMod 2`, `2 * X a` is multiplicity-free (it equals `0`), witnessing sharpness of
`[CharZero R]` in `MvPolynomial.not_isMultiplicityFree_two_mul_X`. -/
theorem isMultiplicityFree_two_mul_X_zmod_two (a : σ) :
    (2 * X a : MvPolynomial σ (ZMod 2)).IsMultiplicityFree := by
  have h2 : (2 : MvPolynomial σ (ZMod 2)) = 0 := by
    have hc : (C (2 : ZMod 2) : MvPolynomial σ (ZMod 2)) = 2 := map_ofNat C 2
    have hz : (2 : ZMod 2) = 0 := rfl
    rw [← hc, hz, map_zero]
  rw [h2, zero_mul]
  exact isMultiplicityFree_zero

/-- Over `ZMod 2`, summing `monomial (Finsupp.single a 1) 1` twice over `Fin 2` yields a
multiplicity-free polynomial despite a non-injective exponent map, witnessing sharpness of
`[CharZero R]` in `MvPolynomial.isMultiplicityFree_sum_monomial_one_iff`. -/
theorem isMultiplicityFree_sum_monomial_one_non_injOn_zmod_two (a : σ) :
    (∑ _ : Fin 2, monomial (Finsupp.single a 1) (1 : ZMod 2)).IsMultiplicityFree ∧
      ¬ Set.InjOn (fun _ : Fin 2 ↦ Finsupp.single a 1) (Finset.univ : Finset (Fin 2)) := by
  refine ⟨?_, fun hinj ↦ ?_⟩
  · have hsum : (∑ _ : Fin 2, monomial (Finsupp.single a 1) (1 : ZMod 2)) =
        (2 * X a : MvPolynomial σ (ZMod 2)) := by
      simp [two_mul, X]
    rw [hsum]
    exact isMultiplicityFree_two_mul_X_zmod_two a
  · have h01 : (0 : Fin 2) = 1 :=
      hinj (Finset.mem_coe.mpr (Finset.mem_univ 0))
        (Finset.mem_coe.mpr (Finset.mem_univ 1)) rfl
    exact Fin.zero_ne_one h01

/-- Concrete non-vacuity and non-tautology witness over `ℤ` in two variables: `X 0 + X 1` is
multiplicity-free while `2 * X 0` is not. -/
theorem exists_isMultiplicityFree_and_not_isMultiplicityFree_int :
    ∃ f g : MvPolynomial (Fin 2) ℤ, f.IsMultiplicityFree ∧ ¬ g.IsMultiplicityFree :=
  ⟨X 0 + X 1, 2 * X 0, isMultiplicityFree_X_add_X_of_ne Fin.zero_ne_one,
    not_isMultiplicityFree_two_mul_X 0⟩

end Witnesses

end MvPolynomial
