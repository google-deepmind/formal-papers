/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts

Adapted from caiusdfolkerts/research, 4b455f80df437627864bbf3b44ccd44e03a92de8,
higher_specht_bases/source/higher_specht/verified/basis_continuation01.lean and
basis_continuation02.lean.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Alternants with two exponents per label

Assign to each label a pair of exponents, one for each alphabet. The determinant
alternates the corresponding monomial under simultaneous permutation of the
alphabets. In particular every term of a nonzero coefficient assigns the given
pairs to the variables in some order. Conversely an alternating array supported
on those pairs is determined by its coefficient on the original list.

The monomial expansion and coefficient witnesses adapt
`HigherSpecht.fullAlternation_monomial` and `HigherSpecht.youngApply_coeff_eq_sum`
from Folkerts's formalization.

## References

* A. M. Garsia and M. Haiman, *A graded representation model for Macdonald's polynomials*
  (1993).
* C. Folkerts, *Higher Specht bases for Springer and Δ-Springer rings*,
  doi:10.5281/zenodo.24168184 and companion Lean formalization.
-/

public section

open Equiv MvPolynomial

namespace PaperLib.MvPolynomial

variable {ι R : Type*} [Fintype ι]

/-- Factor a monomial into its contributions from the pairs of variables. -/
theorem monomial_biexponent_eq_prod [CommSemiring R] (d : ι ⊕ ι →₀ ℕ) (r : R) :
    monomial d r = C r * ∏ i, (X (.inl i) ^ d (.inl i) * X (.inr i) ^ d (.inr i)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]

variable [DecidableEq ι] [CommRing R] (a b : ι → ℕ)

/-- Expand by columns so that both exponent functions are composed with the
same permutation, with no inverse permutation in the coefficient formula. -/
theorem det_biexponent_eq_sum :
    (Matrix.of fun i j : ι ↦
      (X (.inl i) ^ a j * X (.inr i) ^ b j : MvPolynomial (ι ⊕ ι) R)).det =
    ∑ σ : Perm ι, monomial ((Finsupp.equivFunOnFinite.symm (a ∘ σ)).sumElim
      (Finsupp.equivFunOnFinite.symm (b ∘ σ))) ((Perm.sign σ : ℤ) : R) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [monomial_biexponent_eq_prod, Units.smul_def, zsmul_eq_mul]

/-- A coefficient of the alternant is the signed count of the permutations
which realize the prescribed assignment of pairs. -/
theorem coeff_det_biexponent (d : ι ⊕ ι →₀ ℕ) :
    (Matrix.of fun i j : ι ↦
      (X (.inl i) ^ a j * X (.inr i) ^ b j : MvPolynomial (ι ⊕ ι) R)).det.coeff d =
    ∑ σ : Perm ι, if ∀ i, (d (.inl i), d (.inr i)) = (a (σ i), b (σ i))
      then ((Perm.sign σ : ℤ) : R) else 0 := by
  rw [det_biexponent_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [coeff_monomial, Finsupp.ext_iff, Sum.forall, Finsupp.sumElim_inl,
    Finsupp.sumElim_inr, Finsupp.equivFunOnFinite_symm_apply_apply, Function.comp_apply,
    Prod.mk.injEq, forall_and, eq_comm]

variable {a b}

/-- A nonzero coefficient assigns the given pairs to the variables in some order. -/
theorem exists_perm_of_coeff_det_biexponent_ne_zero {d : ι ⊕ ι →₀ ℕ}
    (h : (Matrix.of fun i j : ι ↦
      (X (.inl i) ^ a j * X (.inr i) ^ b j : MvPolynomial (ι ⊕ ι) R)).det.coeff d ≠ 0) :
    ∃ σ : Perm ι, ∀ i, (d (.inl i), d (.inr i)) = (a (σ i), b (σ i)) := by
  rw [coeff_det_biexponent] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, Classical.byContradiction fun hn ↦ hσ (by simp only [hn, ite_false])⟩

/-- If the pairs are all distinct, each term of the determinant has coefficient
equal to the sign of its unique permutation. -/
theorem coeff_det_biexponent_of_injective {d : ι ⊕ ι →₀ ℕ}
    (hi : Function.Injective fun i ↦ (a i, b i))
    (σ : Perm ι) (hσ : ∀ i, (d (.inl i), d (.inr i)) = (a (σ i), b (σ i))) :
    (Matrix.of fun i j : ι ↦
      (X (.inl i) ^ a j * X (.inr i) ^ b j : MvPolynomial (ι ⊕ ι) R)).det.coeff d =
      ((Perm.sign σ : ℤ) : R) := by
  classical
  rw [coeff_det_biexponent, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
  · simp [hσ]
  intro τ _ hτ
  split
  · rename_i h
    exact (hτ (Equiv.ext fun i ↦ hi ((h i).symm.trans (hσ i)))).elim
  · rfl

/-- An alternating array on exponent pairs from a fixed list of distinct pairs
is determined by its value on the original list. The multiplier is precisely
the corresponding coefficient of the alternant. -/
theorem eq_coeff_det_biexponent_smul {M : Type*} [AddCommGroup M] [Module R M]
    [IsAddTorsionFree M] (hi : Function.Injective fun i ↦ (a i, b i))
    (F : (ι ⊕ ι →₀ ℕ) → M)
    (hperm : ∀ (σ : Perm ι) d, F (Finsupp.mapDomain (sumCongr σ σ) d) =
      (Perm.sign σ : ℤ) • F d)
    (hs : ∀ d, F d ≠ 0 → ∀ i, ∃ j, (d (.inl i), d (.inr i)) = (a j, b j))
    (m : ι ⊕ ι →₀ ℕ) :
    F m = (Matrix.of fun i j : ι ↦
      (X (.inl i) ^ a j * X (.inr i) ^ b j : MvPolynomial (ι ⊕ ι) R)).det.coeff m •
        F ((Finsupp.equivFunOnFinite.symm a).sumElim (Finsupp.equivFunOnFinite.symm b)) := by
  let d := (Finsupp.equivFunOnFinite.symm a).sumElim (Finsupp.equivFunOnFinite.symm b)
  by_cases h : ∃ σ : Perm ι, ∀ i, (m (.inl i), m (.inr i)) = (a (σ i), b (σ i))
  · obtain ⟨σ, hσ⟩ := h
    have he : Finsupp.mapDomain (sumCongr σ.symm σ.symm) d = m := by
      ext (i | i) <;> rw [Finsupp.mapDomain_equiv_apply]
      · exact (congrArg Prod.fst (hσ i)).symm
      · exact (congrArg Prod.snd (hσ i)).symm
    rw [coeff_det_biexponent_of_injective hi σ hσ, Int.cast_smul_eq_zsmul]
    simpa only [he, Perm.sign_symm] using hperm σ.symm d
  · have hz : (Matrix.of fun i j : ι ↦
        (X (.inl i) ^ a j * X (.inr i) ^ b j : MvPolynomial (ι ⊕ ι) R)).det.coeff m = 0 :=
      Classical.byContradiction fun hn ↦ h (exists_perm_of_coeff_det_biexponent_ne_zero hn)
    rw [hz, zero_smul]
    by_contra hn
    choose g hg using hs m hn
    have hne : ¬ Function.Injective g := fun hgi ↦ h ⟨ofBijective g hgi.bijective_of_finite, hg⟩
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hne
    have hfix (k) := (hg (swap i j k)).trans ((apply_swap_eq_self hij k) ▸ (hg k).symm)
    have he : Finsupp.mapDomain (sumCongr (swap i j) (swap i j)) m = m := by
      ext (k | k) <;> rw [Finsupp.mapDomain_equiv_apply]
      · exact congrArg Prod.fst (hfix k)
      · exact congrArg Prod.snd (hfix k)
    apply hn
    apply neg_eq_self.mp
    have h := hperm (swap i j) m
    rw [he, Perm.sign_swap hne] at h
    simpa using h.symm

end PaperLib.MvPolynomial
