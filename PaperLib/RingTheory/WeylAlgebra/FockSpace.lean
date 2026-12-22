/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.WeylAlgebra.OrderedEval
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Bargmann–Fock Space, Unitary Bogoliubov Equivalences, and Particle-Number Sectors

This module develops the polynomial Bargmann–Fock representation of the universal Weyl algebra
`WeylAlgebra ℂ σ`, unitary Bogoliubov mode-mixing equivalences, and the spectral decomposition of
total-number-conserving elements into finite-dimensional $n$-particle sectors. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `WeylAlgebra.BargmannFockSpace`, `WeylAlgebra.toMvPoly`, `WeylAlgebra.ofMvPoly`,
  `WeylAlgebra.BargmannFockSpace.linearEquivMvPoly`: the complex vector space `MvPolynomial σ ℂ`
  equipped with the weighted Bargmann–Fock inner product `⟪P, Q⟫_ℂ` when `[Fintype σ]`.
* `WeylAlgebra.fockRep`: the faithful unital `ℂ`-algebra representation of `WeylAlgebra ℂ σ` as
  endomorphisms of `BargmannFockSpace σ`.
* `WeylAlgebra.weylUnitaryAlgEquiv`, `WeylAlgebra.fockUnitaryEquiv`: unitary Bogoliubov
  mode-mixing $*$-isomorphisms on `WeylAlgebra ℂ` and linear isometries on `BargmannFockSpace`.
* `WeylAlgebra.totalNumberOp`, `WeylAlgebra.particleSector`,
  `WeylAlgebra.particleSectorEquivHomogeneous`, `WeylAlgebra.particleSectorDecomposition`,
  `WeylAlgebra.fockRepSector`, `WeylAlgebra.fockRepComplement`: total particle number operator
  $N = \sum_i X_i D_i$, finite-dimensional $n$-particle sectors, orthogonal decomposition, and
  invariant restrictions.

## Main results

* `WeylAlgebra.BargmannFockSpace.inner_ofMvPoly_monomial`: orthogonality and factorial norm-squared
  of monomials $\langle z^\alpha, z^\beta \rangle = \delta_{\alpha,\beta} \prod_i \alpha(i)!$.
* `WeylAlgebra.fockRep_injective`, `WeylAlgebra.inner_fockRep_left`,
  `WeylAlgebra.inner_fockRep_right`, `WeylAlgebra.isSelfAdjoint_iff_isSymmetric_fockRep`:
  faithfulness and exact $*$-adjointness of `fockRep`, and correspondence between algebraic
  self-adjointness and operator symmetry.
* `WeylAlgebra.weylUnitaryAlgEquiv_star`, `WeylAlgebra.fockUnitaryEquiv_intertwine_fockRep`:
  compatibility of unitary Bogoliubov equivalences with the $*$-involution and with `fockRep`.
* `WeylAlgebra.isSelfAdjoint_totalNumberOp`, `WeylAlgebra.finrank_particleSector`,
  `WeylAlgebra.finrank_particleSector_factorial`,
  `WeylAlgebra.fockRep_totalNumberOp_of_mem_particleSector`: self-adjointness of `totalNumberOp`,
  dimension formulas $\binom{n + |\sigma| - 1}{n}$, and scalar eigenvalue action on
  `particleSector σ n`.
* `WeylAlgebra.mem_particleSector_fockRep_of_commute_totalNumberOp`,
  `WeylAlgebra.mem_orthogonal_particleSector_fockRep_of_isSelfAdjoint`,
  `WeylAlgebra.mem_orthogonal_particleSector_fockRep_of_commute_totalNumberOp`,
  `WeylAlgebra.isSymmetric_fockRepSector`, `WeylAlgebra.isSymmetric_fockRepComplement`:
  invariance of `particleSector σ n` and its orthogonal complement under elements commuting with
  `totalNumberOp`, and symmetry of the restricted operators.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform.
  Part I*, Comm. Pure Appl. Math. 14 (1961), 187–214, doi:10.1002/cpa.3160140303.
* S. C. Coutinho, *A Primer of Algebraic D-Modules*, London Mathematical Society Student Texts,
  vol. 33, Cambridge University Press, 1995, doi:10.1017/cbo9780511623653.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics, vol. 155, Springer, 1995,
  doi:10.1007/978-1-4612-0783-2.
* Jon Links, *The Yang-Baxter paradox*, arXiv:2105.02437 (2021) (source licensed under CC BY 4.0).

## Tags

Weyl algebra, Bargmann–Fock space, creation and annihilation operators, Bogoliubov transformation,
particle number operator
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace WeylAlgebra

/-! ### 1. Bargmann–Fock complex inner product space and particle-number sectors -/

section BargmannFock

/-- The Bargmann–Fock space on mode set `σ`, defined as a type synonym for
`MvPolynomial σ ℂ` (equipped with the weighted Fock inner product when `[Fintype σ]`). -/
@[expose] def BargmannFockSpace (σ : Type*) : Type _ := MvPolynomial σ ℂ

namespace BargmannFockSpace

section Basic

variable {σ : Type*}

/-- View an element of `BargmannFockSpace σ` as a multivariate polynomial in `MvPolynomial σ ℂ`. -/
@[expose] def toMvPoly (P : BargmannFockSpace σ) : MvPolynomial σ ℂ := P

/-- View a multivariate polynomial `p : MvPolynomial σ ℂ` as an element of `BargmannFockSpace σ`. -/
@[expose] def ofMvPoly (p : MvPolynomial σ ℂ) : BargmannFockSpace σ := p

/-- Round-trip identity `toMvPoly (ofMvPoly p) = p`. -/
@[simp, grind =] theorem toMvPoly_ofMvPoly (p : MvPolynomial σ ℂ) :
    toMvPoly (ofMvPoly p) = p := rfl

/-- Round-trip identity `ofMvPoly (toMvPoly P) = P`. -/
@[simp, grind =] theorem ofMvPoly_toMvPoly (P : BargmannFockSpace σ) :
    ofMvPoly (toMvPoly P) = P := rfl

/-- Injectivity of `toMvPoly`. -/
theorem toMvPoly_injective : Function.Injective (toMvPoly (σ := σ)) := fun _ _ h ↦ h

/-- Injectivity of `ofMvPoly`. -/
theorem ofMvPoly_injective : Function.Injective (ofMvPoly (σ := σ)) := fun _ _ h ↦ h

noncomputable instance instAddCommGroup : AddCommGroup (BargmannFockSpace σ) :=
  inferInstanceAs (AddCommGroup (MvPolynomial σ ℂ))

noncomputable instance instModule : Module ℂ (BargmannFockSpace σ) :=
  inferInstanceAs (Module ℂ (MvPolynomial σ ℂ))

noncomputable instance instInhabited : Inhabited (BargmannFockSpace σ) :=
  inferInstanceAs (Inhabited (MvPolynomial σ ℂ))

/-- `toMvPoly` maps `0` to `0`. -/
@[simp] theorem toMvPoly_zero : toMvPoly (0 : BargmannFockSpace σ) = 0 := rfl

/-- `ofMvPoly` maps `0` to `0`. -/
@[simp] theorem ofMvPoly_zero : ofMvPoly (0 : MvPolynomial σ ℂ) = 0 := rfl

/-- `toMvPoly` preserves addition. -/
@[simp] theorem toMvPoly_add (P Q : BargmannFockSpace σ) :
    toMvPoly (P + Q) = toMvPoly P + toMvPoly Q := rfl

/-- `ofMvPoly` preserves addition. -/
@[simp] theorem ofMvPoly_add (p q : MvPolynomial σ ℂ) :
    ofMvPoly (p + q) = ofMvPoly p + ofMvPoly q := rfl

/-- `toMvPoly` preserves subtraction. -/
@[simp] theorem toMvPoly_sub (P Q : BargmannFockSpace σ) :
    toMvPoly (P - Q) = toMvPoly P - toMvPoly Q := rfl

/-- `ofMvPoly` preserves subtraction. -/
@[simp] theorem ofMvPoly_sub (p q : MvPolynomial σ ℂ) :
    ofMvPoly (p - q) = ofMvPoly p - ofMvPoly q := rfl

/-- `toMvPoly` preserves negation. -/
@[simp] theorem toMvPoly_neg (P : BargmannFockSpace σ) : toMvPoly (-P) = -toMvPoly P := rfl

/-- `ofMvPoly` preserves negation. -/
@[simp] theorem ofMvPoly_neg (p : MvPolynomial σ ℂ) : ofMvPoly (-p) = -ofMvPoly p := rfl

/-- `toMvPoly` preserves `ℂ`-scalar multiplication. -/
@[simp] theorem toMvPoly_smul (c : ℂ) (P : BargmannFockSpace σ) :
    toMvPoly (c • P) = c • toMvPoly P := rfl

/-- `ofMvPoly` preserves `ℂ`-scalar multiplication. -/
@[simp] theorem ofMvPoly_smul (c : ℂ) (p : MvPolynomial σ ℂ) :
    ofMvPoly (c • p) = c • ofMvPoly p := rfl

/-- Canonical `ℂ`-linear isomorphism `BargmannFockSpace σ ≃ₗ[ℂ] MvPolynomial σ ℂ`. -/
@[expose] def linearEquivMvPoly : BargmannFockSpace σ ≃ₗ[ℂ] MvPolynomial σ ℂ where
  toFun := toMvPoly
  invFun := ofMvPoly
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Application formula for `linearEquivMvPoly`. -/
@[simp] theorem linearEquivMvPoly_apply (P : BargmannFockSpace σ) :
    linearEquivMvPoly P = toMvPoly P := rfl

/-- Application formula for `linearEquivMvPoly.symm`. -/
@[simp] theorem linearEquivMvPoly_symm_apply (p : MvPolynomial σ ℂ) :
    linearEquivMvPoly.symm p = ofMvPoly p := rfl

end Basic

section Inner

variable {σ : Type*} [Fintype σ]

private lemma fockInner_eq_sum_of_subset (P Q : BargmannFockSpace σ) {s : Finset (σ →₀ ℕ)}
    (hs : (toMvPoly P).support ⊆ s) :
    (∑ α ∈ (toMvPoly P).support,
        (∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) * (toMvPoly Q).coeff α) =
      ∑ α ∈ s,
        (∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) * (toMvPoly Q).coeff α :=
  Finset.sum_subset hs fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hα, star_zero, mul_zero, zero_mul]

private lemma fockInner_diag_term (P : BargmannFockSpace σ) (α : σ →₀ ℕ) :
    ((∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) *
      (toMvPoly P).coeff α).re =
      ((∏ i : σ, (α i).factorial : ℕ) : ℝ) * ‖(toMvPoly P).coeff α‖ ^ 2 := by
  have hterm : (∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) *
      (toMvPoly P).coeff α =
      Complex.ofReal (((∏ i : σ, (α i).factorial : ℕ) : ℝ) * ‖(toMvPoly P).coeff α‖ ^ 2) := by
    rw [mul_assoc, Complex.star_def, RCLike.conj_mul]
    push_cast
    rfl
  rw [hterm]
  exact Complex.ofReal_re _

noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℂ (BargmannFockSpace σ) where
  inner P Q := ∑ α ∈ (toMvPoly P).support,
    (∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) * (toMvPoly Q).coeff α
  conj_inner_symm P Q := by
    classical
    rw [fockInner_eq_sum_of_subset Q P Finset.subset_union_right,
      fockInner_eq_sum_of_subset P Q Finset.subset_union_left, starRingEnd_apply, star_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      simp only [star_mul, star_prod, star_natCast, star_star]
      ring
  add_left P₁ P₂ Q := by
    classical
    rw [fockInner_eq_sum_of_subset (P₁ + P₂) Q MvPolynomial.support_add,
      fockInner_eq_sum_of_subset P₁ Q (Finset.subset_union_left (s₂ := (toMvPoly P₂).support)),
      fockInner_eq_sum_of_subset P₂ Q (Finset.subset_union_right (s₁ := (toMvPoly P₁).support)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      simp only [toMvPoly_add, AddMonoidAlgebra.coeff_add, add_apply, star_add]
      ring
  smul_left P Q c := by
    rw [fockInner_eq_sum_of_subset (c • P) Q MvPolynomial.support_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      simp only [toMvPoly_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
        star_mul', starRingEnd_apply]
      ring
  re_inner_nonneg P := by
    change 0 ≤ (∑ α ∈ (toMvPoly P).support,
      (∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) * (toMvPoly P).coeff α).re
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun α _ ↦ by rw [fockInner_diag_term]; positivity
  definite P h := by
    have hre : (∑ α ∈ (toMvPoly P).support,
        (∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) *
          (toMvPoly P).coeff α).re = 0 := congrArg Complex.re h
    rw [Complex.re_sum, Finset.sum_eq_zero_iff_of_nonneg] at hre
    · apply toMvPoly_injective
      ext α
      rw [toMvPoly_zero, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
      by_cases hα : α ∈ (toMvPoly P).support
      · rcases mul_eq_zero.mp ((fockInner_diag_term P α).symm.trans (hre α hα)) with hfac | hnsq
        · exact absurd (Nat.cast_eq_zero.mp hfac)
            (Nat.ne_of_gt (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)))
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
      · exact MvPolynomial.notMem_support_iff.mp hα
    · intro α _
      rw [fockInner_diag_term]
      positivity

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BargmannFockSpace σ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (BargmannFockSpace σ) :=
  InnerProductSpace.ofCore _

/-- Explicit sum formula for the Bargmann–Fock inner product `⟪P, Q⟫_ℂ`. -/
theorem inner_def (P Q : BargmannFockSpace σ) :
    ⟪P, Q⟫_ℂ = ∑ α ∈ (toMvPoly P).support,
      (∏ i : σ, ((α i).factorial : ℂ)) * star ((toMvPoly P).coeff α) * (toMvPoly Q).coeff α :=
  rfl

/-- Orthogonality and factorial norm-squared of monomials in `BargmannFockSpace σ`. -/
theorem inner_ofMvPoly_monomial [DecidableEq σ] (α β : σ →₀ ℕ) :
    ⟪ofMvPoly (MvPolynomial.monomial α 1), ofMvPoly (MvPolynomial.monomial β 1)⟫_ℂ =
      if α = β then ∏ i : σ, ((α i).factorial : ℂ) else 0 := by
  have hsupp : (MvPolynomial.monomial α (1 : ℂ)).support = {α} := by
    rw [MvPolynomial.support_monomial]
    split_ifs with h
    · exact absurd h one_ne_zero
    · rfl
  rw [inner_def, toMvPoly_ofMvPoly, toMvPoly_ofMvPoly, hsupp, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  split_ifs <;> simp_all [eq_comm]

end Inner

end BargmannFockSpace

export BargmannFockSpace (toMvPoly ofMvPoly)

section FockRep

/-- The Bargmann–Fock representation of `WeylAlgebra ℂ σ` on `BargmannFockSpace σ`, transporting
`toPolynomialEndAlgHom ℂ σ` along `BargmannFockSpace.linearEquivMvPoly`. -/
@[expose] noncomputable def fockRep (σ : Type*) :
    WeylAlgebra ℂ σ →ₐ[ℂ] (BargmannFockSpace σ →ₗ[ℂ] BargmannFockSpace σ) :=
  (BargmannFockSpace.linearEquivMvPoly.symm.conjAlgEquiv (R := ℂ)).toAlgHom.comp
    (toPolynomialEndAlgHom ℂ σ)

/-- Definitional equality for `WeylAlgebra.fockRep`. -/
theorem fockRep_def (σ : Type*) :
    fockRep σ =
      (BargmannFockSpace.linearEquivMvPoly.symm.conjAlgEquiv (R := ℂ)).toAlgHom.comp
        (toPolynomialEndAlgHom ℂ σ) := rfl

/-- Faithfulness of the Bargmann–Fock representation `fockRep σ`. -/
theorem fockRep_injective (σ : Type*) : Function.Injective (fockRep σ) :=
  (BargmannFockSpace.linearEquivMvPoly.symm.conjAlgEquiv (R := ℂ)).injective.comp
    (toPolynomialEndAlgHom_injective ℂ σ)

section FockRepApply

variable {σ : Type*}

/-- Compatibility of `toMvPoly` with `fockRep σ`. -/
@[simp, grind =] theorem toMvPoly_fockRep (w : WeylAlgebra ℂ σ) (P : BargmannFockSpace σ) :
    toMvPoly (fockRep σ w P) = toPolynomialEndAlgHom ℂ σ w (toMvPoly P) := rfl

/-- Action of creation generator `X ℂ i` in the Bargmann–Fock representation. -/
@[simp, grind =] theorem fockRep_X (i : σ) (P : BargmannFockSpace σ) :
    fockRep σ (X ℂ i) P = ofMvPoly (MvPolynomial.X i * toMvPoly P) := by
  apply BargmannFockSpace.toMvPoly_injective
  simp [toPolynomialEndAlgHom_X ℂ]

/-- Action of annihilation generator `D ℂ i` in the Bargmann–Fock representation. -/
@[simp, grind =] theorem fockRep_D (i : σ) (P : BargmannFockSpace σ) :
    fockRep σ (D ℂ i) P = ofMvPoly (MvPolynomial.pderiv i (toMvPoly P)) := by
  apply BargmannFockSpace.toMvPoly_injective
  simp [toPolynomialEndAlgHom_D ℂ]

end FockRepApply

variable {σ : Type*} [Fintype σ]

private lemma inner_fockRep_X_monomial (i : σ) (α β : σ →₀ ℕ) :
    ⟪fockRep σ (X ℂ i) (ofMvPoly (MvPolynomial.monomial α 1)),
        ofMvPoly (MvPolynomial.monomial β 1)⟫_ℂ =
      ⟪ofMvPoly (MvPolynomial.monomial α 1),
        fockRep σ (D ℂ i) (ofMvPoly (MvPolynomial.monomial β 1))⟫_ℂ := by
  classical
  -- Step 1: Evaluate both generator actions on basis monomials.
  have hX : fockRep σ (X ℂ i) (ofMvPoly (MvPolynomial.monomial α 1)) =
      ofMvPoly (MvPolynomial.monomial (α + Finsupp.single i 1) 1) := by
    rw [fockRep_X, BargmannFockSpace.toMvPoly_ofMvPoly, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  have hD : fockRep σ (D ℂ i) (ofMvPoly (MvPolynomial.monomial β 1)) =
      (β i : ℂ) • ofMvPoly (MvPolynomial.monomial (β - Finsupp.single i 1) 1) := by
    rw [fockRep_D, BargmannFockSpace.toMvPoly_ofMvPoly, MvPolynomial.pderiv_monomial, one_mul,
      ← BargmannFockSpace.ofMvPoly_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hX, hD, BargmannFockSpace.inner_ofMvPoly_monomial, inner_smul_right,
    BargmannFockSpace.inner_ofMvPoly_monomial]
  -- Step 2: Compare the factorial inner-product weights when `β i = 0` vs `β i ≠ 0`.
  rcases eq_or_ne (β i) 0 with hβ0 | hβ_ne
  · rw [ite_eq_right (fun h ↦ by have hi := congrArg (· i) h; simp [hβ0] at hi),
      hβ0, Nat.cast_zero, zero_mul]
  · have hiff : α + Finsupp.single i 1 = β ↔ α = β - Finsupp.single i 1 :=
      ⟨fun h ↦ by subst h; ext j; simp,
        fun h ↦ by subst h; exact Finsupp.sub_add_single_one_cancel hβ_ne⟩
    split_ifs with h₁ h₂ h₂
    · subst h₁
      have herase := Finset.mul_prod_erase (Finset.univ : Finset σ)
        (fun j : σ ↦ (((α + Finsupp.single i (1 : ℕ)) j).factorial : ℂ)) (Finset.mem_univ i)
      have herase_α := Finset.mul_prod_erase (Finset.univ : Finset σ)
        (fun j : σ ↦ ((α j).factorial : ℂ)) (Finset.mem_univ i)
      have hsub : ∏ j ∈ Finset.univ.erase i,
          (((α + Finsupp.single i (1 : ℕ)) j).factorial : ℂ) =
          ∏ j ∈ Finset.univ.erase i, ((α j).factorial : ℂ) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
      rw [← herase, hsub, add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
        Nat.cast_mul, mul_assoc, herase_α]
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · rw [mul_zero]

private lemma inner_fockRep_X (i : σ) (P Q : BargmannFockSpace σ) :
    ⟪fockRep σ (X ℂ i) P, Q⟫_ℂ = ⟪P, fockRep σ (D ℂ i) Q⟫_ℂ := by
  have hmon : ∀ (α : σ →₀ ℕ) (q : MvPolynomial σ ℂ),
      ⟪fockRep σ (X ℂ i) (ofMvPoly (MvPolynomial.monomial α 1)), ofMvPoly q⟫_ℂ =
        ⟪ofMvPoly (MvPolynomial.monomial α 1), fockRep σ (D ℂ i) (ofMvPoly q)⟫_ℂ := by
    intro α q
    induction q using MvPolynomial.induction_on' with
    | monomial β d =>
      have hmd : ofMvPoly (MvPolynomial.monomial β d) =
          d • ofMvPoly (MvPolynomial.monomial β 1) := by
        rw [← BargmannFockSpace.ofMvPoly_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmd, map_smul, inner_smul_right, inner_smul_right, inner_fockRep_X_monomial]
    | add q₁ q₂ ih₁ ih₂ =>
      rw [BargmannFockSpace.ofMvPoly_add, map_add, inner_add_right, inner_add_right, ih₁, ih₂]
  have hP : ∀ p : MvPolynomial σ ℂ,
      ⟪fockRep σ (X ℂ i) (ofMvPoly p), Q⟫_ℂ = ⟪ofMvPoly p, fockRep σ (D ℂ i) Q⟫_ℂ := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      have hmc : ofMvPoly (MvPolynomial.monomial α c) =
          c • ofMvPoly (MvPolynomial.monomial α 1) := by
        rw [← BargmannFockSpace.ofMvPoly_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmc, map_smul, inner_smul_left, inner_smul_left]
      congr 1
      exact hmon α (toMvPoly Q)
    | add p₁ p₂ ih₁ ih₂ =>
      rw [BargmannFockSpace.ofMvPoly_add, map_add, inner_add_left, inner_add_left, ih₁, ih₂]
  exact hP (toMvPoly P)

/-- **Exact $*$-adjointness of `fockRep` (left)**: for every `w : WeylAlgebra ℂ σ` and `P, Q`,
`⟪fockRep σ w P, Q⟫_ℂ = ⟪P, fockRep σ (star w) Q⟫_ℂ`. -/
theorem inner_fockRep_left (w : WeylAlgebra ℂ σ) (P Q : BargmannFockSpace σ) :
    ⟪fockRep σ w P, Q⟫_ℂ = ⟪P, fockRep σ (star w) Q⟫_ℂ := by
  induction w using induction_on generalizing P Q with
  | halg z =>
    rw [star_algebraMap, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, inner_smul_left, inner_smul_right]
    rfl
  | hX i =>
    rw [star_X]
    exact inner_fockRep_X i P Q
  | hD i =>
    rw [star_D, ← inner_conj_symm (fockRep σ (D ℂ i) P) Q, ← inner_fockRep_X i Q P,
      inner_conj_symm]
  | hadd u v ihu ihv =>
    rw [star_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_left,
      inner_add_right, ihu, ihv]
  | hmul u v ihu ihv =>
    rw [star_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ihu, ihv]

/-- **Exact $*$-adjointness of `fockRep` (right)**: for every `w : WeylAlgebra ℂ σ` and `P, Q`,
`⟪P, fockRep σ w Q⟫_ℂ = ⟪fockRep σ (star w) P, Q⟫_ℂ`. -/
theorem inner_fockRep_right (w : WeylAlgebra ℂ σ) (P Q : BargmannFockSpace σ) :
    ⟪P, fockRep σ w Q⟫_ℂ = ⟪fockRep σ (star w) P, Q⟫_ℂ := by
  rw [← star_star w, ← inner_fockRep_left, star_star]

/-- An element `w : WeylAlgebra ℂ σ` is self-adjoint if and only if its Bargmann–Fock operator
`fockRep σ w` is symmetric. -/
theorem isSelfAdjoint_iff_isSymmetric_fockRep (w : WeylAlgebra ℂ σ) :
    IsSelfAdjoint w ↔ (fockRep σ w).IsSymmetric := by
  refine ⟨fun hw P Q ↦ ?_, fun hsym ↦ fockRep_injective σ <| LinearMap.ext fun Q ↦ ?_⟩
  · rw [inner_fockRep_left, hw.star_eq]
  · exact ext_inner_left ℂ fun P ↦ (inner_fockRep_left w P Q).symm.trans (hsym P Q)

end FockRep

/-! ### 2. Unitary Bogoliubov mode-mixing equivalences -/

section UnitaryBogoliubov

private lemma sum_smul_matrix_unitary {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [AddCommMonoid M] [Module ℂ M] (A : Matrix β α ℂ) (B : Matrix α β ℂ) (hBA : B * A = 1)
    (v : α → M) (a : α) :
    (∑ b : β, A b a • ∑ a' : α, B a' b • v a') = v a := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single a]
  · simp_rw [smul_smul, ← Finset.sum_smul]
    have h1 : (∑ b : β, A b a * B a b) = (B * A) a a := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [h1, hBA, Matrix.one_apply_eq, one_smul]
  · intro a' _ ha'
    simp_rw [smul_smul, ← Finset.sum_smul]
    have h0 : (∑ b : β, A b a * B a' b) = (B * A) a' a := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [h0, hBA, Matrix.one_apply_ne ha', zero_smul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma unitary_commutator_aux {σ τ : Type*} [Fintype σ]
    (U : Matrix σ τ ℂ) (j₁ j₂ : τ) :
    (∑ i₁ : σ, star (U i₁ j₁) • D ℂ i₁) * (∑ i₂ : σ, U i₂ j₂ • X ℂ i₂) -
      (∑ i₂ : σ, U i₂ j₂ • X ℂ i₂) * (∑ i₁ : σ, star (U i₁ j₁) • D ℂ i₁) =
      ((Uᴴ * U) j₁ j₂) • (1 : WeylAlgebra ℂ σ) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i₂ i₁ ↦ U i₂ j₂ • star (U i₁ j₁) • (D ℂ i₁ * X ℂ i₂))]
  simp_rw [← Finset.sum_sub_distrib]
  have hrow : ∀ i₁ : σ,
      (∑ i₂ : σ, (U i₂ j₂ • (star (U i₁ j₁) • (D ℂ i₁ * X ℂ i₂)) -
        star (U i₁ j₁) • (U i₂ j₂ • (X ℂ i₂ * D ℂ i₁)))) =
        (star (U i₁ j₁) * U i₁ j₂) • (1 : WeylAlgebra ℂ σ) := by
    intro i₁
    rw [Finset.sum_eq_single i₁]
    · rw [smul_smul, smul_smul, mul_comm (U i₁ j₂) (star (U i₁ j₁)), ← smul_sub,
        D_mul_X_sub_X_mul_D_self]
    · intro i₂ _ hi₂
      rw [smul_smul, smul_smul, mul_comm (U i₂ j₂) (star (U i₁ j₁)), ← smul_sub,
        D_mul_X_of_ne hi₂.symm, sub_self, smul_zero]
    · intro hi₁
      exact absurd (Finset.mem_univ i₁) hi₁
  rw [Finset.sum_congr rfl fun i₁ _ ↦ hrow i₁, ← Finset.sum_smul]
  rfl

private theorem isWeylPair_unitary {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) :
    IsWeylPair (fun j : τ ↦ ∑ i : σ, U i j • X ℂ i)
      (fun j : τ ↦ ∑ i : σ, star (U i j) • D ℂ i) := by
  refine ⟨fun j₁ j₂ ↦ ?_, fun j₁ j₂ ↦ ?_, fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_⟩
  · simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by
      rw [smul_smul, smul_smul, mul_comm (U i₁ j₁), X_mul_X i₁ i₂]
  · simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by
      rw [smul_smul, smul_smul, mul_comm (star (U i₁ j₁)), D_mul_D i₁ i₂]
  · have h := unitary_commutator_aux U j₁ j₂
    rw [hU₁, Matrix.one_apply_ne hj, zero_smul] at h
    exact sub_eq_zero.mp h
  · have h := unitary_commutator_aux U j j
    rw [hU₁, Matrix.one_apply_eq, one_smul] at h
    exact eq_add_of_sub_eq' h

private noncomputable def weylUnitaryAlgHom {σ τ : Type*} [Fintype σ]
    [DecidableEq τ] (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) :
    WeylAlgebra ℂ τ →ₐ[ℂ] WeylAlgebra ℂ σ :=
  lift ℂ ⟨(fun j : τ ↦ ∑ i : σ, U i j • X ℂ i, fun j : τ ↦ ∑ i : σ, star (U i j) • D ℂ i),
    isWeylPair_unitary U hU₁⟩

private lemma weylUnitaryAlgHom_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix β α ℂ) (hA : Aᴴ * A = 1) (B : Matrix α β ℂ) (hB : Bᴴ * B = 1)
    (hBA : B * A = 1) :
    (weylUnitaryAlgHom B hB).comp (weylUnitaryAlgHom A hA) = AlgHom.id ℂ (WeylAlgebra ℂ α) := by
  apply algHom_ext
  · intro a
    simp only [AlgHom.comp_apply, AlgHom.id_apply, weylUnitaryAlgHom, lift_X, map_sum, map_smul]
    exact sum_smul_matrix_unitary A B hBA (X ℂ) a
  · intro a
    simp only [AlgHom.comp_apply, AlgHom.id_apply, weylUnitaryAlgHom, lift_D, map_sum, map_smul]
    have hBA_star :
        Matrix.of (fun i j ↦ star (B i j)) * Matrix.of (fun i j ↦ star (A i j)) = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.of_apply]
      have hsum : (∑ k : β, star (B i k) * star (A k j)) = star ((B * A) i j) := by
        rw [Matrix.mul_apply, star_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, mul_comm]
      rw [hsum, hBA, Matrix.one_apply]
      split_ifs <;> simp
    exact sum_smul_matrix_unitary (Matrix.of fun i j ↦ star (A i j))
      (Matrix.of fun i j ↦ star (B i j)) hBA_star (D ℂ) a

/-- **Unitary Bogoliubov Weyl algebra isomorphism**: a unitary matrix `U : Matrix σ τ ℂ`
(`Uᴴ * U = 1` and `U * Uᴴ = 1`) induces `WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ` sending
`X ℂ j ↦ ∑ i, U i j • X ℂ i` and `D ℂ j ↦ ∑ i, star (U i j) • D ℂ i`. -/
noncomputable def weylUnitaryAlgEquiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) :
    WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ :=
  have hU_conj : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hU₂
  AlgEquiv.ofAlgHom (weylUnitaryAlgHom U hU₁) (weylUnitaryAlgHom Uᴴ hU_conj)
    (weylUnitaryAlgHom_comp Uᴴ hU_conj U hU₁ (by simpa only [Matrix.conjTranspose_conjTranspose]))
    (weylUnitaryAlgHom_comp U hU₁ Uᴴ hU_conj hU₁)

/-- Action of `weylUnitaryAlgEquiv` on creation generators `X ℂ j`. -/
@[simp] theorem weylUnitaryAlgEquiv_X {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (j : τ) :
    weylUnitaryAlgEquiv U hU₁ hU₂ (X ℂ j) = ∑ i : σ, U i j • X ℂ i := by
  unfold weylUnitaryAlgEquiv
  exact lift_X _ j

/-- Action of `weylUnitaryAlgEquiv` on annihilation generators `D ℂ j`. -/
@[simp] theorem weylUnitaryAlgEquiv_D {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (j : τ) :
    weylUnitaryAlgEquiv U hU₁ hU₂ (D ℂ j) = ∑ i : σ, star (U i j) • D ℂ i := by
  unfold weylUnitaryAlgEquiv
  exact lift_D _ j

/-- `weylUnitaryAlgEquiv` commutes with the canonical $*$-involution on `WeylAlgebra`. -/
theorem weylUnitaryAlgEquiv_star {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (w : WeylAlgebra ℂ τ) :
    weylUnitaryAlgEquiv U hU₁ hU₂ (star w) = star (weylUnitaryAlgEquiv U hU₁ hU₂ w) := by
  induction w using induction_on with
  | halg z =>
    rw [star_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes, star_algebraMap]
  | hX j =>
    rw [star_X, weylUnitaryAlgEquiv_D, weylUnitaryAlgEquiv_X, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_smul, star_X]
  | hD j =>
    rw [star_D, weylUnitaryAlgEquiv_X, weylUnitaryAlgEquiv_D, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_smul, star_D, star_star]
  | hadd a b ha hb =>
    rw [star_add, map_add, map_add, star_add, ha, hb]
  | hmul a b ha hb =>
    rw [star_mul, map_mul, map_mul, star_mul, ha, hb]

private noncomputable def fockUnitaryPolyAlgHom {σ τ : Type*} [Fintype σ]
    (U : Matrix σ τ ℂ) : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval (fun j : τ ↦ ∑ i : σ, U i j • MvPolynomial.X i)

private lemma fockUnitaryPolyAlgHom_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (A : Matrix β α ℂ) (B : Matrix α β ℂ) (hBA : B * A = 1) :
    (fockUnitaryPolyAlgHom B).comp (fockUnitaryPolyAlgHom A) =
      AlgHom.id ℂ (MvPolynomial α ℂ) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply, AlgHom.id_apply, fockUnitaryPolyAlgHom, MvPolynomial.aeval_X,
    map_sum, map_smul]
  exact sum_smul_matrix_unitary A B hBA MvPolynomial.X a

private lemma fockUnitaryPolyAlgHom_X_pderiv {σ τ : Type*} [Fintype σ]
    (U : Matrix σ τ ℂ) (i : σ) (j' : τ) :
    MvPolynomial.pderiv i (fockUnitaryPolyAlgHom U (MvPolynomial.X j')) =
      MvPolynomial.C (U i j') := by
  classical
  simp only [fockUnitaryPolyAlgHom, MvPolynomial.aeval_X, map_sum]
  rw [Finset.sum_eq_single i]
  · change (MvPolynomial.pderiv i).toLinearMap (U i j' • MvPolynomial.X i) = _
    rw [LinearMap.map_smul]
    change U i j' • MvPolynomial.pderiv i (MvPolynomial.X i) = _
    rw [MvPolynomial.pderiv_X_self, Algebra.smul_def, mul_one]
    rfl
  · intro i' _ hi'
    change (MvPolynomial.pderiv i).toLinearMap (U i' j' • MvPolynomial.X i') = 0
    rw [LinearMap.map_smul]
    change U i' j' • MvPolynomial.pderiv i (MvPolynomial.X i') = 0
    rw [MvPolynomial.pderiv_X_of_ne hi', smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma fockUnitaryPolyAlgHom_pderiv {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (j : τ) (p : MvPolynomial τ ℂ) :
    fockUnitaryPolyAlgHom U (MvPolynomial.pderiv j p) =
      ∑ i : σ, star (U i j) • MvPolynomial.pderiv i (fockUnitaryPolyAlgHom U p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [fockUnitaryPolyAlgHom]
  | add p q hp hq =>
    simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p j' hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul]
    let φ := fockUnitaryPolyAlgHom U
    -- Step 1: Distribute scalar weights across the left Leibniz term.
    have h1 : (∑ i : σ, star (U i j) • MvPolynomial.pderiv i (φ p)) * φ (MvPolynomial.X j') =
        ∑ i : σ, star (U i j) • (MvPolynomial.pderiv i (φ p) * φ (MvPolynomial.X j')) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc _ _ _
    -- Step 2: Use unitarity `Uᴴ * U = 1` to identify the right Leibniz term.
    have h2 : φ p * φ (MvPolynomial.pderiv j (MvPolynomial.X j')) =
        ∑ i : σ, star (U i j) • (φ p * MvPolynomial.pderiv i (φ (MvPolynomial.X j'))) := by
      have hsum : (∑ i : σ, star (U i j) • MvPolynomial.C (σ := σ) (U i j')) =
          MvPolynomial.C (σ := σ) ((Uᴴ * U) j j') := by
        rw [Matrix.mul_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, Matrix.conjTranspose_apply,
            RCLike.star_def]
      have hrhs :
          (∑ i : σ, star (U i j) • (φ p * MvPolynomial.pderiv i (φ (MvPolynomial.X j')))) =
          φ p * MvPolynomial.C (σ := σ) ((Uᴴ * U) j j') := by
        rw [← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [fockUnitaryPolyAlgHom_X_pderiv U i j', mul_smul_comm]
      rw [hrhs, hU₁]
      rcases eq_or_ne j' j with rfl | hne
      · rw [Matrix.one_apply_eq, MvPolynomial.C_1, MvPolynomial.pderiv_X_self, map_one]
      · rw [Matrix.one_apply_ne hne.symm, MvPolynomial.C_0, MvPolynomial.pderiv_X_of_ne hne,
          map_zero]
    -- Step 3: Recombine both terms via `Derivation.leibniz`.
    change (∑ i : σ, star (U i j) • MvPolynomial.pderiv i (φ p)) * φ (MvPolynomial.X j') +
        φ p * φ (MvPolynomial.pderiv j (MvPolynomial.X j')) =
      ∑ i : σ, star (U i j) • MvPolynomial.pderiv i (φ p * φ (MvPolynomial.X j'))
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Derivation.leibniz, smul_add, smul_eq_mul, smul_eq_mul, add_comm,
        mul_comm (φ (MvPolynomial.X j'))]

private noncomputable def fockUnitaryLinearEquiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) :
    BargmannFockSpace τ ≃ₗ[ℂ] BargmannFockSpace σ :=
  BargmannFockSpace.linearEquivMvPoly.trans <|
    (AlgEquiv.ofAlgHom (fockUnitaryPolyAlgHom U) (fockUnitaryPolyAlgHom Uᴴ)
      (fockUnitaryPolyAlgHom_comp Uᴴ U
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hU₂))
      (fockUnitaryPolyAlgHom_comp U Uᴴ hU₁)).toLinearEquiv.trans
      BargmannFockSpace.linearEquivMvPoly.symm

private lemma toMvPoly_fockUnitaryLinearEquiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (P : BargmannFockSpace τ) :
    toMvPoly (fockUnitaryLinearEquiv U hU₁ hU₂ P) = fockUnitaryPolyAlgHom U (toMvPoly P) := rfl

private lemma fockUnitaryLinearEquiv_intertwine {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (w : WeylAlgebra ℂ τ) (P : BargmannFockSpace τ) :
    fockUnitaryLinearEquiv U hU₁ hU₂ (fockRep τ w P) =
      fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ w) (fockUnitaryLinearEquiv U hU₁ hU₂ P) := by
  induction w using induction_on generalizing P with
  | halg z =>
    rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | hX j =>
    apply BargmannFockSpace.toMvPoly_injective
    rw [weylUnitaryAlgEquiv_X, fockRep_X, toMvPoly_fockUnitaryLinearEquiv,
      BargmannFockSpace.toMvPoly_ofMvPoly, map_mul, toMvPoly_fockRep, map_sum,
      LinearMap.sum_apply, toMvPoly_fockUnitaryLinearEquiv]
    simp only [fockUnitaryPolyAlgHom, MvPolynomial.aeval_X, map_smul, LinearMap.smul_apply,
      toPolynomialEndAlgHom_X ℂ, MvPolynomial.weylMulX_apply, Finset.sum_mul, smul_mul_assoc]
  | hD j =>
    apply BargmannFockSpace.toMvPoly_injective
    rw [weylUnitaryAlgEquiv_D, fockRep_D, toMvPoly_fockUnitaryLinearEquiv,
      BargmannFockSpace.toMvPoly_ofMvPoly, fockUnitaryPolyAlgHom_pderiv U hU₁ j,
      toMvPoly_fockRep, map_sum, LinearMap.sum_apply, toMvPoly_fockUnitaryLinearEquiv]
    simp only [map_smul, LinearMap.smul_apply, toPolynomialEndAlgHom_D ℂ,
      MvPolynomial.weylPderiv_apply]
  | hadd a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | hmul a b ha hb =>
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ha, hb]

private noncomputable def fockVac (σ : Type*) : BargmannFockSpace σ := ofMvPoly 1

private lemma inner_fockVac_self (σ : Type*) [Fintype σ] : ⟪fockVac σ, fockVac σ⟫_ℂ = 1 := by
  classical
  have h1 : fockVac σ = ofMvPoly (MvPolynomial.monomial 0 1) := by simp [fockVac]
  rw [h1, BargmannFockSpace.inner_ofMvPoly_monomial]
  simp

private lemma fockRep_D_fockVac {σ : Type*} (i : σ) :
    fockRep σ (D ℂ i) (fockVac σ) = 0 := by
  apply BargmannFockSpace.toMvPoly_injective
  simp [fockVac]

private lemma inner_fockVac_fockRep_X {σ : Type*} [Fintype σ] (i : σ) (Q : BargmannFockSpace σ) :
    ⟪fockVac σ, fockRep σ (X ℂ i) Q⟫_ℂ = 0 := by
  rw [← star_D, ← inner_fockRep_left, fockRep_D_fockVac, inner_zero_left]

private lemma vacuum_expectation_unitary {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (u : WeylAlgebra ℂ τ) :
    ⟪fockVac σ, fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ u) (fockVac σ)⟫_ℂ =
      ⟪fockVac τ, fockRep τ u (fockVac τ)⟫_ℂ := by
  classical
  -- Step 1: Transformed creation and annihilation operators preserve vacuum annihilation.
  have hΨD : ∀ j : τ,
      fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ (D ℂ j)) (fockVac σ) = 0 := by
    intro j
    rw [weylUnitaryAlgEquiv_D, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, fockRep_D_fockVac, smul_zero]
  have hΨX : ∀ (j : τ) (Q : BargmannFockSpace σ),
      ⟪fockVac σ, fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ (X ℂ j)) Q⟫_ℂ = 0 := by
    intro j Q
    rw [weylUnitaryAlgEquiv_X, map_sum, LinearMap.sum_apply, inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_fockVac_fockRep_X, mul_zero]
  -- Step 2: Verify vacuum expectation invariance on every PBW basis monomial.
  have hbasis : ∀ p : (τ →₀ ℕ) × (τ →₀ ℕ),
      ⟪fockVac σ, fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ (universalPbwBasis ℂ τ p))
        (fockVac σ)⟫_ℂ =
        ⟪fockVac τ, fockRep τ (universalPbwBasis ℂ τ p) (fockVac τ)⟫_ℂ := by
    rintro ⟨α, β⟩
    rw [universalPbwBasis_apply]
    by_cases hβ : β = 0
    · subst hβ
      rw [DMonomial_zero, mul_one]
      by_cases hα : α = 0
      · subst hα
        simp only [XMonomial_zero, map_one, Module.End.one_eq_id, LinearMap.id_coe, id_eq,
          inner_fockVac_self]
      · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hα
        have hsplit : α = Finsupp.single j 1 + (α - Finsupp.single j 1) := by
          rw [add_comm]
          exact (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hj)).symm
        rw [hsplit, XMonomial_add, XMonomial_single_one, map_mul, map_mul, mul_apply_eq_comp,
          map_mul, mul_apply_eq_comp, hΨX, inner_fockVac_fockRep_X]
    · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβ
      have hsplit : β = (β - Finsupp.single j 1) + Finsupp.single j 1 :=
        (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hj)).symm
      rw [hsplit, DMonomial_add, DMonomial_single_one, ← mul_assoc,
        map_mul, map_mul, mul_apply_eq_comp, hΨD, map_zero, inner_zero_right,
        map_mul, mul_apply_eq_comp, fockRep_D_fockVac, map_zero, inner_zero_right]
  -- Step 3: Expand `u` in the PBW basis and combine linearly.
  let c := (universalPbwBasis ℂ τ).repr u
  have hu : u = ∑ p ∈ c.support, c p • universalPbwBasis ℂ τ p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((universalPbwBasis ℂ τ).linearCombination_repr u).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    inner_smul_right]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hbasis p]

/-- **Unitary Bogoliubov mode-mixing equivalence on Bargmann–Fock space**: a unitary matrix
`U : Matrix σ τ ℂ` (`Uᴴ * U = 1` and `U * Uᴴ = 1`) induces
`BargmannFockSpace τ ≃ₗᵢ[ℂ] BargmannFockSpace σ` sending `ofMvPoly (MvPolynomial.X j)` to
`∑ i : σ, U i j • ofMvPoly (MvPolynomial.X i)`. -/
noncomputable def fockUnitaryEquiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) :
    BargmannFockSpace τ ≃ₗᵢ[ℂ] BargmannFockSpace σ :=
  { fockUnitaryLinearEquiv U hU₁ hU₂ with
    norm_map' := fun P ↦ by
      -- Step 1: Express `P` as `fockRep τ wP (fockVac τ)` via `ofMvPolynomialX`.
      let Φ := fockUnitaryLinearEquiv U hU₁ hU₂
      let wP := ofMvPolynomialX ℂ τ (toMvPoly P)
      have hwP : fockRep τ wP (fockVac τ) = P := by
        apply BargmannFockSpace.toMvPoly_injective
        simp [wP, fockVac]
      have hΦvac : Φ (fockVac τ) = fockVac σ := by
        apply BargmannFockSpace.toMvPoly_injective
        simp [Φ, fockUnitaryLinearEquiv, fockUnitaryPolyAlgHom, fockVac]
      have hΦP : Φ P = fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ wP) (fockVac σ) := by
        rw [← hwP, fockUnitaryLinearEquiv_intertwine, hΦvac]
      -- Step 2: Transfer inner products via $*$-adjointness and vacuum expectation invariance.
      have hinner : ⟪Φ P, Φ P⟫_ℂ = ⟪P, P⟫_ℂ := by
        calc
          ⟪Φ P, Φ P⟫_ℂ
            = ⟪fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ wP) (fockVac σ),
                fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ wP) (fockVac σ)⟫_ℂ := by rw [hΦP]
          _ = ⟪fockVac σ, fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ (star wP * wP))
                (fockVac σ)⟫_ℂ := by
                rw [inner_fockRep_left, ← mul_apply_eq_comp, ← map_mul,
                  ← weylUnitaryAlgEquiv_star, ← map_mul]
          _ = ⟪fockVac τ, fockRep τ (star wP * wP) (fockVac τ)⟫_ℂ :=
                vacuum_expectation_unitary U hU₁ hU₂ (star wP * wP)
          _ = ⟪P, P⟫_ℂ := by rw [map_mul, mul_apply_eq_comp, ← inner_fockRep_left, hwP]
      have hsq : ‖Φ P‖ ^ 2 = ‖P‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Polynomial action formula for `fockUnitaryEquiv U hU₁ hU₂`. -/
@[simp] theorem toMvPoly_fockUnitaryEquiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (P : BargmannFockSpace τ) :
    toMvPoly (fockUnitaryEquiv U hU₁ hU₂ P) =
      MvPolynomial.aeval (fun j : τ ↦ ∑ i : σ, U i j • MvPolynomial.X i) (toMvPoly P) := by
  unfold fockUnitaryEquiv
  rfl

/-- Action of `fockUnitaryEquiv U hU₁ hU₂` on single-variable coordinate states
`ofMvPoly (MvPolynomial.X j)`. -/
@[simp] theorem fockUnitaryEquiv_ofMvPoly_X {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (j : τ) :
    fockUnitaryEquiv U hU₁ hU₂ (ofMvPoly (MvPolynomial.X j)) =
      ∑ i : σ, U i j • ofMvPoly (MvPolynomial.X i) := by
  apply BargmannFockSpace.toMvPoly_injective
  rw [toMvPoly_fockUnitaryEquiv, BargmannFockSpace.toMvPoly_ofMvPoly, MvPolynomial.aeval_X]
  change (∑ i : σ, U i j • MvPolynomial.X i) =
    BargmannFockSpace.linearEquivMvPoly (∑ i : σ, U i j • ofMvPoly (MvPolynomial.X i))
  simp

/-- `fockUnitaryEquiv U hU₁ hU₂` intertwines `fockRep τ` with `fockRep σ` via
`weylUnitaryAlgEquiv U hU₁ hU₂`. -/
theorem fockUnitaryEquiv_intertwine_fockRep {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (w : WeylAlgebra ℂ τ) (P : BargmannFockSpace τ) :
    fockUnitaryEquiv U hU₁ hU₂ (fockRep τ w P) =
      fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ w) (fockUnitaryEquiv U hU₁ hU₂ P) :=
  fockUnitaryLinearEquiv_intertwine U hU₁ hU₂ w P

end UnitaryBogoliubov

/-! ### 3. Total number operator and finite-dimensional $n$-particle sectors -/

section ParticleSectors

/-- The total particle number operator $N = \sum_{i \in \sigma} X_i D_i$ in `WeylAlgebra R σ`. -/
@[expose] def totalNumberOp (R σ : Type*) [CommSemiring R] [Fintype σ] : WeylAlgebra R σ :=
  ∑ i : σ, X R i * D R i

/-- Definitional equality for `WeylAlgebra.totalNumberOp`. -/
theorem totalNumberOp_def (R σ : Type*) [CommSemiring R] [Fintype σ] :
    totalNumberOp R σ = ∑ i : σ, X R i * D R i := rfl

/-- `totalNumberOp R σ` is self-adjoint over any commutative $*$-ring `R`. -/
@[simp] theorem isSelfAdjoint_totalNumberOp (R σ : Type*) [CommRing R] [StarRing R] [Fintype σ] :
    IsSelfAdjoint (totalNumberOp R σ) := by
  rw [isSelfAdjoint_iff, totalNumberOp_def, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (isSelfAdjoint_X_mul_D i).star_eq

private lemma toPolynomialEndAlgHom_totalNumberOp_monomial {R σ : Type*} [CommSemiring R]
    [Fintype σ] (α : σ →₀ ℕ) (c : R) :
    toPolynomialEndAlgHom R σ (totalNumberOp R σ) (MvPolynomial.monomial α c) =
      ((α.sum fun _ k ↦ k : ℕ) : R) • MvPolynomial.monomial α c := by
  classical
  rw [totalNumberOp_def, map_sum, LinearMap.sum_apply]
  have hterm : ∀ i : σ,
      toPolynomialEndAlgHom R σ (X R i * D R i) (MvPolynomial.monomial α c) =
        (α i : R) • MvPolynomial.monomial α c := by
    intro i
    rw [map_mul, mul_apply_eq_comp, toPolynomialEndAlgHom_D, toPolynomialEndAlgHom_X]
    simp only [MvPolynomial.weylPderiv_apply, MvPolynomial.weylMulX_apply,
      MvPolynomial.pderiv_monomial]
    rcases eq_or_ne (α i) 0 with h0 | hpos
    · simp [h0]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm (Finsupp.single i 1), Finsupp.sub_add_single_one_cancel hpos,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_comm c]
  simp_rw [hterm, ← Finset.sum_smul]
  rw [Finsupp.sum_fintype α (fun _ k ↦ k) (fun _ ↦ rfl), Nat.cast_sum]

private lemma coeff_toPolynomialEndAlgHom_totalNumberOp {R σ : Type*} [CommSemiring R]
    [Fintype σ] (q : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (toPolynomialEndAlgHom R σ (totalNumberOp R σ) q).coeff α =
      ((α.sum fun _ k ↦ k : ℕ) : R) * q.coeff α := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [toPolynomialEndAlgHom_totalNumberOp_monomial, AddMonoidAlgebra.coeff_smul,
      smul_apply, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with h
    · subst h; rfl
    · simp
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply, ih₁, ih₂, mul_add]

/-- Action of `totalNumberOp` on a homogeneous polynomial of degree `n`:
`fockRep σ (totalNumberOp ℂ σ) P = (n : ℂ) • P`. -/
theorem fockRep_totalNumberOp_of_isHomogeneous {σ : Type*} [Fintype σ] {n : ℕ}
    {P : BargmannFockSpace σ} (hP : (toMvPoly P).IsHomogeneous n) :
    fockRep σ (totalNumberOp ℂ σ) P = (n : ℂ) • P := by
  apply BargmannFockSpace.toMvPoly_injective
  ext α
  rw [toMvPoly_fockRep, coeff_toPolynomialEndAlgHom_totalNumberOp, BargmannFockSpace.toMvPoly_smul,
    AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
  by_cases hcoeff : (toMvPoly P).coeff α = 0
  · simp [hcoeff]
  · have hdeg : (α.sum fun _ k ↦ k) = n := by
      have hw := hP hcoeff
      simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using hw
    rw [hdeg]

/-- The $n$-particle subspace `particleSector σ n` of `BargmannFockSpace σ`, consisting of
homogeneous polynomials of total degree `n`. -/
@[expose] noncomputable def particleSector (σ : Type*) (n : ℕ) :
    Submodule ℂ (BargmannFockSpace σ) :=
  (MvPolynomial.homogeneousSubmodule σ ℂ n).comap
    BargmannFockSpace.linearEquivMvPoly.toLinearMap

/-- Definitional membership characterization of `WeylAlgebra.particleSector`. -/
@[simp] theorem mem_particleSector_iff {σ : Type*} {n : ℕ} {P : BargmannFockSpace σ} :
    P ∈ particleSector σ n ↔ (toMvPoly P).IsHomogeneous n :=
  MvPolynomial.mem_homogeneousSubmodule n (toMvPoly P)

/-- On `particleSector σ n`, `fockRep σ (totalNumberOp ℂ σ)` acts as multiplication by `(n : ℂ)`. -/
theorem fockRep_totalNumberOp_of_mem_particleSector {σ : Type*} [Fintype σ] {n : ℕ}
    {P : BargmannFockSpace σ} (hP : P ∈ particleSector σ n) :
    fockRep σ (totalNumberOp ℂ σ) P = (n : ℂ) • P :=
  fockRep_totalNumberOp_of_isHomogeneous (mem_particleSector_iff.mp hP)

/-- Canonical `ℂ`-linear isomorphism between `particleSector σ n` and
`MvPolynomial.homogeneousSubmodule σ ℂ n`. -/
@[expose] noncomputable def particleSectorEquivHomogeneous (σ : Type*) (n : ℕ) :
    particleSector σ n ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule σ ℂ n where
  toFun P := ⟨toMvPoly P.val, mem_particleSector_iff.mp P.property⟩
  invFun p := ⟨ofMvPoly p.val, mem_particleSector_iff.mpr p.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

instance instFiniteDimensional_particleSector (σ : Type*) [Finite σ] (n : ℕ) :
    FiniteDimensional ℂ (particleSector σ n) :=
  Module.Finite.equiv (particleSectorEquivHomogeneous σ n).symm

/-- Dimension formula for the $n$-particle Fock sector:
`Module.finrank ℂ (particleSector σ n) = Nat.choose (n + Fintype.card σ - 1) n`. -/
theorem finrank_particleSector {σ : Type*} [Fintype σ] {n : ℕ} :
    Module.finrank ℂ (particleSector σ n) = Nat.choose (n + Fintype.card σ - 1) n := by
  rw [(particleSectorEquivHomogeneous σ n).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq,
    Nat.add_comm (Fintype.card σ) n]

/-- Factorial form of `finrank_particleSector` for nonempty mode sets (`0 < Fintype.card σ`). -/
theorem finrank_particleSector_factorial {σ : Type*} [Fintype σ] {n : ℕ}
    (hσ : 0 < Fintype.card σ) :
    Module.finrank ℂ (particleSector σ n) * (n.factorial * (Fintype.card σ - 1).factorial) =
      (n + Fintype.card σ - 1).factorial := by
  rw [finrank_particleSector]
  have hle : n ≤ n + Fintype.card σ - 1 := by omega
  have hsub : n + Fintype.card σ - 1 - n = Fintype.card σ - 1 := by omega
  simpa only [mul_assoc, hsub] using Nat.choose_mul_factorial_mul_factorial hle

private noncomputable def withLpProdSwap {𝕜 A B : Type*} [RCLike 𝕜]
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] :
    WithLp 2 (A × B) ≃ₗᵢ[𝕜] WithLp 2 (B × A) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 𝕜 (A × B)).trans <|
      (LinearEquiv.prodComm 𝕜 A B).trans (WithLp.linearEquiv 2 𝕜 (B × A)).symm
  norm_map' x := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact add_comm _ _

/-- Orthogonal complement decomposition of `BargmannFockSpace σ` relative to the
finite-dimensional $n$-particle sector:
`BargmannFockSpace σ ≃ₗᵢ[ℂ] WithLp 2 (↥(particleSector σ n)ᗮ × ↥(particleSector σ n))`. -/
noncomputable def particleSectorDecomposition (σ : Type*) [Fintype σ] (n : ℕ) :
    BargmannFockSpace σ ≃ₗᵢ[ℂ] WithLp 2 (↥(particleSector σ n)ᗮ × ↥(particleSector σ n)) :=
  (particleSector σ n).orthogonalDecomposition.trans withLpProdSwap

/-- Restriction of `fockRep σ w` to an invariant $n$-particle sector `particleSector σ n`. -/
@[expose] noncomputable def fockRepSector (σ : Type*) (n : ℕ) (w : WeylAlgebra ℂ σ)
    (hw : ∀ P ∈ particleSector σ n, fockRep σ w P ∈ particleSector σ n) :
    ↥(particleSector σ n) →ₗ[ℂ] ↥(particleSector σ n) :=
  (fockRep σ w).restrict hw

/-- Coercion of `fockRepSector` matches `fockRep`. -/
@[simp] theorem coe_fockRepSector_apply {σ : Type*} (n : ℕ) (w : WeylAlgebra ℂ σ)
    (hw : ∀ P ∈ particleSector σ n, fockRep σ w P ∈ particleSector σ n)
    (P : ↥(particleSector σ n)) :
    (fockRepSector σ n w hw P : BargmannFockSpace σ) =
      fockRep σ w (P : BargmannFockSpace σ) :=
  rfl

/-- When `w` is self-adjoint, `fockRepSector σ n w hw` is a symmetric linear operator on
`particleSector σ n`. -/
theorem isSymmetric_fockRepSector {σ : Type*} [Fintype σ] (n : ℕ) (w : WeylAlgebra ℂ σ)
    (hw : ∀ P ∈ particleSector σ n, fockRep σ w P ∈ particleSector σ n)
    (hsa : IsSelfAdjoint w) :
    (fockRepSector σ n w hw).IsSymmetric :=
  ((isSelfAdjoint_iff_isSymmetric_fockRep w).mp hsa).restrict_invariant hw

/-- Restriction of `fockRep σ w` to an invariant orthogonal complement `(particleSector σ n)ᗮ`. -/
@[expose] noncomputable def fockRepComplement (σ : Type*) [Fintype σ] (n : ℕ) (w : WeylAlgebra ℂ σ)
    (hw : ∀ P ∈ (particleSector σ n)ᗮ, fockRep σ w P ∈ (particleSector σ n)ᗮ) :
    ↥(particleSector σ n)ᗮ →ₗ[ℂ] ↥(particleSector σ n)ᗮ :=
  (fockRep σ w).restrict hw

/-- Coercion of `fockRepComplement` matches `fockRep`. -/
@[simp] theorem coe_fockRepComplement_apply {σ : Type*} [Fintype σ] (n : ℕ) (w : WeylAlgebra ℂ σ)
    (hw : ∀ P ∈ (particleSector σ n)ᗮ, fockRep σ w P ∈ (particleSector σ n)ᗮ)
    (P : ↥(particleSector σ n)ᗮ) :
    (fockRepComplement σ n w hw P : BargmannFockSpace σ) =
      fockRep σ w (P : BargmannFockSpace σ) :=
  rfl

/-- When `w` is self-adjoint, `fockRepComplement σ n w hw` is a symmetric linear operator on
`(particleSector σ n)ᗮ`. -/
theorem isSymmetric_fockRepComplement {σ : Type*} [Fintype σ] (n : ℕ) (w : WeylAlgebra ℂ σ)
    (hw : ∀ P ∈ (particleSector σ n)ᗮ, fockRep σ w P ∈ (particleSector σ n)ᗮ)
    (hsa : IsSelfAdjoint w) :
    (fockRepComplement σ n w hw).IsSymmetric :=
  ((isSelfAdjoint_iff_isSymmetric_fockRep w).mp hsa).restrict_invariant hw

/-- Any `w : WeylAlgebra ℂ σ` commuting with `totalNumberOp ℂ σ` leaves every $n$-particle sector
`particleSector σ n` invariant. -/
theorem mem_particleSector_fockRep_of_commute_totalNumberOp {σ : Type*} [Fintype σ]
    {w : WeylAlgebra ℂ σ} (hcomm : Commute w (totalNumberOp ℂ σ)) (n : ℕ)
    {P : BargmannFockSpace σ} (hP : P ∈ particleSector σ n) :
    fockRep σ w P ∈ particleSector σ n := by
  let Q := fockRep σ w P
  have heig : fockRep σ (totalNumberOp ℂ σ) Q = (n : ℂ) • Q := by
    calc
      fockRep σ (totalNumberOp ℂ σ) (fockRep σ w P)
        = fockRep σ (totalNumberOp ℂ σ * w) P := by rw [map_mul, mul_apply_eq_comp]
      _ = fockRep σ (w * totalNumberOp ℂ σ) P := by rw [hcomm.eq]
      _ = fockRep σ w (fockRep σ (totalNumberOp ℂ σ) P) := by rw [map_mul, mul_apply_eq_comp]
      _ = fockRep σ w ((n : ℂ) • P) := by rw [fockRep_totalNumberOp_of_mem_particleSector hP]
      _ = (n : ℂ) • Q := map_smul _ _ _
  rw [mem_particleSector_iff]
  intro α hcoeff
  have hα := congrArg (fun R : BargmannFockSpace σ ↦ (toMvPoly R).coeff α) heig
  dsimp only [Q] at hα
  rw [toMvPoly_fockRep, coeff_toPolynomialEndAlgHom_totalNumberOp, BargmannFockSpace.toMvPoly_smul,
    AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hα
  have hcast : ((α.sum fun _ k ↦ k : ℕ) : ℂ) = (n : ℂ) := mul_right_cancel₀ hcoeff hα
  simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
    Nat.cast_injective hcast

/-- If `w : WeylAlgebra ℂ σ` is self-adjoint and preserves `particleSector σ n`, then `fockRep σ w`
also preserves the orthogonal complement `(particleSector σ n)ᗮ`. -/
theorem mem_orthogonal_particleSector_fockRep_of_isSelfAdjoint {σ : Type*} [Fintype σ]
    {w : WeylAlgebra ℂ σ} (hsa : IsSelfAdjoint w) {n : ℕ}
    (hinv : ∀ P ∈ particleSector σ n, fockRep σ w P ∈ particleSector σ n)
    {Q : BargmannFockSpace σ} (hQ : Q ∈ (particleSector σ n)ᗮ) :
    fockRep σ w Q ∈ (particleSector σ n)ᗮ := by
  rw [Submodule.mem_orthogonal] at hQ ⊢
  intro P hP
  rw [inner_fockRep_right, hsa.star_eq]
  exact hQ (fockRep σ w P) (hinv P hP)

/-- Any `w : WeylAlgebra ℂ σ` commuting with `totalNumberOp ℂ σ` leaves `(particleSector σ n)ᗮ`
invariant for every `n : ℕ`. -/
theorem mem_orthogonal_particleSector_fockRep_of_commute_totalNumberOp {σ : Type*} [Fintype σ]
    {w : WeylAlgebra ℂ σ} (hcomm : Commute w (totalNumberOp ℂ σ)) (n : ℕ)
    {Q : BargmannFockSpace σ} (hQ : Q ∈ (particleSector σ n)ᗮ) :
    fockRep σ w Q ∈ (particleSector σ n)ᗮ := by
  have hstar_comm : Commute (star w) (totalNumberOp ℂ σ) := by
    rw [Commute, SemiconjBy, ← (isSelfAdjoint_totalNumberOp ℂ σ).star_eq, ← star_mul, ← star_mul,
      hcomm.eq]
  rw [Submodule.mem_orthogonal] at hQ ⊢
  intro P hP
  rw [inner_fockRep_right]
  exact hQ (fockRep σ (star w) P)
    (mem_particleSector_fockRep_of_commute_totalNumberOp hstar_comm n hP)

/-- On `particleSector σ n`, `fockRepSector` of `totalNumberOp ℂ σ` acts as
`(n : ℂ) • LinearMap.id`. -/
theorem fockRepSector_totalNumberOp (σ : Type*) [Fintype σ] (n : ℕ) :
    fockRepSector σ n (totalNumberOp ℂ σ)
      (fun _ hP ↦ mem_particleSector_fockRep_of_commute_totalNumberOp
        (Commute.refl (totalNumberOp ℂ σ)) n hP) =
      (n : ℂ) • LinearMap.id := by
  ext P
  exact fockRep_totalNumberOp_of_mem_particleSector P.property

end ParticleSectors

end BargmannFock

end WeylAlgebra
