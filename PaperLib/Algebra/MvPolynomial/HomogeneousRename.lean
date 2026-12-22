/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.Data.Finsupp.MapDomain
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Variable Renaming for Homogeneous and Weighted-Homogeneous Multivariate Polynomials

This module develops variable-renaming reflection, component equivariance, submodule invariance,
and degree bounds for weighted-homogeneous and standard homogeneous multivariate polynomials over
arbitrary commutative semirings `R`, index types `σ, τ`, and additive commutative weight monoids
`M`, complementing Mathlib's `MvPolynomial.IsHomogeneous.rename_isHomogeneous` /
`rename_isHomogeneous_iff` and TauCeti's `MvPolynomial.IsWeightedHomogeneous.rename` /
`isWeightedHomogeneous_rename_equiv_iff`. All results are proved unconditionally under standard
Lean axioms.

1. **Weighted homogeneity under variable renaming**:
   for `f : σ → τ` and `w : τ → M`, `MvPolynomial.rename f` commutes with weighted homogeneous
   components (`PaperLib.MvPolynomial.rename_weightedHomogeneousComponent`), preserves membership
   in weighted homogeneous submodules
   (`PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule`), satisfies
   `(rename f P).weightedTotalDegree w ≤ P.weightedTotalDegree (w ∘ f)`
   (`PaperLib.MvPolynomial.weightedTotalDegree_rename_le`), and reflects `w`-homogeneity,
   submodule membership, and weighted total degree (for general weight monoids `M`) whenever `f`
   is injective (`PaperLib.MvPolynomial.isWeightedHomogeneous_rename_iff`,
   `PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule_iff`,
   `PaperLib.MvPolynomial.weightedTotalDegree_rename_eq_of_injective`).
2. **Standard homogeneity under variable renaming**:
   submodule invariance for `MvPolynomial.homogeneousSubmodule` under renaming
   (`PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule`,
   `PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule_iff`), plus
   `PaperLib.MvPolynomial.isHomogeneous_rename` retained for downstream callers pending migration
   to `MvPolynomial.IsHomogeneous.rename_isHomogeneous`.

## Main results

* `PaperLib.MvPolynomial.isWeightedHomogeneous_rename_iff`,
  `PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule`,
  `PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule_iff`:
  injective weighted homogeneity reflection and weighted homogeneous submodule invariance under
  variable renaming.
* `PaperLib.MvPolynomial.rename_weightedHomogeneousComponent`,
  `PaperLib.MvPolynomial.weightedTotalDegree_rename_le`,
  `PaperLib.MvPolynomial.weightedTotalDegree_rename_eq_of_injective`:
  equivariance of weighted homogeneous components and weighted total-degree bounds over general
  weight monoids under renaming.
* `PaperLib.MvPolynomial.isHomogeneous_rename`,
  `PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule`,
  `PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule_iff`:
  standard homogeneity and homogeneous submodule invariance under variable renaming.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics, vol. 211, Springer, New York, 2002,
  Ch. IV, Sections 1–2, `doi:10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
* N. Bourbaki, *Algebra. II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin,
  1990, Ch. IV, §1, ISBN `3-540-19375-8`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics, vol. 150, Springer, New York, 1995, Ch. 1, `doi:10.1007/978-1-4612-5350-1`,
  ISBN `978-0-387-94268-1`.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).

## Tags

mvpolynomial, homogeneous, weighted homogeneous, variable renaming
-/

public section

open _root_.MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### 1. Weighted homogeneity under variable renaming -/

section WeightedHomogeneous

section AddCommMonoid

variable {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M]

/-- An injective variable renaming `f : σ → τ` preserves and reflects weighted homogeneity. -/
theorem isWeightedHomogeneous_rename_iff {f : σ → τ} (hf : Function.Injective f) (w : τ → M)
    {m : M} (P : MvPolynomial σ R) :
    (rename f P).IsWeightedHomogeneous w m ↔ P.IsWeightedHomogeneous (w ∘ f) m := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ h.rename f fun _ ↦ rfl⟩
  rw [← Finsupp.weight_mapDomain f w u]
  refine h ?_
  rwa [coeff_rename_mapDomain f hf P u]

/-- Variable renaming commutes with extracting the degree-`m` weighted homogeneous component. -/
theorem rename_weightedHomogeneousComponent (f : σ → τ) (w : τ → M) (m : M)
    (P : MvPolynomial σ R) :
    rename f (weightedHomogeneousComponent (w ∘ f) m P) =
      weightedHomogeneousComponent w m (rename f P) := by
  rw [rename_eq_aeval]
  exact (weightedHomogeneousComponent_aeval (fun i ↦ isWeightedHomogeneous_X R w (f i)) P m).symm

/-- Variable renaming along `f : σ → τ` maps the degree-`m` `(w ∘ f)`-homogeneous submodule into
the degree-`m` `w`-homogeneous submodule. -/
theorem rename_mem_weightedHomogeneousSubmodule (f : σ → τ) (w : τ → M) {m : M}
    {P : MvPolynomial σ R} (hP : P ∈ weightedHomogeneousSubmodule R (w ∘ f) m) :
    rename f P ∈ weightedHomogeneousSubmodule R w m :=
  (mem_weightedHomogeneousSubmodule R w m _).mpr
    (((mem_weightedHomogeneousSubmodule R (w ∘ f) m P).mp hP).rename f fun _ ↦ rfl)

/-- An injective variable renaming `f : σ → τ` preserves and reflects membership in the degree-`m`
weighted homogeneous submodule. -/
theorem rename_mem_weightedHomogeneousSubmodule_iff {f : σ → τ} (hf : Function.Injective f)
    (w : τ → M) (m : M) (P : MvPolynomial σ R) :
    rename f P ∈ weightedHomogeneousSubmodule R w m ↔
      P ∈ weightedHomogeneousSubmodule R (w ∘ f) m := by
  rw [mem_weightedHomogeneousSubmodule, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_rename_iff hf w P

end AddCommMonoid

section SemilatticeSup

variable {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M] [SemilatticeSup M] [OrderBot M]

/-- Variable renaming along `f : σ → τ` cannot increase weighted total degree. -/
theorem weightedTotalDegree_rename_le (f : σ → τ) (w : τ → M) (P : MvPolynomial σ R) :
    (rename f P).weightedTotalDegree w ≤ P.weightedTotalDegree (w ∘ f) := by
  refine Finset.sup_le fun d hd ↦ ?_
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f P d (mem_support_iff.mp hd)
  rw [Finsupp.weight_mapDomain]
  exact le_weightedTotalDegree (w ∘ f) (mem_support_iff.mpr hu)

/-- An injective variable renaming `f : σ → τ` preserves weighted total degree. -/
theorem weightedTotalDegree_rename_eq_of_injective {f : σ → τ} (hf : Function.Injective f)
    (w : τ → M) (P : MvPolynomial σ R) :
    (rename f P).weightedTotalDegree w = P.weightedTotalDegree (w ∘ f) := by
  classical
  rw [weightedTotalDegree, support_rename_of_injective hf, Finset.sup_image]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  exact Finsupp.weight_mapDomain f w u

end SemilatticeSup

end WeightedHomogeneous

/-! ### 2. Standard homogeneity under variable renaming -/

section Homogeneous

variable {σ τ R : Type*} [CommSemiring R]

/-- Variable renaming along `f : σ → τ` preserves homogeneity of multivariate polynomials. -/
theorem isHomogeneous_rename (f : σ → τ) {n : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous n) : (rename f P).IsHomogeneous n :=
  hP.rename_isHomogeneous

/-- Variable renaming along `f : σ → τ` maps the degree-`n` homogeneous submodule into the
degree-`n` homogeneous submodule. -/
theorem rename_mem_homogeneousSubmodule (f : σ → τ) {n : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ homogeneousSubmodule σ R n) : rename f P ∈ homogeneousSubmodule τ R n :=
  (mem_homogeneousSubmodule n _).mpr
    ((mem_homogeneousSubmodule n P).mp hP).rename_isHomogeneous

/-- An injective variable renaming `f : σ → τ` preserves and reflects membership in the degree-`n`
homogeneous submodule. -/
theorem rename_mem_homogeneousSubmodule_iff {f : σ → τ} (hf : Function.Injective f) (n : ℕ)
    (P : MvPolynomial σ R) :
    rename f P ∈ homogeneousSubmodule τ R n ↔ P ∈ homogeneousSubmodule σ R n := by
  rw [mem_homogeneousSubmodule, mem_homogeneousSubmodule]
  exact IsHomogeneous.rename_isHomogeneous_iff hf

end Homogeneous

/-! ### 3. Non-vacuity and sharpness examples -/

section Examples

example :
    (rename (Fin.castSucc : Fin 2 → Fin 3)
      (X 0 ^ 2 + X 0 * X 1 : MvPolynomial (Fin 2) ℤ)).IsHomogeneous 2 := by
  refine IsHomogeneous.rename_isHomogeneous ?_
  exact ((isHomogeneous_X ℤ 0).pow 2).add ((isHomogeneous_X ℤ 0).mul (isHomogeneous_X ℤ 1))

example :
    let w₂ : Fin 3 → ℕ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 5
    (rename (Fin.castSucc : Fin 2 → Fin 3)
      (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℤ)).IsWeightedHomogeneous w₂ 2 := by
  intro w₂
  let w₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
  have hP : (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous w₁ 2 := by
    refine IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_X ℤ w₁ 1)
    simpa [w₁] using (isWeightedHomogeneous_X ℤ w₁ 0).pow 2
  refine hP.rename Fin.castSucc fun i ↦ ?_
  fin_cases i <;> rfl

example :
    let f : Fin 2 → Fin 1 := fun _ ↦ 0
    let P : MvPolynomial (Fin 2) ℤ := X 0 - X 1 + 1
    (rename f P).IsHomogeneous 0 ∧ ¬ P.IsHomogeneous 0 := by
  intro f P
  refine ⟨?_, ?_⟩
  · have hren : rename f P = 1 := by
      simp [P, f]
    rw [hren]
    exact isHomogeneous_one (Fin 1) ℤ
  · intro hP
    have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    have h0 : P.coeff (Finsupp.single 0 1) ≠ 0 := by
      simp [P, coeff_X, coeff_one, hne]
    have hwt := hP h0
    have h1 : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.single 0 1) = 1 := by
      simp [Finsupp.weight_single]
    omega

example :
    let w₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
    let w₂ : Fin 2 → ℕ := fun _ ↦ 1
    let P : MvPolynomial (Fin 2) ℤ := X 0 ^ 2 + X 1
    P.IsWeightedHomogeneous w₁ 2 ∧ ¬ (rename id P).IsWeightedHomogeneous w₂ 2 := by
  intro w₁ w₂ P
  refine ⟨?_, ?_⟩
  · refine IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_X ℤ w₁ 1)
    simpa [w₁] using (isWeightedHomogeneous_X ℤ w₁ 0).pow 2
  · intro hren
    have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    have hcoeff : (rename id P).coeff (Finsupp.single 1 1) ≠ 0 := by
      simp [P, rename_id, X_pow_eq_monomial, coeff_monomial, coeff_X, hne.symm]
    have hwt := hren hcoeff
    have h1 : Finsupp.weight w₂ (Finsupp.single 1 1) = 1 := by
      simp [w₂, Finsupp.weight_single]
    omega

end Examples

end PaperLib.MvPolynomial
