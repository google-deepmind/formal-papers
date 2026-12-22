module

public import PaperLib.RepresentationTheory.SymmetricGroup.HookCharacterBranching
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Permanent Laplace Expansions, Canonical Hook Immanants, and Immanantal Polynomials

This module develops general-index Laplace expansions and single-entry updates for
`Matrix.permanent` and `Matrix.det`, defines the canonical $k$-th hook immanant
`Matrix.hookImmanant` and hook immanantal polynomial `Matrix.hookImmanantPoly` over any finite
index type and commutative ring, and proves their symmetry, degree, leading-coefficient,
single-entry, and fixed-plus-swap expansion identities:

1. **Permanent Laplace expansion and diagonal updates**:
   `Matrix.permanent_eq_sum_submatrix_row_of_equiv`, `Matrix.permanent_eq_sum_submatrix_row`,
   `Matrix.permanent_add_single_diag`, and `Matrix.det_add_single_diag`.
2. **Canonical hook immanant**: `Matrix.hookImmanant`, with specializations to `det` ($k = 1$)
   and `permanent` ($k = |\iota|$), transpose, scaling, reindexing, diagonal, and row/column
   multilinearity laws.
3. **Hook immanantal polynomial**: `Matrix.hookImmanantPoly`, specializing to `charpoly` at
   $k = 1$, with degree bound $\le |\iota|$, leading coefficient $\binom{|\iota| - 1}{k - 1}$,
   and exact degree $|\iota|$ over characteristic-zero rings.
4. **Single-entry and fixed-plus-swap expansions**: `Matrix.hookImmanant_add_single_diag`,
   `Matrix.hookImmanant_add_single`, and `Matrix.hookImmanant_eq_sum_fixed_plus_swap`.

## Main declarations

* `Matrix.permanent_eq_sum_submatrix_row_of_equiv`, `Matrix.permanent_eq_sum_submatrix_row`,
  `Matrix.permanent_add_single_diag`, `Matrix.det_add_single_diag`.
* `Matrix.hookImmanant`, `Matrix.hookImmanant_one_eq_det`,
  `Matrix.hookImmanant_card_eq_permanent`, `Matrix.hookImmanantPoly`,
  `Matrix.hookImmanantPoly_one_eq_charpoly`, `Matrix.hookImmanantPoly_coeff_card`,
  `Matrix.natDegree_hookImmanantPoly`.
* `Matrix.hookImmanant_add_single_diag`, `Matrix.hookImmanant_add_single`,
  `Matrix.hookImmanant_eq_sum_fixed_plus_swap`.
* `Matrix.hookImmanantPoly_coeff_card_zmod_sharp`, `Matrix.hookImmanant_empty_and_diag_witness`.

## References

* Tingzeng Wu, Wenwei Zhang, Hong-Jian Lai, *On the edge reconstruction of the second immanantal
  polynomials of undirected graph and digraph*, arXiv:2507.14607 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Equiv Finset YoungDiagram
open scoped BigOperators Polynomial

/-! ### Permanent Laplace Expansion and Shared Immanant Helpers -/

namespace Matrix

private lemma permanent_submatrix_equiv_of {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] (A : Matrix ι ι R) (e₁ e₂ : κ ≃ ι) :
    (A.submatrix e₁ e₂).permanent = A.permanent := by
  have hcomp : A.submatrix e₁ e₂ = (A.submatrix e₂ e₂).submatrix (e₁.trans e₂.symm) id := by
    ext i j; simp
  rw [hcomp, Matrix.permanent_permute_cols, Matrix.permanent, Matrix.permanent,
    ← Equiv.sum_comp e₂.permCongr]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans
    (Equiv.prod_comp e₂ (fun i ↦ A (e₂.permCongr σ i) i))
  simp [Matrix.submatrix_apply]

private def optionSubtypeEquiv {ι κ : Type*} [DecidableEq ι] (i : ι)
    (r : κ ≃ {x : ι // x ≠ i}) : Option κ ≃ ι where
  toFun
    | none => i
    | some k => (r k).val
  invFun x := if hx : x = i then none else some (r.symm ⟨x, hx⟩)
  left_inv
    | none => by simp
    | some k => by simp [(r k).property]
  right_inv x := by by_cases hx : x = i <;> simp [hx]

private lemma optionSubtypeEquiv_none {ι κ : Type*} [DecidableEq ι] (i : ι)
    (r : κ ≃ {x : ι // x ≠ i}) : optionSubtypeEquiv i r none = i := rfl

private lemma optionSubtypeEquiv_some {ι κ : Type*} [DecidableEq ι] (i : ι)
    (r : κ ≃ {x : ι // x ≠ i}) (k : κ) : optionSubtypeEquiv i r (some k) = (r k).val := rfl

private lemma optionSubtypeEquiv_symm_self {ι κ : Type*} [DecidableEq ι] (i : ι)
    (r : κ ≃ {x : ι // x ≠ i}) : (optionSubtypeEquiv i r).symm i = none :=
  (optionSubtypeEquiv i r).symm_apply_eq.mpr rfl

private lemma optionSubtypeEquiv_symm_ne {ι κ : Type*} [DecidableEq ι] (i : ι)
    (r : κ ≃ {x : ι // x ≠ i}) {x : ι} (hx : x ≠ i) :
    (optionSubtypeEquiv i r).symm x = some (r.symm ⟨x, hx⟩) :=
  (optionSubtypeEquiv i r).symm_apply_eq.mpr (by simp [optionSubtypeEquiv_some])

private def subtypeSwapEquiv {ι : Type*} [DecidableEq ι] (i j : ι) :
    {x : ι // x ≠ i} ≃ {y : ι // y ≠ j} where
  toFun x := ⟨Equiv.swap i j x.val, fun h ↦ x.property ((Equiv.swap i j).injective
    (h.trans (Equiv.swap_apply_left i j).symm))⟩
  invFun y := ⟨Equiv.swap i j y.val, fun h ↦ y.property ((Equiv.swap i j).injective
    (h.trans (Equiv.swap_apply_right i j).symm))⟩
  left_inv x := Subtype.ext (Equiv.swap_apply_self i j x.val)
  right_inv y := Subtype.ext (Equiv.swap_apply_self i j y.val)

private lemma optionSubtypeEquiv_swap_some {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (i j : ι) (r : κ ≃ {x : ι // x ≠ i}) (k : κ) :
    optionSubtypeEquiv i r (Equiv.swap none ((optionSubtypeEquiv i r).symm j) (some k)) =
      Equiv.swap i j (r k).val := by
  let e := optionSubtypeEquiv i r
  rcases eq_or_ne (r k).val j with hkj | hne
  · have hsym : e.symm j = some k := e.symm_apply_eq.mpr hkj.symm
    rw [hsym, Equiv.swap_apply_right, optionSubtypeEquiv_none, hkj, Equiv.swap_apply_right]
  · have hne' : some k ≠ e.symm j := fun h ↦ hne ((congrArg e h).trans (e.apply_symm_apply j))
    rw [Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) hne', optionSubtypeEquiv_some,
      Equiv.swap_apply_of_ne_of_ne (r k).property hne]

private def fixSubtypeEquiv {ι : Type*} [DecidableEq ι] (i : ι) :
    Equiv.Perm {x : ι // x ≠ i} ≃ {σ : Equiv.Perm ι // σ i = i} :=
  let e := optionSubtypeEquiv i (Equiv.refl _)
  { toFun := fun τ ↦ ⟨e.permCongr τ.optionCongr, by
      rw [Equiv.permCongr_apply, optionSubtypeEquiv_symm_self, Equiv.optionCongr_apply,
        Option.map_none, optionSubtypeEquiv_none]⟩
    invFun := fun σ ↦ σ.val.subtypePerm fun x ↦
      ⟨fun h h' ↦ h (h' ▸ σ.property),
       fun h h' ↦ h (σ.val.injective (h'.trans σ.property.symm))⟩
    left_inv := fun τ ↦ Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      change (e.permCongr τ.optionCongr) x = (τ ⟨x, hx⟩).val
      rw [Equiv.permCongr_apply, optionSubtypeEquiv_symm_ne i _ hx,
        Equiv.optionCongr_apply, Option.map_some, optionSubtypeEquiv_some]
      rfl
    right_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
      by_cases hx : x = i
      · subst hx
        rw [Equiv.permCongr_apply, optionSubtypeEquiv_symm_self, Equiv.optionCongr_apply,
          Option.map_none, optionSubtypeEquiv_none, σ.property]
      · rw [Equiv.permCongr_apply, optionSubtypeEquiv_symm_ne i _ hx, Equiv.optionCongr_apply,
          Option.map_some, optionSubtypeEquiv_some, Equiv.Perm.subtypePerm_apply]
        rfl }

private lemma fixSubtypeEquiv_apply_ne {ι : Type*} [DecidableEq ι] (i : ι)
    (τ : Equiv.Perm {x : ι // x ≠ i}) (x : {x : ι // x ≠ i}) :
    ((fixSubtypeEquiv i τ).val x.val) = (τ x).val := by
  change (optionSubtypeEquiv i (Equiv.refl _)).permCongr τ.optionCongr x.val = (τ x).val
  rw [Equiv.permCongr_apply, optionSubtypeEquiv_symm_ne i _ x.property, Equiv.optionCongr_apply,
    Option.map_some, optionSubtypeEquiv_some]
  rfl

private lemma sign_fixSubtypeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (τ : Equiv.Perm {x : ι // x ≠ i}) :
    Equiv.Perm.sign (fixSubtypeEquiv i τ).val = Equiv.Perm.sign τ := by
  let e := optionSubtypeEquiv i (Equiv.refl _)
  have heq : (fixSubtypeEquiv i τ).val =
      e.permCongr (Equiv.Perm.decomposeOption.symm (none, τ)) := by
    ext x
    cases h : e.symm x with
    | none =>
      have hx : x = i := (e.apply_symm_apply x).symm.trans (congrArg e h)
      subst hx
      change e.permCongr τ.optionCongr x =
        e.permCongr (Equiv.Perm.decomposeOption.symm (none, τ)) x
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, h, Equiv.optionCongr_apply,
        Option.map_none, Equiv.Perm.decomposeOption_symm_apply, Equiv.Perm.mul_apply,
        Equiv.optionCongr_apply, Option.map_none, Equiv.swap_self, Equiv.refl_apply]
    | some y =>
      have hx : x = y.val := (e.apply_symm_apply x).symm.trans (congrArg e h)
      subst hx
      change e.permCongr τ.optionCongr y.val =
        e.permCongr (Equiv.Perm.decomposeOption.symm (none, τ)) y.val
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, h, Equiv.optionCongr_apply,
        Option.map_some, Equiv.Perm.decomposeOption_symm_apply, Equiv.Perm.mul_apply,
        Equiv.optionCongr_apply, Option.map_some, Equiv.swap_self, Equiv.refl_apply]
  rw [heq, Equiv.Perm.sign_permCongr, Equiv.Perm.decomposeOption_symm_sign]

private lemma prod_erase_updateRow {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) (i : ι) (w : ι → R) (σ : Equiv.Perm ι) :
    ∏ x ∈ Finset.univ.erase (σ⁻¹ i), (M.updateRow i w) (σ x) x =
      ∏ x ∈ Finset.univ.erase (σ⁻¹ i), M (σ x) x :=
  Finset.prod_congr rfl fun x hx ↦ by
    have hne : σ x ≠ i := fun h ↦ Finset.ne_of_mem_erase hx (σ.injective (by simpa using h))
    simp [Matrix.updateRow_apply, hne]

private lemma immanant_add_single_diag_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) (i : ι) (c : R) :
    Matrix.immanant χ (A + Matrix.single i i c) =
      Matrix.immanant χ A +
        c * Matrix.immanant (fun τ ↦ χ (fixSubtypeEquiv i τ).val)
          (A.submatrix Subtype.val Subtype.val) := by
  rw [Matrix.immanant_eq_sum, Matrix.immanant_eq_sum, Matrix.immanant_eq_sum]
  have hsplit : ∀ σ : Equiv.Perm ι,
      (∏ j : ι, (A + Matrix.single i i c) (σ j) j) =
        (∏ j : ι, A (σ j) j) +
          if σ i = i then c * ∏ j ∈ Finset.univ.erase i, A (σ j) j else 0 := fun σ ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, (A + Matrix.single i i c) (σ j) j =
        ∏ j ∈ Finset.univ.erase i, A (σ j) j := Finset.prod_congr rfl fun j hj ↦ by
      simp [Matrix.add_apply, (Finset.ne_of_mem_erase hj).symm]
    rw [hrest]
    by_cases hσ : σ i = i
    · rw [ite_eq_left hσ, hσ, Matrix.add_apply, Matrix.single_apply_same, add_mul]
    · rw [ite_eq_right hσ, add_zero, Matrix.add_apply, Matrix.single_apply,
        ite_eq_right (fun h : i = σ i ∧ i = i ↦ hσ h.1.symm), add_zero]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subtype (p := fun σ : Equiv.Perm ι ↦ σ i = i) _ (fun _ ↦ by simp),
    ← Equiv.sum_comp (fixSubtypeEquiv i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [mul_left_comm _ c]
  congr 2
  refine (Finset.prod_bij (fun x _ ↦ x.val)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, Finset.ne_of_mem_erase hy⟩, Finset.mem_univ _, rfl⟩)
    fun x _ ↦ by simp [Matrix.submatrix_apply, fixSubtypeEquiv_apply_ne]).symm

private lemma immanant_updateRow_add_aux {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (χ : Equiv.Perm ι → R) (M : Matrix ι ι R) (i : ι) (u v : ι → R) :
    Matrix.immanant χ (M.updateRow i (u + v)) =
      Matrix.immanant χ (M.updateRow i u) + Matrix.immanant χ (M.updateRow i v) := by
  rw [Matrix.immanant_eq_sum, Matrix.immanant_eq_sum, Matrix.immanant_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_add]; congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ⁻¹ i)),
    ← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ (σ⁻¹ i)),
    ← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ (σ⁻¹ i)),
    prod_erase_updateRow, prod_erase_updateRow, prod_erase_updateRow]
  simp [Matrix.updateRow_self, Pi.add_apply, add_mul]

private lemma immanant_updateRow_smul_aux {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (χ : Equiv.Perm ι → R) (M : Matrix ι ι R) (i : ι) (c : R) (u : ι → R) :
    Matrix.immanant χ (M.updateRow i (c • u)) = c * Matrix.immanant χ (M.updateRow i u) := by
  rw [Matrix.immanant_eq_sum, Matrix.immanant_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hσi : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ⁻¹ i)),
    ← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ (σ⁻¹ i)),
    prod_erase_updateRow, prod_erase_updateRow, hσi,
    Matrix.updateRow_self, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
  ring

private lemma immanant_add_single_aux {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (χ : Equiv.Perm ι → R) (A : Matrix ι ι R) (u v : ι) (c : R) :
    Matrix.immanant χ (A + Matrix.single u v c) =
      Matrix.immanant χ A + c * Matrix.immanant χ (A.updateRow u (Pi.single v 1)) := by
  rw [Matrix.immanant_eq_sum, Matrix.immanant_eq_sum, Matrix.immanant_eq_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ v)]
  have hr1 : ∏ x ∈ Finset.univ.erase v, (A + Matrix.single u v c) (σ x) x =
      ∏ x ∈ Finset.univ.erase v, A (σ x) x := Finset.prod_congr rfl fun x hx ↦ by
    simp [Matrix.add_apply, (Finset.ne_of_mem_erase hx).symm]
  have hr2 : ∏ x ∈ Finset.univ.erase v, (A.updateRow u (Pi.single v 1)) (σ x) x =
      if σ v = u then ∏ x ∈ Finset.univ.erase v, A (σ x) x else 0 := by
    by_cases hσ : σ v = u
    · rw [ite_eq_left hσ]
      exact Finset.prod_congr rfl fun x hx ↦ by
        have hne : σ x ≠ u := fun h ↦ Finset.ne_of_mem_erase hx (σ.injective (h.trans hσ.symm))
        simp [Matrix.updateRow_apply, hne]
    · rw [ite_eq_right hσ]
      have hσu : σ (σ⁻¹ u) = u := σ.apply_symm_apply u
      have hne : σ⁻¹ u ≠ v :=
        fun h ↦ hσ ((congrArg σ h).symm.trans hσu)
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) ?_
      rw [hσu, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
  rw [hr1, hr2]
  by_cases hσ : σ v = u
  · rw [ite_eq_left hσ, hσ, Matrix.add_apply, Matrix.single_apply_same,
      Matrix.updateRow_self, Pi.single_eq_same]; ring
  · rw [ite_eq_right hσ, mul_zero, mul_zero, mul_zero, add_zero, Matrix.add_apply,
      Matrix.single_apply, ite_eq_right (fun h : u = σ v ∧ v = v ↦ hσ h.1.symm), add_zero]

/-- General Laplace expansion of `Matrix.permanent` along row `i` using arbitrary equivalences
`r : κ ≃ {x : ι // x ≠ i}` and `c j : κ ≃ {y : ι // y ≠ j}`. -/
theorem permanent_eq_sum_submatrix_row_of_equiv {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] (A : Matrix ι ι R) (i : ι)
    (r : κ ≃ {x : ι // x ≠ i}) (c : ∀ j : ι, κ ≃ {y : ι // y ≠ j}) :
    A.permanent =
      ∑ j : ι, A i j *
        (A.submatrix (fun k ↦ (r k : ι)) (fun k ↦ (c j k : ι))).permanent := by
  let e : Option κ ≃ ι := optionSubtypeEquiv i r
  have htr : A.permanent = (Aᵀ.submatrix e e).permanent := by
    rw [← Matrix.permanent_transpose, permanent_submatrix_equiv_of]
  rw [htr, Matrix.permanent, Finset.univ_perm_option, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, ← Finset.univ_product_univ, Finset.sum_product]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ τ : Equiv.Perm κ,
      ∏ o : Option κ, (Aᵀ.submatrix e e) (Equiv.Perm.decomposeOption.symm (e.symm j, τ) o) o =
        A i j * ∏ k : κ, A (r k : ι) (Equiv.swap i j (r (τ k)).val) := fun τ ↦ by
    rw [Fintype.prod_option]
    congr 1
    · simp only [Matrix.submatrix_apply, Equiv.Perm.decomposeOption_symm_apply,
        Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_none, Equiv.swap_apply_left,
        Matrix.transpose_apply, e.apply_symm_apply]
      rfl
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [Matrix.submatrix_apply, Equiv.Perm.decomposeOption_symm_apply,
        Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some, Matrix.transpose_apply]
      rw [optionSubtypeEquiv_swap_some, optionSubtypeEquiv_some]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  let ρ : Equiv.Perm κ := (r.trans (subtypeSwapEquiv i j)).trans (c j).symm
  have hcol : (A.submatrix (fun k ↦ (r k : ι)) (fun k ↦ Equiv.swap i j (r k).val)).permanent =
      (A.submatrix (fun k ↦ (r k : ι)) (fun k ↦ (c j k : ι))).permanent := by
    have hcomp : A.submatrix (fun k ↦ (r k : ι)) (fun k ↦ Equiv.swap i j (r k).val) =
        (A.submatrix (fun k ↦ (r k : ι)) (fun k ↦ (c j k : ι))).submatrix id ρ := by
      ext a b; simp [ρ, subtypeSwapEquiv]
    rw [hcomp, Matrix.permanent_permute_rows]
  rw [← hcol, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  simp [Matrix.transpose_apply, Matrix.submatrix_apply]

/-- Laplace expansion of `Matrix.permanent` along row `i` over arbitrary finite index types. -/
theorem permanent_eq_sum_submatrix_row {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (i : ι) :
    A.permanent =
      ∑ j : ι, A i j *
        (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι)
          (fun x : {x : ι // x ≠ i} ↦ Equiv.swap i j x.val)).permanent :=
  permanent_eq_sum_submatrix_row_of_equiv A i (Equiv.refl _) (fun j ↦ subtypeSwapEquiv i j)

/-- Shifting a single diagonal entry $(i, i)$ by $c$ shifts the permanent by $c$ times the
principal minor deleting row and column $i$. -/
theorem permanent_add_single_diag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) (i : ι) (c : R) :
    (A + Matrix.single i i c).permanent =
      A.permanent +
        c * (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι) Subtype.val).permanent := by
  rw [← Matrix.immanant_const_one_eq_permanent, ← Matrix.immanant_const_one_eq_permanent,
    ← Matrix.immanant_const_one_eq_permanent]
  exact immanant_add_single_diag_eq _ A i c

/-- Shifting a single diagonal entry $(i, i)$ by $c$ shifts the determinant by $c$ times the
principal minor deleting row and column $i$. -/
theorem det_add_single_diag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i : ι) (c : R) :
    (A + Matrix.single i i c).det =
      A.det +
        c * (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι) Subtype.val).det := by
  rw [← Matrix.immanant_sign_eq_det, ← Matrix.immanant_sign_eq_det,
    ← Matrix.immanant_sign_eq_det, immanant_add_single_diag_eq]
  simp [sign_fixSubtypeEquiv]

/-! ### Canonical Hook Immanants and Hook Immanantal Polynomials -/

private lemma spechtImmanant_finCongr {m n : ℕ} (h : m = n) {R : Type*} [CommRing R]
    (μ : m.Partition) (M : Matrix (Fin m) (Fin m) R) :
    Matrix.spechtImmanant (Equiv.cast (congrArg Nat.Partition h) μ)
        (M.reindex (finCongr h) (finCongr h)) =
      Matrix.spechtImmanant μ M := by
  subst h; simp

private lemma hookPartition_cast {m n k : ℕ} (h : m = n) :
    Equiv.cast (congrArg Nat.Partition h) (PaperLib.Nat.Partition.hookPartition m (m - k)) =
      PaperLib.Nat.Partition.hookPartition n (n - k) := by
  subst h; rfl

/-- Independence of the hook Specht immanant from the choice of enumeration
`e : ι ≃ Fin (Fintype.card ι)`. -/
theorem spechtImmanant_hookPartition_reindex_eq {ι R : Type*} [Fintype ι] [CommRing R]
    (k : ℕ) (A : Matrix ι ι R) (e₁ e₂ : ι ≃ Fin (Fintype.card ι)) :
    Matrix.spechtImmanant
        (PaperLib.Nat.Partition.hookPartition (Fintype.card ι) (Fintype.card ι - k))
        (A.reindex e₁ e₁) =
      Matrix.spechtImmanant
        (PaperLib.Nat.Partition.hookPartition (Fintype.card ι) (Fintype.card ι - k))
        (A.reindex e₂ e₂) := by
  have hsub : A.reindex e₁ e₁ =
      (A.reindex e₂ e₂).submatrix ⇑(e₁.symm.trans e₂) ⇑(e₁.symm.trans e₂) := by
    ext i j; simp
  rw [hsub]
  exact Matrix.spechtImmanant_submatrix_same _ (e₁.symm.trans e₂) (A.reindex e₂ e₂)

/-- Canonical $k$-th hook immanant $\mathrm{Imm}_k(A) = \mathrm{Imm}^{(k, 1^{|\iota|-k})}(A)$
for $A \in M_\iota(R)$ over any commutative ring $R$ and finite $\iota$. -/
noncomputable def hookImmanant {ι R : Type*} [Fintype ι] [CommRing R] (k : ℕ)
    (A : Matrix ι ι R) : R :=
  if Fintype.card ι = 0 then if k = 0 then 1 else 0
  else if 1 ≤ k ∧ k ≤ Fintype.card ι then
    Trunc.lift
      (fun e : ι ≃ Fin (Fintype.card ι) ↦
        Matrix.spechtImmanant
          (PaperLib.Nat.Partition.hookPartition (Fintype.card ι) (Fintype.card ι - k))
          (A.reindex e e))
      (spechtImmanant_hookPartition_reindex_eq k A) (@Fintype.truncEquivFin ι (Classical.decEq ι) _)
  else 0

/-- Defining equation for `Matrix.hookImmanant`. -/
theorem hookImmanant_def {ι R : Type*} [Fintype ι] [CommRing R] (k : ℕ) (A : Matrix ι ι R) :
    A.hookImmanant k =
      if Fintype.card ι = 0 then if k = 0 then 1 else 0
      else if 1 ≤ k ∧ k ≤ Fintype.card ι then
        Trunc.lift
          (fun e : ι ≃ Fin (Fintype.card ι) ↦
            Matrix.spechtImmanant
              (PaperLib.Nat.Partition.hookPartition (Fintype.card ι) (Fintype.card ι - k))
              (A.reindex e e))
          (spechtImmanant_hookPartition_reindex_eq k A)
          (@Fintype.truncEquivFin ι (Classical.decEq ι) _)
      else 0 := (rfl)

/-- Value of `Matrix.hookImmanant` on an empty index type. -/
theorem hookImmanant_isEmpty {ι R : Type*} [Fintype ι] [IsEmpty ι] [CommRing R] (k : ℕ)
    (A : Matrix ι ι R) : A.hookImmanant k = if k = 0 then 1 else 0 := by
  rw [hookImmanant_def, ite_eq_left Fintype.card_eq_zero]

/-- Evaluating `Matrix.hookImmanant` for $1 \le k \le |\iota|$ along any equivalence
$e : \iota \simeq \mathrm{Fin}\,|\iota|$. -/
theorem hookImmanant_eq_spechtImmanant_reindex {ι R : Type*} [Fintype ι] [CommRing R]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (e : ι ≃ Fin (Fintype.card ι))
    (A : Matrix ι ι R) :
    A.hookImmanant k =
      Matrix.spechtImmanant
        (PaperLib.Nat.Partition.hookPartition (Fintype.card ι) (Fintype.card ι - k))
        (A.reindex e e) := by
  rw [hookImmanant_def, ite_eq_right (by omega : Fintype.card ι ≠ 0), ite_eq_left ⟨hk1, hkn⟩]
  have htr : @Fintype.truncEquivFin ι (Classical.decEq ι) _ = Trunc.mk e := Subsingleton.elim _ _
  rw [htr, Trunc.lift_mk]

/-- `Matrix.hookImmanant` is invariant under simultaneous row and column reindexing. -/
theorem hookImmanant_reindex {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]
    (e : ι ≃ κ) (k : ℕ) (A : Matrix ι ι R) :
    (A.reindex e e).hookImmanant k = A.hookImmanant k := by
  classical
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e.symm
  by_cases h0 : Fintype.card ι = 0
  · rw [hookImmanant_def, ite_eq_left (hcard.trans h0), hookImmanant_def, ite_eq_left h0]
  · by_cases hk : 1 ≤ k ∧ k ≤ Fintype.card ι
    · have hk' : 1 ≤ k ∧ k ≤ Fintype.card κ := ⟨hk.1, hk.2.trans_eq hcard.symm⟩
      let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let eκ : κ ≃ Fin (Fintype.card κ) := (e.symm.trans eι).trans (finCongr hcard.symm)
      rw [hookImmanant_eq_spechtImmanant_reindex hk'.1 hk'.2 eκ,
        hookImmanant_eq_spechtImmanant_reindex hk.1 hk.2 eι]
      have hmat : (A.reindex e e).reindex eκ eκ =
          (A.reindex eι eι).reindex (finCongr hcard.symm) (finCongr hcard.symm) := by
        ext i j; simp [eκ]
      rw [hmat, ← hookPartition_cast hcard.symm]
      exact spechtImmanant_finCongr hcard.symm _ _
    · have hk' : ¬ (1 ≤ k ∧ k ≤ Fintype.card κ) := by omega
      rw [hookImmanant_def, ite_eq_right (by omega : Fintype.card κ ≠ 0), ite_eq_right hk',
        hookImmanant_def, ite_eq_right h0, ite_eq_right hk]

/-- Specialization of `Matrix.hookImmanant` to `Fin n`. -/
@[simp]
theorem hookImmanant_fin {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    A.hookImmanant k =
      if n = 0 then if k = 0 then 1 else 0
      else if 1 ≤ k ∧ k ≤ n then
        Matrix.spechtImmanant (PaperLib.Nat.Partition.hookPartition n (n - k)) A
      else 0 := by
  by_cases hn : n = 0
  · subst hn; rw [hookImmanant_isEmpty, ite_eq_left rfl]
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [ite_eq_right hn, ite_eq_left hk,
        hookImmanant_eq_spechtImmanant_reindex hk.1
          (hk.2.trans_eq (Fintype.card_fin n).symm) (finCongr (Fintype.card_fin n).symm),
        ← hookPartition_cast (Fintype.card_fin n).symm]
      exact spechtImmanant_finCongr (Fintype.card_fin n).symm _ A
    · rw [hookImmanant_def, ite_eq_right (by simpa using hn),
        ite_eq_right (by simpa using hk), ite_eq_right hn, ite_eq_right hk]

/-- On `Fin n`, `Matrix.hookImmanant k A` equals the `Nat.Partition.hookChar n k`-immanant. -/
theorem hookImmanant_fin_eq_immanant_hookChar {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    A.hookImmanant k =
      Matrix.immanant (fun σ ↦ (Nat.Partition.hookChar n k σ : R)) A := by
  rw [hookImmanant_fin]
  by_cases hn : n = 0
  · subst hn; have : IsEmpty (Fin 0) := Fin.isEmpty
    rw [ite_eq_left rfl, Matrix.immanant_isEmpty]; simp only [Nat.Partition.hookChar_zero]
    split_ifs <;> simp
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [ite_eq_right hn, ite_eq_left hk, Matrix.spechtImmanant_def]
      congr 1; funext σ; rw [Nat.Partition.hookChar_of_pos hk.1 hk.2]
    · rw [ite_eq_right hn, ite_eq_right hk]
      have h0 : (fun σ : Equiv.Perm (Fin n) ↦ (Nat.Partition.hookChar n k σ : R)) = 0 := by
        funext σ; simp only [Pi.zero_apply]
        rw [Nat.Partition.hookChar_def, ite_eq_right hn, ite_eq_right hk, Int.cast_zero]
      rw [h0, Matrix.immanant_zero_left]

/-- Explicit permutation-sum expansion of `Matrix.hookImmanant` on `Fin n`. -/
theorem hookImmanant_fin_eq_sum_hookChar {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    A.hookImmanant k =
      ∑ σ : Equiv.Perm (Fin n),
        (Nat.Partition.hookChar n k σ : R) * ∏ i : Fin n, A (σ i) i := by
  rw [hookImmanant_fin_eq_immanant_hookChar, Matrix.immanant_eq_sum]

/-- On a nonempty index type, the $0$-th hook immanant vanishes. -/
theorem hookImmanant_zero_arg {ι R : Type*} [Fintype ι] [Nonempty ι] [CommRing R]
    (A : Matrix ι ι R) : A.hookImmanant 0 = 0 := by
  rw [hookImmanant_def, ite_eq_right Fintype.card_ne_zero, ite_eq_right (by omega)]

/-- For $k > |\iota|$, the $k$-th hook immanant vanishes. -/
theorem hookImmanant_of_card_lt {ι R : Type*} [Fintype ι] [CommRing R] {k : ℕ}
    (hk : Fintype.card ι < k) (A : Matrix ι ι R) : A.hookImmanant k = 0 := by
  by_cases h0 : Fintype.card ι = 0
  · rw [hookImmanant_def, ite_eq_left h0, ite_eq_right (by omega)]
  · rw [hookImmanant_def, ite_eq_right h0, ite_eq_right (by omega)]

/-- When $|\iota| \ge 1$, the first hook immanant equals the determinant:
$\mathrm{Imm}_1(A) = \det(A)$. -/
theorem hookImmanant_one_eq_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (hcard : 1 ≤ Fintype.card ι) (A : Matrix ι ι R) : A.hookImmanant 1 = A.det := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [hookImmanant_eq_spechtImmanant_reindex le_rfl hcard e,
    PaperLib.Nat.Partition.hookPartition_sub_one hcard, Matrix.spechtImmanant_ones,
    Matrix.det_reindex_self]

/-- At $k = |\iota|$, the hook immanant equals the permanent:
$\mathrm{Imm}_{|\iota|}(A) = \mathrm{perm}(A)$. -/
theorem hookImmanant_card_eq_permanent {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) : A.hookImmanant (Fintype.card ι) = A.permanent := by
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    rw [h0, hookImmanant_isEmpty, ite_eq_left rfl, Matrix.permanent_isEmpty]
  · have hcard : 1 ≤ Fintype.card ι := Nat.pos_of_ne_zero h0
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    rw [hookImmanant_eq_spechtImmanant_reindex hcard le_rfl e, Nat.sub_self,
      PaperLib.Nat.Partition.hookPartition_zero hcard, Matrix.spechtImmanant_indiscrete,
      Matrix.reindex_apply, permanent_submatrix_equiv_of]

/-- Transpose invariance of `Matrix.hookImmanant`. -/
@[simp]
theorem hookImmanant_transpose {ι R : Type*} [Fintype ι] [CommRing R] (k : ℕ)
    (A : Matrix ι ι R) : Aᵀ.hookImmanant k = A.hookImmanant k := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have htr : Aᵀ.reindex e e = (A.reindex e e)ᵀ := by ext i j; simp
  rw [← hookImmanant_reindex e k Aᵀ, htr, ← hookImmanant_reindex e k A,
    hookImmanant_fin_eq_immanant_hookChar, hookImmanant_fin_eq_immanant_hookChar,
    Matrix.immanant_transpose]
  congr 1; funext σ; rw [Nat.Partition.hookChar_inv]

/-- Homogeneous scaling: $\mathrm{Imm}_k(c A) = c^{|\iota|} \mathrm{Imm}_k(A)$. -/
@[simp]
theorem hookImmanant_smul {ι R : Type*} [Fintype ι] [CommRing R] (k : ℕ) (c : R)
    (A : Matrix ι ι R) : (c • A).hookImmanant k = c ^ Fintype.card ι * A.hookImmanant k := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsm : (c • A).reindex e e = c • A.reindex e e := by ext i j; simp
  rw [← hookImmanant_reindex e k (c • A), hsm, ← hookImmanant_reindex e k A,
    hookImmanant_fin_eq_immanant_hookChar, hookImmanant_fin_eq_immanant_hookChar,
    Matrix.immanant_smul_right, Fintype.card_fin]

/-- Diagonal evaluation: for $1 \le k \le |\iota|$,
$\mathrm{Imm}_k(\mathrm{diag}(d)) = \binom{|\iota| - 1}{k - 1} \prod_{i \in \iota} d_i$. -/
theorem hookImmanant_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (d : ι → R) :
    (Matrix.diagonal d).hookImmanant k =
      (Nat.choose (Fintype.card ι - 1) (k - 1) : R) * ∏ i : ι, d i := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hdiag : (Matrix.diagonal d).reindex e e = Matrix.diagonal (d ∘ e.symm) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [← hookImmanant_reindex e k (Matrix.diagonal d), hdiag,
    hookImmanant_fin_eq_immanant_hookChar, Matrix.immanant_diagonal,
    Nat.Partition.hookChar_one hk1 hkn]
  congr 1
  · simp
  · exact Equiv.prod_comp e.symm d

/-- Identity-matrix evaluation: for $1 \le k \le |\iota|$,
$\mathrm{Imm}_k(I) = \binom{|\iota| - 1}{k - 1}$. -/
theorem hookImmanant_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    (1 : Matrix ι ι R).hookImmanant k = (Nat.choose (Fintype.card ι - 1) (k - 1) : R) := by
  rw [← Matrix.diagonal_one, hookImmanant_diagonal hk1 hkn, Finset.prod_const_one, mul_one]

/-- Simultaneous row-and-column permutation invariance of `Matrix.hookImmanant`. -/
@[simp]
theorem hookImmanant_submatrix_same {ι R : Type*} [Fintype ι] [CommRing R]
    (τ : Equiv.Perm ι) (k : ℕ) (A : Matrix ι ι R) :
    (A.submatrix τ τ).hookImmanant k = A.hookImmanant k :=
  hookImmanant_reindex τ.symm k A

private lemma reindex_updateRow_eq {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι R) (i : ι) (w : ι → R) :
    (M.updateRow i w).reindex e e = (M.reindex e e).updateRow (e i) (w ∘ e.symm) := by
  rw [Matrix.updateRow_reindex]
  simp

/-- Row-addition linearity of `Matrix.hookImmanant`. -/
theorem hookImmanant_updateRow_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) (i : ι) (u v : ι → R) :
    (M.updateRow i (u + v)).hookImmanant k =
      (M.updateRow i u).hookImmanant k + (M.updateRow i v).hookImmanant k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← hookImmanant_reindex e k (M.updateRow i (u + v)), reindex_updateRow_eq,
    ← hookImmanant_reindex e k (M.updateRow i u), reindex_updateRow_eq,
    ← hookImmanant_reindex e k (M.updateRow i v), reindex_updateRow_eq,
    hookImmanant_fin_eq_immanant_hookChar, hookImmanant_fin_eq_immanant_hookChar,
    hookImmanant_fin_eq_immanant_hookChar]
  exact immanant_updateRow_add_aux _ (M.reindex e e) (e i) (u ∘ e.symm) (v ∘ e.symm)

/-- Row-scaling linearity of `Matrix.hookImmanant`. -/
theorem hookImmanant_updateRow_smul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) (i : ι) (c : R) (u : ι → R) :
    (M.updateRow i (c • u)).hookImmanant k = c * (M.updateRow i u).hookImmanant k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← hookImmanant_reindex e k (M.updateRow i (c • u)), reindex_updateRow_eq,
    ← hookImmanant_reindex e k (M.updateRow i u), reindex_updateRow_eq,
    hookImmanant_fin_eq_immanant_hookChar, hookImmanant_fin_eq_immanant_hookChar]
  exact immanant_updateRow_smul_aux _ (M.reindex e e) (e i) c (u ∘ e.symm)

/-- Column-addition linearity of `Matrix.hookImmanant`. -/
theorem hookImmanant_updateCol_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (M.updateCol j (u + v)).hookImmanant k =
      (M.updateCol j u).hookImmanant k + (M.updateCol j v).hookImmanant k := by
  rw [← hookImmanant_transpose k (M.updateCol j (u + v)), ← Matrix.updateRow_transpose,
    hookImmanant_updateRow_add, Matrix.updateRow_transpose, Matrix.updateRow_transpose,
    hookImmanant_transpose, hookImmanant_transpose]

/-- Column-scaling linearity of `Matrix.hookImmanant`. -/
theorem hookImmanant_updateCol_smul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) (j : ι) (c : R) (u : ι → R) :
    (M.updateCol j (c • u)).hookImmanant k = c * (M.updateCol j u).hookImmanant k := by
  rw [← hookImmanant_transpose k (M.updateCol j (c • u)), ← Matrix.updateRow_transpose,
    hookImmanant_updateRow_smul, Matrix.updateRow_transpose, hookImmanant_transpose]

/-- The $k$-th **hook immanantal polynomial** $\mathrm{Imm}_k(X I - M) \in R[X]$. -/
noncomputable def hookImmanantPoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) : R[X] :=
  Matrix.hookImmanant k M.charmatrix

/-- Defining equation for `Matrix.hookImmanantPoly`. -/
theorem hookImmanantPoly_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) :
    M.hookImmanantPoly k = Matrix.hookImmanant k M.charmatrix := (rfl)

/-- Value of `Matrix.hookImmanantPoly` on an empty index type. -/
theorem hookImmanantPoly_isEmpty {ι R : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq ι]
    [CommRing R] (k : ℕ) (M : Matrix ι ι R) :
    M.hookImmanantPoly k = if k = 0 then 1 else 0 := by
  rw [hookImmanantPoly_def, hookImmanant_isEmpty]

/-- On a nonempty index type, the $0$-th hook immanantal polynomial vanishes. -/
theorem hookImmanantPoly_zero_arg {ι R : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) : M.hookImmanantPoly 0 = 0 := by
  rw [hookImmanantPoly_def, hookImmanant_zero_arg]

/-- For $k > |\iota|$, the $k$-th hook immanantal polynomial vanishes. -/
theorem hookImmanantPoly_of_card_lt {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (hk : Fintype.card ι < k) (M : Matrix ι ι R) : M.hookImmanantPoly k = 0 := by
  rw [hookImmanantPoly_def, hookImmanant_of_card_lt hk]

/-- `Matrix.hookImmanantPoly` is invariant under simultaneous row-and-column reindexing. -/
theorem hookImmanantPoly_reindex {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommRing R] (e : ι ≃ κ) (k : ℕ) (M : Matrix ι ι R) :
    (M.reindex e e).hookImmanantPoly k = M.hookImmanantPoly k := by
  rw [hookImmanantPoly_def, Matrix.charmatrix_reindex, hookImmanant_reindex,
    ← hookImmanantPoly_def]

/-- When $|\iota| \ge 1$, `hookImmanantPoly 1 M` equals `M.charpoly`. -/
theorem hookImmanantPoly_one_eq_charpoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (hcard : 1 ≤ Fintype.card ι) (M : Matrix ι ι R) :
    M.hookImmanantPoly 1 = M.charpoly := by
  rw [hookImmanantPoly_def, hookImmanant_one_eq_det hcard, Matrix.charpoly]

/-- At $k = |\iota|$, `hookImmanantPoly` equals the permanental polynomial. -/
theorem hookImmanantPoly_card_eq_permanent {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) :
    M.hookImmanantPoly (Fintype.card ι) = M.charmatrix.permanent := by
  rw [hookImmanantPoly_def, hookImmanant_card_eq_permanent]

/-- Transpose invariance of `Matrix.hookImmanantPoly`. -/
@[simp]
theorem hookImmanantPoly_transpose {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) :
    Mᵀ.hookImmanantPoly k = M.hookImmanantPoly k := by
  rw [hookImmanantPoly_def, Matrix.charmatrix_transpose, hookImmanant_transpose,
    ← hookImmanantPoly_def]

private lemma natDegree_charmatrix_entry_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (i j : ι) :
    (M.charmatrix i j).natDegree ≤ 1 := by
  by_cases h : i = j
  · subst h; rw [Matrix.charmatrix_apply_eq]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  · rw [Matrix.charmatrix_apply_ne _ _ _ h, Polynomial.natDegree_neg, Polynomial.natDegree_C]
    exact Nat.zero_le 1

/-- Degree bound for `Matrix.hookImmanantPoly`: $\deg \mathrm{Imm}_k(X I - M) \le |\iota|$. -/
theorem hookImmanantPoly_natDegree_le {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (M : Matrix ι ι R) :
    (M.hookImmanantPoly k).natDegree ≤ Fintype.card ι := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← hookImmanantPoly_reindex e k M, hookImmanantPoly_def, hookImmanant_fin_eq_sum_hookChar]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  change (((Nat.Partition.hookChar (Fintype.card ι) k σ : ℤ) : R[X]) *
    ∏ i : Fin (Fintype.card ι), (M.reindex e e).charmatrix (σ i) i).natDegree ≤ Fintype.card ι
  rw [← Polynomial.C_eq_intCast]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin (Fintype.card ι), ((M.reindex e e).charmatrix (σ i) i).natDegree
      ≤ ∑ _ : Fin (Fintype.card ι), 1 :=
        Finset.sum_le_sum fun i _ ↦ natDegree_charmatrix_entry_le _ _ _
    _ = Fintype.card ι := by simp

private lemma hookImmanantPoly_coeff_fin {n : ℕ} {R : Type*} [CommRing R] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (N : Matrix (Fin n) (Fin n) R) :
    (N.hookImmanantPoly k).coeff n = (Nat.choose (n - 1) (k - 1) : R) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  rw [hookImmanantPoly_def, hookImmanant_fin_eq_sum_hookChar, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have hprod : ∏ i : Fin n, N.charmatrix ((1 : Equiv.Perm (Fin n)) i) i =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (N i i)) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.charmatrix_apply_eq]
    have hmonic : (∏ i : Fin n, (Polynomial.X - Polynomial.C (N i i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    have hdeg : (∏ i : Fin n, (Polynomial.X - Polynomial.C (N i i))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hcoeff : (∏ i : Fin n, (Polynomial.X - Polynomial.C (N i i))).coeff n = 1 := by
      simpa [hdeg] using hmonic.coeff_natDegree
    rw [← Polynomial.C_eq_intCast, hprod, Polynomial.coeff_C_mul, hcoeff,
      mul_one, Nat.Partition.hookChar_one hk1 hkn]
    simp
  · intro σ _ hσ
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    have hdeg_lt : (∏ i : Fin n, N.charmatrix (σ i) i).natDegree < n := by
      refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₀_deg : (N.charmatrix (σ i₀) i₀).natDegree = 0 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ hi₀, Polynomial.natDegree_neg, Polynomial.natDegree_C]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (N.charmatrix (σ i) i).natDegree ≤ n - 1 := by
        calc ∑ i ∈ Finset.univ.erase i₀, (N.charmatrix (σ i) i).natDegree
            ≤ ∑ _ ∈ Finset.univ.erase i₀, 1 :=
              Finset.sum_le_sum fun i _ ↦ natDegree_charmatrix_entry_le N (σ i) i
          _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      omega
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
  · intro h1; exact False.elim (h1 (Finset.mem_univ _))

/-- Leading-degree coefficient of `Matrix.hookImmanantPoly`: for $1 \le k \le |\iota|$, the
coefficient of $X^{|\iota|}$ in $\mathrm{Imm}_k(X I - M)$ equals $\binom{|\iota| - 1}{k - 1}$. -/
theorem hookImmanantPoly_coeff_card {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (M : Matrix ι ι R) :
    (M.hookImmanantPoly k).coeff (Fintype.card ι) =
      (Nat.choose (Fintype.card ι - 1) (k - 1) : R) := by
  rw [← hookImmanantPoly_reindex (Fintype.equivFin ι) k M]
  exact hookImmanantPoly_coeff_fin hk1 hkn _

/-- Over a ring in which $\binom{|\iota| - 1}{k - 1} \ne 0$, the $k$-th hook immanantal
polynomial is nonzero ($1 \le k \le |\iota|$). -/
theorem hookImmanantPoly_ne_zero_of_choose_ne_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    (hch : (Nat.choose (Fintype.card ι - 1) (k - 1) : R) ≠ 0) (M : Matrix ι ι R) :
    M.hookImmanantPoly k ≠ 0 := fun h0 ↦ by
  have hc := hookImmanantPoly_coeff_card hk1 hkn M
  rw [h0, Polynomial.coeff_zero] at hc; exact hch hc.symm

/-- Over a characteristic-zero ring, the $k$-th hook immanantal polynomial ($1 \le k \le |\iota|$)
is nonzero. -/
theorem hookImmanantPoly_ne_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CharZero R] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (M : Matrix ι ι R) :
    M.hookImmanantPoly k ≠ 0 :=
  hookImmanantPoly_ne_zero_of_choose_ne_zero hk1 hkn
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') M

/-- Exact degree of `Matrix.hookImmanantPoly` over a characteristic-zero ring for
$1 \le k \le |\iota|$. -/
theorem natDegree_hookImmanantPoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CharZero R] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (M : Matrix ι ι R) :
    (M.hookImmanantPoly k).natDegree = Fintype.card ι := by
  refine le_antisymm (hookImmanantPoly_natDegree_le k M) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [hookImmanantPoly_coeff_card hk1 hkn M]
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

/-! ### Single-Entry Diagonal and Fixed-Plus-Swap Immanant Expansions -/

/-- Diagonal single-entry shift of `Matrix.hookImmanant`: for $i \in \iota$, $c \in R$, and
$1 \le k \le |\iota|$,
$$\mathrm{Imm}_k(A + c E_{ii}) = \mathrm{Imm}_k(A) + c\bigl(\mathrm{Imm}_k(A(i)) +
\mathrm{Imm}_{k-1}(A(i))\bigr).$$ -/
theorem hookImmanant_add_single_diag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i : ι) (c : R) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    (A + Matrix.single i i c).hookImmanant k =
      A.hookImmanant k +
        c * ((A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι) Subtype.val).hookImmanant k +
          (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι) Subtype.val).hookImmanant (k - 1)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (lt_of_lt_of_le hk1 hkn)
  let e : ι ≃ Fin (n + 1) := (Fintype.equivFin ι).trans (finCongr hn)
  let B := A.reindex e e
  have h1 : (A + Matrix.single i i c).reindex e e = B + Matrix.single (e i) (e i) c := by
    ext a b; by_cases ha : a = e i <;> by_cases hb : b = e i <;>
      simp [B, Matrix.single_apply, ha, hb, e.eq_symm_apply]
  let ef : Fin n ≃ {x : Fin (n + 1) // x ≠ e i} := (finSuccAboveOrderIso (e i)).toEquiv
  let esub : Fin n ≃ {x : ι // x ≠ i} :=
    ef.trans (Equiv.subtypeEquiv e.symm (fun y ↦ by simp [e.symm_apply_eq]))
  have hsub : ∀ m : ℕ,
      (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι) Subtype.val).hookImmanant m =
        ((B.submatrix Subtype.val Subtype.val).reindex ef.symm ef.symm).hookImmanant m := fun m ↦ by
    rw [← hookImmanant_reindex esub.symm m]
    congr 1
  rw [← hookImmanant_reindex e k (A + Matrix.single i i c), h1, ← hookImmanant_reindex e k A,
    hsub k, hsub (k - 1), hookImmanant_fin_eq_immanant_hookChar,
    hookImmanant_fin_eq_immanant_hookChar, immanant_add_single_diag_eq]
  congr 2
  rw [hookImmanant_fin_eq_immanant_hookChar, hookImmanant_fin_eq_immanant_hookChar,
    ← Matrix.immanant_add_left, Matrix.immanant_eq_sum, Matrix.immanant_eq_sum,
    ← Equiv.sum_comp ef.permCongr]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hstep : ∀ j : Fin n, (ef (τ j) : Fin (n + 1)) =
      (fixSubtypeEquiv (e i) (ef.permCongr τ)).val (ef j) := fun j ↦ by
    rw [fixSubtypeEquiv_apply_ne]; simp [Equiv.permCongr_apply]
  have hch := Nat.Partition.hookChar_one_rimHook hk1 (fixSubtypeEquiv (e i)
      (ef.permCongr τ)).property
    ef hstep
  rw [Pi.add_apply, ← Int.cast_add, ← hch]
  congr 1
  exact (Equiv.prod_comp ef (fun x ↦ (B.submatrix Subtype.val Subtype.val)
    ((ef.permCongr τ) x) x)).symm.trans (Finset.prod_congr rfl fun j _ ↦ by
      simp [Matrix.reindex_apply, Matrix.submatrix_apply])

/-- Linearity of `Matrix.hookImmanant` under adding a single-entry matrix $c E_{uv}$. -/
theorem hookImmanant_add_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι) (c : R) (k : ℕ) :
    (A + Matrix.single u v c).hookImmanant k =
      A.hookImmanant k + c * (A.updateRow u (Pi.single v 1)).hookImmanant k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 : (A + Matrix.single u v c).reindex e e =
      A.reindex e e + Matrix.single (e u) (e v) c := by
    ext a b; by_cases ha : a = e u <;> by_cases hb : b = e v <;>
      simp [Matrix.single_apply, ha, hb, e.eq_symm_apply]
  have h2 : (A.updateRow u (Pi.single v 1)).reindex e e =
      (A.reindex e e).updateRow (e u) (Pi.single (e v) 1) := by
    rw [reindex_updateRow_eq]
    congr 1
    funext b
    by_cases hb : b = e v
    · subst hb; simp
    · have hb' : e.symm b ≠ v := fun h ↦ hb (e.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb']
  rw [← hookImmanant_reindex e k (A + Matrix.single u v c), h1, ← hookImmanant_reindex e k A,
    ← hookImmanant_reindex e k (A.updateRow u (Pi.single v 1)), h2,
    hookImmanant_fin_eq_immanant_hookChar, hookImmanant_fin_eq_immanant_hookChar,
    hookImmanant_fin_eq_immanant_hookChar]
  exact immanant_add_single_aux _ (A.reindex e e) (e u) (e v) c

private def swapSumEquiv {n : ℕ} {u v : Fin (n + 2)} (huv : u ≠ v)
    (e : Fin n ≃ {x : Fin (n + 2) // x ≠ u ∧ x ≠ v}) : Bool ⊕ Fin n ≃ Fin (n + 2) where
  toFun := Sum.elim (fun b ↦ if b then u else v) (fun j ↦ (e j : Fin (n + 2)))
  invFun x := if hx : x = u then Sum.inl true
    else if hx' : x = v then Sum.inl false else Sum.inr (e.symm ⟨x, hx, hx'⟩)
  left_inv := by
    rintro (b | j)
    · cases b <;> simp [huv.symm]
    · simp [(e j).property.1, (e j).property.2]
  right_inv := fun x ↦ by
    by_cases hxu : x = u
    · simp [hxu]
    · by_cases hxv : x = v <;> simp [hxu, hxv, huv.symm]

private def swapSubtypeEquiv {n : ℕ} {u v : Fin (n + 2)} (huv : u ≠ v)
    (e : Fin n ≃ {x : Fin (n + 2) // x ≠ u ∧ x ≠ v}) :
    Equiv.Perm (Fin n) ≃ {σ : Equiv.Perm (Fin (n + 2)) // σ u = v ∧ σ v = u} :=
  let sumE := swapSumEquiv huv e
  { toFun := fun σ' ↦ ⟨sumE.permCongr (Equiv.Perm.sumCongr (Equiv.swap true false) σ'), by
      have hu : sumE.symm u = Sum.inl true := sumE.symm_apply_eq.mpr rfl
      have hv : sumE.symm v = Sum.inl false := sumE.symm_apply_eq.mpr (by simp [sumE, swapSumEquiv])
      constructor
      · rw [Equiv.permCongr_apply, hu]; simp [sumE, swapSumEquiv]
      · rw [Equiv.permCongr_apply, hv]; simp [sumE, swapSumEquiv]⟩
    invFun := fun σ ↦ e.symm.permCongr (σ.val.subtypePerm fun x ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hx ↦ h2 (hx ▸ σ.property.1), fun hx ↦ h1 (hx ▸ σ.property.2)⟩,
       fun ⟨h1, h2⟩ ↦ ⟨fun hx ↦ h2 (σ.val.injective (hx.trans σ.property.2.symm)),
         fun hx ↦ h1 (σ.val.injective (hx.trans σ.property.1.symm))⟩⟩)
    left_inv := fun σ' ↦ Equiv.ext fun j ↦ by
      have hj : sumE.symm (e j : Fin (n + 2)) = Sum.inr j := sumE.symm_apply_eq.mpr rfl
      apply e.injective; apply Subtype.ext
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Equiv.Perm.subtypePerm_apply]
      rw [hj]; rfl
    right_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
      by_cases hxu : x = u
      · subst hxu
        have hu : sumE.symm x = Sum.inl true := sumE.symm_apply_eq.mpr rfl
        rw [Equiv.permCongr_apply, hu]; simp [σ.property.1, sumE, swapSumEquiv]
      · by_cases hxv : x = v
        · subst hxv
          have hv : sumE.symm x = Sum.inl false :=
            sumE.symm_apply_eq.mpr (by simp [sumE, swapSumEquiv])
          rw [Equiv.permCongr_apply, hv]; simp [σ.property.2, sumE, swapSumEquiv]
        · obtain ⟨j, hj⟩ := e.surjective ⟨x, hxu, hxv⟩
          have hxj : (e j : Fin (n + 2)) = x := congrArg Subtype.val hj
          have hjs : sumE.symm x = Sum.inr j := sumE.symm_apply_eq.mpr hxj.symm
          rw [Equiv.permCongr_apply, hjs]
          simp [hj, sumE, swapSumEquiv] }

private lemma swapSubtypeEquiv_apply {n : ℕ} {u v : Fin (n + 2)} (huv : u ≠ v)
    (e : Fin n ≃ {x : Fin (n + 2) // x ≠ u ∧ x ≠ v}) (σ' : Equiv.Perm (Fin n)) (j : Fin n) :
    (swapSubtypeEquiv huv e σ').val (e j : Fin (n + 2)) = (e (σ' j) : Fin (n + 2)) := by
  let sumE := swapSumEquiv huv e
  have hjs : sumE.symm (e j : Fin (n + 2)) = Sum.inr j := sumE.symm_apply_eq.mpr rfl
  change (sumE.permCongr (Equiv.Perm.sumCongr (Equiv.swap true false) σ')) (e j) = _
  rw [Equiv.permCongr_apply, hjs]
  rfl

private lemma hookImmanant_eq_sum_fixed_plus_swap_fin {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) {u v : Fin (n + 2)} (huv : u ≠ v)
    (hrow : ∀ j : Fin (n + 2), j ≠ u → j ≠ v → A u j = 0)
    (hcol : ∀ i : Fin (n + 2), i ≠ u → i ≠ v → A i u = 0)
    {k : ℕ} (hk1 : 1 ≤ k)
    (eu : Fin (n + 1) ≃ {x : Fin (n + 2) // x ≠ u})
    (euv : Fin n ≃ {x : Fin (n + 2) // x ≠ u ∧ x ≠ v}) :
    A.hookImmanant k =
      A u u * ((A.submatrix (fun j ↦ (eu j : Fin (n + 2)))
        (fun j ↦ (eu j : Fin (n + 2)))).hookImmanant k +
        (A.submatrix (fun j ↦ (eu j : Fin (n + 2)))
          (fun j ↦ (eu j : Fin (n + 2)))).hookImmanant (k - 1)) +
      A u v * A v u *
        ((if 2 ≤ k then (A.submatrix (fun j ↦ (euv j : Fin (n + 2)))
          (fun j ↦ (euv j : Fin (n + 2)))).hookImmanant (k - 2) else 0) -
         (if n = 0 ∧ k = 1 then 1 else
          (A.submatrix (fun j ↦ (euv j : Fin (n + 2)))
            (fun j ↦ (euv j : Fin (n + 2)))).hookImmanant k)) := by
  classical
  rw [hookImmanant_fin_eq_sum_hookChar]
  have hvanish : ∀ σ : Equiv.Perm (Fin (n + 2)),
      ¬ (σ u = u ∨ (σ u = v ∧ σ v = u)) →
        (Nat.Partition.hookChar (n + 2) k σ : R) * ∏ j : Fin (n + 2), A (σ j) j = 0 := fun σ h ↦ by
    have hprod : ∏ j : Fin (n + 2), A (σ j) j = 0 := by
      by_cases hσu_u : σ u = u
      · exact False.elim (h (Or.inl hσu_u))
      · by_cases hσu_v : σ u = v
        · have hσv_ne : σ v ≠ u := fun hvu ↦ h (Or.inr ⟨hσu_v, hvu⟩)
          have h1 : σ⁻¹ u ≠ u := fun h' ↦ hσu_u ((congrArg σ h').symm.trans (σ.apply_symm_apply u))
          have h2 : σ⁻¹ u ≠ v := fun h' ↦ hσv_ne ((congrArg σ h').symm.trans (σ.apply_symm_apply u))
          refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ u)) ?_
          simpa using hrow (σ⁻¹ u) h1 h2
        · exact Finset.prod_eq_zero (Finset.mem_univ u) (hcol (σ u) hσu_u hσu_v)
    rw [hprod, mul_zero]
  have hdisj : Disjoint
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ u = u))
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ u = v ∧ σ v = u)) :=
    Finset.disjoint_left.mpr fun σ h1 h2 ↦
      huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hsplit : ∑ σ : Equiv.Perm (Fin (n + 2)),
      (Nat.Partition.hookChar (n + 2) k σ : R) * ∏ j : Fin (n + 2), A (σ j) j =
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ u = u),
        (Nat.Partition.hookChar (n + 2) k σ : R) * ∏ j : Fin (n + 2), A (σ j) j) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ u = v ∧ σ v = u),
        (Nat.Partition.hookChar (n + 2) k σ : R) * ∏ j : Fin (n + 2), A (σ j) j) := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hmem ↦ hvanish σ fun h ↦ ?_).symm
    exact hmem (Finset.mem_union.mpr (h.imp
      (fun h1 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      (fun h2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
  rw [hsplit]
  congr 1
  · let eFix : Equiv.Perm (Fin (n + 1)) ≃ {σ : Equiv.Perm (Fin (n + 2)) // σ u = u} :=
      eu.permCongr.trans (fixSubtypeEquiv u)
    rw [Finset.sum_subtype (p := fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ u = u) _ (fun _ ↦ by simp),
      ← Equiv.sum_comp eFix]
    have hterm1 : ∀ σ' : Equiv.Perm (Fin (n + 1)),
        (Nat.Partition.hookChar (n + 2) k (eFix σ').val : R) *
          ∏ j : Fin (n + 2), A ((eFix σ').val j) j =
        A u u * (((Nat.Partition.hookChar (n + 1) k σ' : R) +
          (Nat.Partition.hookChar (n + 1) (k - 1) σ' : R)) *
          ∏ j : Fin (n + 1), (A.submatrix (fun x ↦ (eu x : Fin (n + 2)))
            (fun x ↦ (eu x : Fin (n + 2)))) (σ' j) j) := fun σ' ↦ by
      have hfix : (eFix σ').val u = u := (eFix σ').property
      have hstep : ∀ j : Fin (n + 1), (eu (σ' j) : Fin (n + 2)) = (eFix σ').val (eu j) := fun j ↦ by
        simp [eFix, fixSubtypeEquiv_apply_ne, Equiv.permCongr_apply]
      rw [Nat.Partition.hookChar_one_rimHook hk1 hfix eu hstep, Int.cast_add,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), hfix, mul_left_comm _ (A u u)]
      congr 2
      refine (Finset.prod_bij (fun j _ ↦ (eu j : Fin (n + 2)))
        (fun j _ ↦ Finset.mem_erase.mpr ⟨(eu j).property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ eu.injective (Subtype.ext h))
        (fun x hx ↦ let ⟨j, hj⟩ := eu.surjective ⟨x, Finset.ne_of_mem_erase hx⟩
          ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩)
        fun j _ ↦ by simp [Matrix.submatrix_apply, ← hstep j]).symm
    simp_rw [hterm1, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib,
      hookImmanant_fin_eq_sum_hookChar]
  · rw [Finset.sum_subtype (p := fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ u = v ∧ σ v = u) _
        (fun _ ↦ by simp), ← Equiv.sum_comp (swapSubtypeEquiv huv euv)]
    have hterm2 : ∀ σ' : Equiv.Perm (Fin n),
        (Nat.Partition.hookChar (n + 2) k (swapSubtypeEquiv huv euv σ').val : R) *
          ∏ j : Fin (n + 2), A ((swapSubtypeEquiv huv euv σ').val j) j =
        A u v * A v u *
          (((if 2 ≤ k then (Nat.Partition.hookChar n (k - 2) σ' : R) else 0) -
            (if n = 0 ∧ k = 1 then 1 else (Nat.Partition.hookChar n k σ' : R))) *
            ∏ j : Fin n, (A.submatrix (fun x ↦ (euv x : Fin (n + 2)))
              (fun x ↦ (euv x : Fin (n + 2)))) (σ' j) j) := fun σ' ↦ by
      have ⟨hσu, hσv⟩ := (swapSubtypeEquiv huv euv σ').property
      have hstep : ∀ j : Fin n, (euv (σ' j) : Fin (n + 2)) =
          (swapSubtypeEquiv huv euv σ').val (euv j) := fun j ↦
        (swapSubtypeEquiv_apply huv euv σ' j).symm
      have hch := Nat.Partition.hookChar_two_rimHook hk1 huv hσu hσv euv hstep
      have hcast : (Nat.Partition.hookChar (n + 2) k (swapSubtypeEquiv huv euv σ').val : R) =
          (if 2 ≤ k then (Nat.Partition.hookChar n (k - 2) σ' : R) else 0) -
            (if n = 0 ∧ k = 1 then 1 else (Nat.Partition.hookChar n k σ' : R)) := by
        rw [hch, Int.cast_sub]; congr 1 <;> split_ifs <;> simp
      have hprod : ∏ j ∈ (Finset.univ.erase u).erase v,
            A ((swapSubtypeEquiv huv euv σ').val j) j =
          ∏ j : Fin n, (A.submatrix (fun x ↦ (euv x : Fin (n + 2)))
            (fun x ↦ (euv x : Fin (n + 2)))) (σ' j) j :=
        (Finset.prod_bij (fun j _ ↦ (euv j : Fin (n + 2)))
          (fun j _ ↦ Finset.mem_erase.mpr
            ⟨(euv j).property.2, Finset.mem_erase.mpr ⟨(euv j).property.1, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h ↦ euv.injective (Subtype.ext h))
          (fun x hx ↦ let ⟨j, hj⟩ := euv.surjective ⟨x, Finset.ne_of_mem_erase
              (Finset.mem_erase.mp hx).2, Finset.ne_of_mem_erase hx⟩
            ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩)
          fun j _ ↦ by simp [Matrix.submatrix_apply, ← hstep j]).symm
      rw [hcast, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        hσu, hσv, hprod]
      ring
    simp_rw [hterm2, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    congr 2
    · by_cases hk2 : 2 ≤ k
      · simp only [ite_eq_left hk2, hookImmanant_fin_eq_sum_hookChar]
      · simp [hk2]
    · by_cases h01 : n = 0 ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := h01; simp
      · simp only [ite_eq_right h01, hookImmanant_fin_eq_sum_hookChar]

/-- Fixed-plus-swap expansion for `Matrix.hookImmanant` at a pair $u \ne v$ such that row $u$ and
column $u$ are supported on $\{u, v\}$: combines 1-box and 2-box Murnaghan–Nakayama branching. -/
theorem hookImmanant_eq_sum_fixed_plus_swap {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) {u v : ι} (huv : u ≠ v)
    (hrow : ∀ j : ι, j ≠ u → j ≠ v → A u j = 0)
    (hcol : ∀ i : ι, i ≠ u → i ≠ v → A i u = 0)
    {k : ℕ} (hk1 : 1 ≤ k) :
    A.hookImmanant k =
      A u u * ((A.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).hookImmanant k +
        (A.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).hookImmanant (k - 1)) +
      A u v * A v u *
        ((if 2 ≤ k then
            (A.submatrix (Subtype.val : {x : ι // x ≠ u ∧ x ≠ v} → ι) Subtype.val).hookImmanant
              (k - 2)
          else 0) -
         (if Fintype.card ι = 2 ∧ k = 1 then 1 else
          (A.submatrix (Subtype.val : {x : ι // x ≠ u ∧ x ≠ v} → ι)
            Subtype.val).hookImmanant k)) := by
  have h2 : 2 ≤ Fintype.card ι := by
    have := Finset.card_le_univ ({u, v} : Finset ι); rwa [Finset.card_pair huv] at this
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 2 := ⟨Fintype.card ι - 2, by omega⟩
  let e : ι ≃ Fin (n + 2) := (Fintype.equivFin ι).trans (finCongr hn)
  have huve : e u ≠ e v := fun h ↦ huv (e.injective h)
  have hcu : Fintype.card {x : ι // x ≠ u} = n + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]; omega
  have hcuv : Fintype.card {x : ι // x ≠ u ∧ x ≠ v} = n := by
    have hc0 := Fintype.card_congr (Equiv.subtypeEquivRight (α := ι)
      (p := fun x ↦ x ≠ u ∧ x ≠ v) (q := fun x ↦ x ∉ ({u, v} : Finset ι))
      (fun _ ↦ by simp [not_or]))
    rw [hc0, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair huv, hn]; omega
  let esu : Fin (n + 1) ≃ {x : ι // x ≠ u} := (Fintype.equivFinOfCardEq hcu).symm
  let esuv : Fin n ≃ {x : ι // x ≠ u ∧ x ≠ v} := (Fintype.equivFinOfCardEq hcuv).symm
  let eu : Fin (n + 1) ≃ {x : Fin (n + 2) // x ≠ e u} :=
    esu.trans (Equiv.subtypeEquiv e (fun _ ↦ by simp))
  let euv : Fin n ≃ {x : Fin (n + 2) // x ≠ e u ∧ x ≠ e v} :=
    esuv.trans (Equiv.subtypeEquiv e (fun _ ↦ by simp))
  have hrow' : ∀ j : Fin (n + 2), j ≠ e u → j ≠ e v → (A.reindex e e) (e u) j = 0 := fun j h1 h2 ↦
    by simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
       exact hrow (e.symm j) (fun h ↦ h1 (by simpa using congrArg e h))
         (fun h ↦ h2 (by simpa using congrArg e h))
  have hcol' : ∀ i : Fin (n + 2), i ≠ e u → i ≠ e v → (A.reindex e e) i (e u) = 0 := fun i h1 h2 ↦
    by simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
       exact hcol (e.symm i) (fun h ↦ h1 (by simpa using congrArg e h))
         (fun h ↦ h2 (by simpa using congrArg e h))
  have hmain := hookImmanant_eq_sum_fixed_plus_swap_fin (A.reindex e e) huve hrow' hcol' hk1 eu euv
  rw [hookImmanant_reindex] at hmain
  have hsubu : ∀ m : ℕ,
      ((A.reindex e e).submatrix (fun j ↦ (eu j : Fin (n + 2)))
        (fun j ↦ (eu j : Fin (n + 2)))).hookImmanant m =
      (A.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).hookImmanant m := fun m ↦ by
    rw [← hookImmanant_reindex esu m]; congr 1; ext a b
    simp [eu, esu, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsubuv : ∀ m : ℕ,
      ((A.reindex e e).submatrix (fun j ↦ (euv j : Fin (n + 2)))
        (fun j ↦ (euv j : Fin (n + 2)))).hookImmanant m =
      (A.submatrix (Subtype.val : {x : ι // x ≠ u ∧ x ≠ v} → ι) Subtype.val).hookImmanant m :=
    fun m ↦ by
      rw [← hookImmanant_reindex esuv m]; congr 1; ext a b
      simp [euv, esuv, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hsubu k, hsubu (k - 1), hsubuv (k - 2), hsubuv k] at hmain
  simpa [hn, Matrix.reindex_apply] using hmain

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Sharpness witness over $\mathbb{Z}/3\mathbb{Z}$: at $n = 4, k = 2$, the leading degree-$4$
coefficient $\binom{3}{1} = 3$ vanishes modulo $3$. -/
theorem hookImmanantPoly_coeff_card_zmod_sharp (M : Matrix (Fin 4) (Fin 4) (ZMod 3)) :
    (M.hookImmanantPoly 2).coeff 4 = 0 :=
  (hookImmanantPoly_coeff_card (k := 2) (by decide) (by decide) M).trans
    (by decide : (Nat.choose (Fintype.card (Fin 4) - 1) (2 - 1) : ZMod 3) = 0)

/-- Concrete empty-matrix and diagonal-matrix witness for `Matrix.hookImmanant`. -/
theorem hookImmanant_empty_and_diag_witness (M₀ : Matrix (Fin 0) (Fin 0) ℤ) :
    M₀.hookImmanant 0 = 1 ∧ M₀.hookImmanant 1 = 0 ∧
      (Matrix.diagonal (![(2 : ℤ), 3, 5])).hookImmanant 2 = 60 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [hookImmanant_diagonal (by decide) (by decide)]
  norm_num [Fin.prod_univ_three, Nat.choose]

end Matrix
