/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The Nullity Theorem and Complementary Submatrix Ranks

Under standard Lean axioms, this module establishes the subspace–quotient nullity duality for
linear equivalences and the Gustafson / Fiedler–Markham block nullity and complementary submatrix
rank theorems for mutually inverse matrices and invertible block-partitioned matrices:

1. **Subspace–quotient nullity isomorphism (`LinearEquiv.kerMkQCompDomRestrict`)**:
   for an `R`-linear equivalence `e : V ≃ₗ[R] W` and submodules `U₁ ≤ V` and `U₂ ≤ W`, restricting
   `e` yields a canonical `R`-linear equivalence between `ker (U₂.mkQ ∘ e|_{U₁})` and
   `ker (U₁.mkQ ∘ e.symm|_{U₂})`, whence their cardinal `Module.rank` and `Module.finrank` coincide
   over any division ring.
2. **Gustafson / Fiedler–Markham block nullity and rank theorem**:
   for mutually inverse `2 × 2` `Sum`-partitioned matrices `A` and `B` (`A * B = 1`, `B * A = 1`)
   over a commutative ring, multiplication by `B₂₁` restricts to an explicit `R`-linear equivalence
   `ker B₁₁.mulVecLin ≃ₗ[R] ker A₂₂.mulVecLin` with inverse `A₁₂`; over a field `F`,
   `finrank F (ker B₁₁.mulVecLin) = finrank F (ker A₂₂.mulVecLin)` and
   `B₁₁.rank + card n₂ = A₂₂.rank + card m₁`, yielding off-diagonal block rank invariance
   `(A⁻¹)₂₁.rank = A₂₁.rank` and `(A⁻¹)₁₂.rank = A₁₂.rank` for invertible square block matrices.
3. **Complementary submatrix and `Σ`-block rank invariance**:
   predicate (`P : m → Prop`), `Finset` (`S : Finset m`), and `Σ`-block (`S : Finset V`)
   specializations equating complementary nullities, weighted complementary submatrix ranks, and
   off-diagonal submatrix ranks under matrix inversion.
4. **Low-dimensional witnesses and sharpness over `ℚ`**:
   concrete `2 × 2` and `3 × 3` witnesses over `ℚ` exhibiting nontrivial kernel duality, support
   fill-in with preserved off-diagonal rank, failure for singular reflexive generalized inverses,
   and necessity of the cardinality balance condition `card (C₀ᶜ) = card R₀`.

## Main definitions

- `LinearEquiv.kerMkQCompDomRestrict`: canonical linear equivalence between
  `ker (U₂.mkQ ∘ e|_{U₁})` and `ker (U₁.mkQ ∘ e.symm|_{U₂})`.
- `Matrix.kerSubmatrixInlEquiv`: explicit linear equivalence
  `ker (B.submatrix Sum.inl Sum.inl).mulVecLin ≃ₗ[R] ker (A.submatrix Sum.inr Sum.inr).mulVecLin`
  for `A * B = 1`, `B * A = 1`.
- `Matrix.kerSubmatrixComplEquiv`: complementary submatrix kernel equivalence for predicates
  `P : m → Prop` and `Q : n → Prop`.

## Main results

- `LinearEquiv.lift_rank_ker_mkQ_comp_domRestrict_eq`,
  `LinearEquiv.rank_ker_mkQ_comp_domRestrict_eq`,
  `LinearEquiv.finrank_ker_mkQ_comp_domRestrict_eq`: cardinal and finite dimension equalities for
  subspace–quotient nullity.
- `Matrix.finrank_ker_submatrix_inl_eq`, `Matrix.rank_submatrix_inl_add_card_eq`: block nullity
  equality and the block rank-balance identity.
- `Matrix.IsUnit.rank_inv_submatrix_inl_add_card_eq`,
  `Matrix.IsUnit.rank_inv_submatrix_inr_inl_eq`,
  `Matrix.IsUnit.rank_inv_submatrix_inl_inr_eq`: diagonal rank balance and off-diagonal block rank
  invariance under inversion of `Sum`-partitioned square matrices.
- `Matrix.finrank_ker_submatrix_compl_eq`, `Matrix.rank_submatrix_compl_add_card_eq`,
  `Matrix.IsUnit.rank_inv_submatrix_compl_eq`,
  `Matrix.IsUnit.rank_inv_submatrix_compl_right_eq`,
  `Matrix.finrank_ker_submatrix_finset_compl_eq`,
  `Matrix.rank_submatrix_finset_compl_add_card_eq`,
  `Matrix.IsUnit.rank_inv_submatrix_finset_compl_eq`,
  `Matrix.IsUnit.rank_inv_submatrix_finset_compl_right_eq`,
  `Matrix.IsUnit.rank_inv_sigmaSubmatrix_compl_eq`,
  `Matrix.IsUnit.rank_inv_sigmaSubmatrix_compl_right_eq`: predicate, `Finset`, and `Σ`-block
  complementary submatrix nullity and rank theorems.
- `Matrix.exists_finrank_ker_submatrix_inl_pos_rat`,
  `Matrix.exists_rank_inv_submatrix_finset_compl_fillin_rat`,
  `Matrix.exists_generalized_inv_rank_submatrix_finset_compl_ne_rat`,
  `Matrix.exists_isUnit_rank_inv_submatrix_finset_ne_rat`: concrete witnesses and sharpness
  counterexamples over `ℚ`.

## References

- W. H. Gustafson, *A note on matrix inversion*, Linear Algebra and its Applications **57** (1984),
  71–73. `doi:10.1016/0024-3795(84)90177-0`
- M. Fiedler and T. L. Markham, *Completing a matrix when certain entries of its inverse are
  specified*, Linear Algebra and its Applications **74** (1986), 225–237.
  `doi:10.1016/0024-3795(86)90125-4`
- M. Fiedler, *Special Matrices and Their Applications in Numerical Mathematics*, Springer, 1986.
  `doi:10.1007/978-94-009-4335-3`
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  `doi:10.1017/cbo9781139020411`
* Nithin Govindarajan, Shivkumar Chandrasekaran, Patrick Dewilde, *Tree quasi-separable
  matrices: a simultaneous generalization of sequentially and hierarchically semi-separable
  representations*, arXiv:2402.13381 (2024) (source licensed under CC BY 4.0).

## Tags

matrix inversion, nullity theorem, block matrix, complementary submatrix, rank invariance
-/

public section

namespace LinearEquiv

section Ring

variable {R V W : Type*} [Ring R] [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]

/-- **Subspace–quotient nullity isomorphism.** Given an `R`-linear equivalence `e : V ≃ₗ[R] W` and
submodules `U₁ ≤ V` and `U₂ ≤ W`, restricting `e` induces a canonical `R`-linear equivalence
between `ker (U₂.mkQ ∘ e|_{U₁})` and `ker (U₁.mkQ ∘ e.symm|_{U₂})`. -/
@[expose]
def kerMkQCompDomRestrict (e : V ≃ₗ[R] W) (U₁ : Submodule R V) (U₂ : Submodule R W) :
    LinearMap.ker (U₂.mkQ.comp (e.toLinearMap.domRestrict U₁)) ≃ₗ[R]
      LinearMap.ker (U₁.mkQ.comp (e.symm.toLinearMap.domRestrict U₂)) where
  toFun u :=
    ⟨⟨e u.val.val, by
        have hu := u.property
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.domRestrict_apply,
          ← LinearMap.mem_ker, Submodule.ker_mkQ] at hu
        exact hu⟩,
      by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.domRestrict_apply]
        change U₁.mkQ (e.symm (e u.val.val)) = 0
        rw [e.symm_apply_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact u.val.property⟩
  invFun w :=
    ⟨⟨e.symm w.val.val, by
        have hw := w.property
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.domRestrict_apply,
          ← LinearMap.mem_ker, Submodule.ker_mkQ] at hw
        exact hw⟩,
      by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.domRestrict_apply]
        change U₂.mkQ (e (e.symm w.val.val)) = 0
        rw [e.apply_symm_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact w.val.property⟩
  map_add' u₁ u₂ := Subtype.ext <| Subtype.ext <| e.map_add u₁.val.val u₂.val.val
  map_smul' c u := Subtype.ext <| Subtype.ext <| e.map_smul c u.val.val
  left_inv u := Subtype.ext <| Subtype.ext <| e.symm_apply_apply u.val.val
  right_inv w := Subtype.ext <| Subtype.ext <| e.apply_symm_apply w.val.val

/-- Symmetry of `LinearEquiv.kerMkQCompDomRestrict` swaps `(e, U₁, U₂)` with `(e.symm, U₂, U₁)`. -/
theorem kerMkQCompDomRestrict_symm (e : V ≃ₗ[R] W) (U₁ : Submodule R V) (U₂ : Submodule R W) :
    (e.kerMkQCompDomRestrict U₁ U₂).symm = e.symm.kerMkQCompDomRestrict U₂ U₁ :=
  rfl

@[simp, grind =]
theorem kerMkQCompDomRestrict_apply (e : V ≃ₗ[R] W) (U₁ : Submodule R V) (U₂ : Submodule R W)
    (u : LinearMap.ker (U₂.mkQ.comp (e.toLinearMap.domRestrict U₁))) :
    ((e.kerMkQCompDomRestrict U₁ U₂ u : U₂) : W) = e ((u : U₁) : V) :=
  rfl

@[simp, grind =]
theorem kerMkQCompDomRestrict_symm_apply (e : V ≃ₗ[R] W) (U₁ : Submodule R V) (U₂ : Submodule R W)
    (w : LinearMap.ker (U₁.mkQ.comp (e.symm.toLinearMap.domRestrict U₂))) :
    (((e.kerMkQCompDomRestrict U₁ U₂).symm w : U₁) : V) = e.symm ((w : U₂) : W) :=
  rfl

end Ring

section DivisionRing

universe u v

/-- Universe-polymorphic cardinal dimension equality for `ker (U₂.mkQ ∘ e|_{U₁})` and
`ker (U₁.mkQ ∘ e.symm|_{U₂})` over a division ring `K`. -/
theorem lift_rank_ker_mkQ_comp_domRestrict_eq
    {K : Type*} {V : Type u} {W : Type v} [DivisionRing K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (e : V ≃ₗ[K] W) (U₁ : Submodule K V) (U₂ : Submodule K W) :
    Cardinal.lift.{v} (Module.rank K (LinearMap.ker (U₂.mkQ.comp (e.toLinearMap.domRestrict U₁)))) =
      Cardinal.lift.{u}
        (Module.rank K (LinearMap.ker (U₁.mkQ.comp (e.symm.toLinearMap.domRestrict U₂)))) :=
  (e.kerMkQCompDomRestrict U₁ U₂).lift_rank_eq

/-- Cardinal dimension equality for `ker (U₂.mkQ ∘ e|_{U₁})` and `ker (U₁.mkQ ∘ e.symm|_{U₂})`
for vector spaces in a common universe over a division ring `K`. -/
theorem rank_ker_mkQ_comp_domRestrict_eq
    {K : Type*} {V W : Type u} [DivisionRing K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (e : V ≃ₗ[K] W) (U₁ : Submodule K V) (U₂ : Submodule K W) :
    Module.rank K (LinearMap.ker (U₂.mkQ.comp (e.toLinearMap.domRestrict U₁))) =
      Module.rank K (LinearMap.ker (U₁.mkQ.comp (e.symm.toLinearMap.domRestrict U₂))) :=
  (e.kerMkQCompDomRestrict U₁ U₂).rank_eq

/-- Finite dimension (`Module.finrank`) equality for `ker (U₂.mkQ ∘ e|_{U₁})` and
`ker (U₁.mkQ ∘ e.symm|_{U₂})` over a division ring `K`. -/
theorem finrank_ker_mkQ_comp_domRestrict_eq
    {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (e : V ≃ₗ[K] W) (U₁ : Submodule K V) (U₂ : Submodule K W) :
    Module.finrank K (LinearMap.ker (U₂.mkQ.comp (e.toLinearMap.domRestrict U₁))) =
      Module.finrank K (LinearMap.ker (U₁.mkQ.comp (e.symm.toLinearMap.domRestrict U₂))) :=
  (e.kerMkQCompDomRestrict U₁ U₂).finrank_eq

end DivisionRing

end LinearEquiv

namespace Matrix

section CommRing

private lemma mulVec_sumElim_zero {R m₁ m₂ n₁ n₂ : Type*} [CommRing R] [Fintype m₁] [Fintype m₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R) (x : m₁ → R) :
    B *ᵥ Sum.elim x 0 =
      Sum.elim ((B.submatrix Sum.inl Sum.inl) *ᵥ x) ((B.submatrix Sum.inr Sum.inl) *ᵥ x) := by
  ext j
  cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_zero_sumElim {R m₁ m₂ n₁ n₂ : Type*} [CommRing R] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) (y : n₂ → R) :
    A *ᵥ Sum.elim 0 y =
      Sum.elim ((A.submatrix Sum.inl Sum.inr) *ᵥ y) ((A.submatrix Sum.inr Sum.inr) *ᵥ y) := by
  ext i
  cases i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_inr_inl_of_ker_inl_inl
    {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Finite m₂] [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hAB : A * B = 1) {x : m₁ → R} (hx : (B.submatrix Sum.inl Sum.inl) *ᵥ x = 0) :
    (A.submatrix Sum.inl Sum.inr) *ᵥ ((B.submatrix Sum.inr Sum.inl) *ᵥ x) = x ∧
      (A.submatrix Sum.inr Sum.inr) *ᵥ ((B.submatrix Sum.inr Sum.inl) *ᵥ x) = 0 := by
  classical
  have : Fintype m₂ := Fintype.ofFinite m₂
  have hBx :
      B *ᵥ Sum.elim x (0 : m₂ → R) =
        Sum.elim (0 : n₁ → R) ((B.submatrix Sum.inr Sum.inl) *ᵥ x) := by
    rw [mulVec_sumElim_zero, hx]
  have hABx : A *ᵥ (B *ᵥ Sum.elim x (0 : m₂ → R)) = Sum.elim x (0 : m₂ → R) := by
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  rw [hBx, mulVec_zero_sumElim] at hABx
  constructor <;> ext i
  · simpa using congrFun hABx (Sum.inl i)
  · simpa using congrFun hABx (Sum.inr i)

private lemma mulVec_inl_inr_of_ker_inr_inr
    {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Finite n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hBA : B * A = 1) {y : n₂ → R} (hy : (A.submatrix Sum.inr Sum.inr) *ᵥ y = 0) :
    (B.submatrix Sum.inl Sum.inl) *ᵥ ((A.submatrix Sum.inl Sum.inr) *ᵥ y) = 0 ∧
      (B.submatrix Sum.inr Sum.inl) *ᵥ ((A.submatrix Sum.inl Sum.inr) *ᵥ y) = y := by
  classical
  have : Fintype n₁ := Fintype.ofFinite n₁
  have hAy :
      A *ᵥ Sum.elim (0 : n₁ → R) y =
        Sum.elim ((A.submatrix Sum.inl Sum.inr) *ᵥ y) (0 : m₂ → R) := by
    rw [mulVec_zero_sumElim, hy]
  have hBAy : B *ᵥ (A *ᵥ Sum.elim (0 : n₁ → R) y) = Sum.elim (0 : n₁ → R) y := by
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  rw [hAy, mulVec_sumElim_zero] at hBAy
  constructor <;> ext j
  · simpa using congrFun hBAy (Sum.inl j)
  · simpa using congrFun hBAy (Sum.inr j)

/-- **Block nullity isomorphism.** For mutually inverse block matrices
`A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R` and `B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R` (`A * B = 1`,
`B * A = 1`) over a commutative ring `R`, multiplication by the `(2, 1)` block
`B.submatrix Sum.inr Sum.inl` restricts to a canonical `R`-linear equivalence between
`ker (B.submatrix Sum.inl Sum.inl).mulVecLin` and `ker (A.submatrix Sum.inr Sum.inr).mulVecLin`,
with inverse given by multiplication by `A.submatrix Sum.inl Sum.inr`. -/
@[expose]
def kerSubmatrixInlEquiv
    {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hAB : A * B = 1) (hBA : B * A = 1) :
    LinearMap.ker (B.submatrix Sum.inl Sum.inl).mulVecLin ≃ₗ[R]
      LinearMap.ker (A.submatrix Sum.inr Sum.inr).mulVecLin where
  toFun x :=
    ⟨(B.submatrix Sum.inr Sum.inl) *ᵥ x.val, by
      exact LinearMap.mem_ker.mpr <|
        (mulVec_inr_inl_of_ker_inl_inl hAB (LinearMap.mem_ker.mp x.property)).2⟩
  invFun y :=
    ⟨(A.submatrix Sum.inl Sum.inr) *ᵥ y.val, by
      exact LinearMap.mem_ker.mpr <|
        (mulVec_inl_inr_of_ker_inr_inr hBA (LinearMap.mem_ker.mp y.property)).1⟩
  map_add' x₁ x₂ := by exact Subtype.ext <| Matrix.mulVec_add _ x₁.val x₂.val
  map_smul' c x := by exact Subtype.ext <| Matrix.mulVec_smul _ c x.val
  left_inv x := by
    exact Subtype.ext <| (mulVec_inr_inl_of_ker_inl_inl hAB (LinearMap.mem_ker.mp x.property)).1
  right_inv y := by
    exact Subtype.ext <| (mulVec_inl_inr_of_ker_inr_inr hBA (LinearMap.mem_ker.mp y.property)).2

@[simp, grind =]
theorem kerSubmatrixInlEquiv_apply
    {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (x : LinearMap.ker (B.submatrix Sum.inl Sum.inl).mulVecLin) :
    (kerSubmatrixInlEquiv hAB hBA x : n₂ → R) = (B.submatrix Sum.inr Sum.inl) *ᵥ (x : m₁ → R) :=
  rfl

/-- Coordinate characterization of `Matrix.kerSubmatrixInlEquiv` as the second block component of
`B *ᵥ Sum.elim x 0`. -/
theorem kerSubmatrixInlEquiv_apply_eq_mulVec_sumElim
    {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (x : LinearMap.ker (B.submatrix Sum.inl Sum.inl).mulVecLin) (j : n₂) :
    (kerSubmatrixInlEquiv hAB hBA x : n₂ → R) j =
      (B *ᵥ Sum.elim (x : m₁ → R) 0) (Sum.inr j) := by
  rw [mulVec_sumElim_zero, Sum.elim_inr]
  rfl

@[simp, grind =]
theorem kerSubmatrixInlEquiv_symm_apply
    {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (y : LinearMap.ker (A.submatrix Sum.inr Sum.inr).mulVecLin) :
    ((kerSubmatrixInlEquiv hAB hBA).symm y : m₁ → R) =
      (A.submatrix Sum.inl Sum.inr) *ᵥ (y : n₂ → R) :=
  rfl

/-- Coordinate characterization of `(Matrix.kerSubmatrixInlEquiv hAB hBA).symm` as the first block
component of `A *ᵥ Sum.elim 0 y`. -/
theorem kerSubmatrixInlEquiv_symm_apply_eq_mulVec_sumElim
    {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (y : LinearMap.ker (A.submatrix Sum.inr Sum.inr).mulVecLin) (i : m₁) :
    ((kerSubmatrixInlEquiv hAB hBA).symm y : m₁ → R) i =
      (A *ᵥ Sum.elim 0 (y : n₂ → R)) (Sum.inl i) := by
  rw [mulVec_zero_sumElim, Sum.elim_inl]
  rfl

/-- **Complementary submatrix nullity isomorphism.** Given mutually inverse matrices
`A : Matrix m n R` and `B : Matrix n m R` (`A * B = 1`, `B * A = 1`) over a commutative ring `R`
and decidable predicates `P : m → Prop` and `Q : n → Prop`, multiplication by the `(¬ Q, P)`
submatrix of `B` restricts to an `R`-linear equivalence between the kernel of `B[Q, P]` and the
kernel of `A[¬ P, ¬ Q]`. -/
@[expose]
def kerSubmatrixComplEquiv
    {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n R} {B : Matrix n m R} (hAB : A * B = 1) (hBA : B * A = 1)
    (P : m → Prop) (Q : n → Prop) [DecidablePred P] [DecidablePred Q] :
    LinearMap.ker
      (B.submatrix (Subtype.val : {j // Q j} → n) (Subtype.val : {i // P i} → m)).mulVecLin ≃ₗ[R]
    LinearMap.ker
      (A.submatrix (Subtype.val : {i // ¬ P i} → m)
        (Subtype.val : {j // ¬ Q j} → n)).mulVecLin :=
  kerSubmatrixInlEquiv
    (A := A.submatrix (Equiv.sumCompl P) (Equiv.sumCompl Q))
    (B := B.submatrix (Equiv.sumCompl Q) (Equiv.sumCompl P))
    (by rw [submatrix_mul_equiv, hAB, submatrix_one_equiv])
    (by rw [submatrix_mul_equiv, hBA, submatrix_one_equiv])

/-- Definition of `Matrix.kerSubmatrixComplEquiv` via `Matrix.kerSubmatrixInlEquiv` along
`Equiv.sumCompl`. -/
theorem kerSubmatrixComplEquiv_def
    {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n R} {B : Matrix n m R} (hAB : A * B = 1) (hBA : B * A = 1)
    (P : m → Prop) (Q : n → Prop) [DecidablePred P] [DecidablePred Q] :
    kerSubmatrixComplEquiv hAB hBA P Q =
      kerSubmatrixInlEquiv
        (A := A.submatrix (Equiv.sumCompl P) (Equiv.sumCompl Q))
        (B := B.submatrix (Equiv.sumCompl Q) (Equiv.sumCompl P))
        (by rw [submatrix_mul_equiv, hAB, submatrix_one_equiv])
        (by rw [submatrix_mul_equiv, hBA, submatrix_one_equiv]) :=
  rfl

@[simp, grind =]
theorem kerSubmatrixComplEquiv_apply
    {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n R} {B : Matrix n m R} (hAB : A * B = 1) (hBA : B * A = 1)
    (P : m → Prop) (Q : n → Prop) [DecidablePred P] [DecidablePred Q]
    (x : LinearMap.ker
      (B.submatrix (Subtype.val : {j // Q j} → n) (Subtype.val : {i // P i} → m)).mulVecLin) :
    (kerSubmatrixComplEquiv hAB hBA P Q x : {j // ¬ Q j} → R) =
      (B.submatrix (Subtype.val : {j // ¬ Q j} → n) (Subtype.val : {i // P i} → m)) *ᵥ
        (x : {i // P i} → R) :=
  rfl

@[simp, grind =]
theorem kerSubmatrixComplEquiv_symm_apply
    {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n R} {B : Matrix n m R} (hAB : A * B = 1) (hBA : B * A = 1)
    (P : m → Prop) (Q : n → Prop) [DecidablePred P] [DecidablePred Q]
    (y : LinearMap.ker
      (A.submatrix (Subtype.val : {i // ¬ P i} → m)
        (Subtype.val : {j // ¬ Q j} → n)).mulVecLin) :
    ((kerSubmatrixComplEquiv hAB hBA P Q).symm y : {i // P i} → R) =
      (A.submatrix (Subtype.val : {i // P i} → m) (Subtype.val : {j // ¬ Q j} → n)) *ᵥ
        (y : {j // ¬ Q j} → R) :=
  rfl

end CommRing

section Field

variable {F : Type*} [Field F]

/-- **Block nullity theorem.** Over a field `F`, for mutually inverse block matrices
`A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) F` and `B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) F` (`A * B = 1`,
`B * A = 1`), the kernels of `B₁₁` and `A₂₂` have equal dimension. -/
theorem finrank_ker_submatrix_inl_eq
    {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) F} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) F}
    (hAB : A * B = 1) (hBA : B * A = 1) :
    Module.finrank F (LinearMap.ker (B.submatrix Sum.inl Sum.inl).mulVecLin) =
      Module.finrank F (LinearMap.ker (A.submatrix Sum.inr Sum.inr).mulVecLin) :=
  (kerSubmatrixInlEquiv hAB hBA).finrank_eq

/-- **Gustafson / Fiedler–Markham block rank theorem.** Over a field `F`, for mutually inverse
block matrices `A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) F` and `B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) F`
(`A * B = 1`, `B * A = 1`),
`(B.submatrix Sum.inl Sum.inl).rank + Fintype.card n₂ =
  (A.submatrix Sum.inr Sum.inr).rank + Fintype.card m₁`. -/
theorem rank_submatrix_inl_add_card_eq
    {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) F} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) F}
    (hAB : A * B = 1) (hBA : B * A = 1) :
    (B.submatrix Sum.inl Sum.inl).rank + Fintype.card n₂ =
      (A.submatrix Sum.inr Sum.inr).rank + Fintype.card m₁ := by
  have hB := (B.submatrix Sum.inl Sum.inl).mulVecLin.finrank_range_add_finrank_ker
  have hA := (A.submatrix Sum.inr Sum.inr).mulVecLin.finrank_range_add_finrank_ker
  have hker := finrank_ker_submatrix_inl_eq hAB hBA
  rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at hB hA
  omega

/-- For an invertible block matrix `A : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) F`, the ranks of `(A⁻¹)₁₁` and
`A₂₂` satisfy `(A⁻¹)₁₁.rank + Fintype.card m₂ = A₂₂.rank + Fintype.card m₁`. -/
theorem IsUnit.rank_inv_submatrix_inl_add_card_eq
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) F} (hA : IsUnit A) :
    (A⁻¹.submatrix Sum.inl Sum.inl).rank + Fintype.card m₂ =
      (A.submatrix Sum.inr Sum.inr).rank + Fintype.card m₁ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  exact rank_submatrix_inl_add_card_eq (mul_nonsing_inv A hdet) (nonsing_inv_mul A hdet)

/-- **Lower-left off-diagonal block rank invariance.** For an invertible square block matrix
`A : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) F`, `(A⁻¹.submatrix Sum.inr Sum.inl).rank` equals
`(A.submatrix Sum.inr Sum.inl).rank`. -/
theorem IsUnit.rank_inv_submatrix_inr_inl_eq
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) F} (hA : IsUnit A) :
    (A⁻¹.submatrix Sum.inr Sum.inl).rank = (A.submatrix Sum.inr Sum.inl).rank := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  let e : m₂ ⊕ m₁ ≃ m₁ ⊕ m₂ := Equiv.sumComm m₂ m₁
  have h1 : A.submatrix id e * A⁻¹.submatrix e id = 1 := by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hdet, submatrix_id_id]
  have h2 : A⁻¹.submatrix e id * A.submatrix id e = 1 := by
    change A⁻¹.submatrix e (Equiv.refl _) * A.submatrix (Equiv.refl _) e = 1
    rw [submatrix_mul_equiv, nonsing_inv_mul A hdet, submatrix_one_equiv]
  have hbal := rank_submatrix_inl_add_card_eq h1 h2
  exact Nat.add_right_cancel hbal

/-- **Upper-right off-diagonal block rank invariance.** For an invertible square block matrix
`A : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) F`, `(A⁻¹.submatrix Sum.inl Sum.inr).rank` equals
`(A.submatrix Sum.inl Sum.inr).rank`. -/
theorem IsUnit.rank_inv_submatrix_inl_inr_eq
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) F} (hA : IsUnit A) :
    (A⁻¹.submatrix Sum.inl Sum.inr).rank = (A.submatrix Sum.inl Sum.inr).rank := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  let e : m₂ ⊕ m₁ ≃ m₁ ⊕ m₂ := Equiv.sumComm m₂ m₁
  have h1 : A.submatrix e id * A⁻¹.submatrix id e = 1 := by
    change A.submatrix e (Equiv.refl _) * A⁻¹.submatrix (Equiv.refl _) e = 1
    rw [submatrix_mul_equiv, mul_nonsing_inv A hdet, submatrix_one_equiv]
  have h2 : A⁻¹.submatrix id e * A.submatrix e id = 1 := by
    rw [submatrix_mul_equiv, nonsing_inv_mul A hdet, submatrix_id_id]
  have hbal := rank_submatrix_inl_add_card_eq h1 h2
  exact Nat.add_right_cancel hbal

/-- **Complementary submatrix nullity equality.** Over a field `F`, for mutually inverse matrices
`A : Matrix m n F` and `B : Matrix n m F` (`A * B = 1`, `B * A = 1`) and decidable predicates
`P : m → Prop` and `Q : n → Prop`, the kernel of `B[Q, P]` and the kernel of `A[¬ P, ¬ Q]` have
equal dimension. -/
theorem finrank_ker_submatrix_compl_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n F} {B : Matrix n m F} (hAB : A * B = 1) (hBA : B * A = 1)
    (P : m → Prop) (Q : n → Prop) [DecidablePred P] [DecidablePred Q] :
    Module.finrank F
      (LinearMap.ker
        (B.submatrix (Subtype.val : {j // Q j} → n) (Subtype.val : {i // P i} → m)).mulVecLin) =
    Module.finrank F
      (LinearMap.ker
        (A.submatrix (Subtype.val : {i // ¬ P i} → m)
          (Subtype.val : {j // ¬ Q j} → n)).mulVecLin) :=
  (kerSubmatrixComplEquiv hAB hBA P Q).finrank_eq

/-- **Complementary submatrix rank identity.** Over a field `F`, for mutually inverse matrices
`A : Matrix m n F` and `B : Matrix n m F` (`A * B = 1`, `B * A = 1`) and decidable predicates
`P : m → Prop` and `Q : n → Prop`,
`B[Q, P].rank + Fintype.card {j // ¬ Q j} = A[¬ P, ¬ Q].rank + Fintype.card {i // P i}`. -/
theorem rank_submatrix_compl_add_card_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n F} {B : Matrix n m F} (hAB : A * B = 1) (hBA : B * A = 1)
    (P : m → Prop) (Q : n → Prop) [DecidablePred P] [DecidablePred Q] :
    (B.submatrix (Subtype.val : {j // Q j} → n) (Subtype.val : {i // P i} → m)).rank +
      Fintype.card {j // ¬ Q j} =
    (A.submatrix (Subtype.val : {i // ¬ P i} → m) (Subtype.val : {j // ¬ Q j} → n)).rank +
      Fintype.card {i // P i} :=
  rank_submatrix_inl_add_card_eq
    (A := A.submatrix (Equiv.sumCompl P) (Equiv.sumCompl Q))
    (B := B.submatrix (Equiv.sumCompl Q) (Equiv.sumCompl P))
    (by rw [submatrix_mul_equiv, hAB, submatrix_one_equiv])
    (by rw [submatrix_mul_equiv, hBA, submatrix_one_equiv])

private lemma submatrix_equiv_inv_eq {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] {A : Matrix m m F} (hA : IsUnit A) (e : m' ≃ m) :
    IsUnit (A.submatrix e e) ∧ (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hmul : A.submatrix e e * A⁻¹.submatrix e e = 1 := by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hdet, submatrix_one_equiv]
  have hmul' : A⁻¹.submatrix e e * A.submatrix e e = 1 := by
    rw [submatrix_mul_equiv, nonsing_inv_mul A hdet, submatrix_one_equiv]
  exact ⟨⟨⟨A.submatrix e e, A⁻¹.submatrix e e, hmul, hmul'⟩, rfl⟩, inv_eq_right_inv hmul⟩

/-- **Off-diagonal complementary submatrix rank invariance (`(¬ P, P)`).** For an invertible
matrix `A : Matrix m m F` and a predicate `P : m → Prop`, `(A⁻¹)[¬ P, P]` and `A[¬ P, P]`
have the same rank. -/
theorem IsUnit.rank_inv_submatrix_compl_eq
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m F} (hA : IsUnit A) (P : m → Prop) :
    (A⁻¹.submatrix (Subtype.val : {i // ¬ P i} → m) (Subtype.val : {i // P i} → m)).rank =
      (A.submatrix (Subtype.val : {i // ¬ P i} → m) (Subtype.val : {i // P i} → m)).rank := by
  classical
  obtain ⟨hAe, hinv⟩ := submatrix_equiv_inv_eq hA (Equiv.sumCompl P)
  have h := IsUnit.rank_inv_submatrix_inr_inl_eq hAe
  rwa [hinv] at h

/-- **Off-diagonal complementary submatrix rank invariance (`(P, ¬ P)`).** For an invertible
matrix `A : Matrix m m F` and a predicate `P : m → Prop`, `(A⁻¹)[P, ¬ P]` and `A[P, ¬ P]`
have the same rank. -/
theorem IsUnit.rank_inv_submatrix_compl_right_eq
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m F} (hA : IsUnit A) (P : m → Prop) :
    (A⁻¹.submatrix (Subtype.val : {i // P i} → m) (Subtype.val : {i // ¬ P i} → m)).rank =
      (A.submatrix (Subtype.val : {i // P i} → m) (Subtype.val : {i // ¬ P i} → m)).rank := by
  classical
  obtain ⟨hAe, hinv⟩ := submatrix_equiv_inv_eq hA (Equiv.sumCompl P)
  have h := IsUnit.rank_inv_submatrix_inl_inr_eq hAe
  rwa [hinv] at h

private def finsetSumCompl {m : Type*} [Fintype m] [DecidableEq m] (S : Finset m) :
    S ⊕ (Sᶜ : Finset m) ≃ m where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : i ∈ S then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr h⟩
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp [hi]
    · simp [Finset.mem_compl.mp hi]
  right_inv i := by
    by_cases h : i ∈ S <;> simp [h]

private def sigmaFinsetSumCompl {V : Type*} {η : V → Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    (Σ j : S, η j.val) ⊕ (Σ i : (Sᶜ : Finset V), η i.val) ≃ Σ i : V, η i where
  toFun := Sum.elim (fun q ↦ ⟨q.1.val, q.2⟩) (fun p ↦ ⟨p.1.val, p.2⟩)
  invFun x :=
    if h : x.1 ∈ S then Sum.inl ⟨⟨x.1, h⟩, x.2⟩
    else Sum.inr ⟨⟨x.1, Finset.mem_compl.mpr h⟩, x.2⟩
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, u⟩ | ⟨⟨i, hi⟩, u⟩
    · simp [hj]
    · simp [Finset.mem_compl.mp hi]
  right_inv x := by
    rcases x with ⟨i, u⟩
    by_cases h : i ∈ S <;> simp [h]

/-- **Complementary `Finset` submatrix nullity equality.** Over a field `F`, for mutually inverse
matrices `A : Matrix m n F` and `B : Matrix n m F` (`A * B = 1`, `B * A = 1`) and `R₀ : Finset m`,
`C₀ : Finset n`, the kernels of `B[C₀, R₀]` and `A[R₀ᶜ, C₀ᶜ]` have equal dimension. -/
theorem finrank_ker_submatrix_finset_compl_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n F} {B : Matrix n m F} (hAB : A * B = 1) (hBA : B * A = 1)
    (R₀ : Finset m) (C₀ : Finset n) :
    Module.finrank F
      (LinearMap.ker (B.submatrix (Subtype.val : C₀ → n) (Subtype.val : R₀ → m)).mulVecLin) =
    Module.finrank F
      (LinearMap.ker
        (A.submatrix (Subtype.val : (R₀ᶜ : Finset m) → m)
          (Subtype.val : (C₀ᶜ : Finset n) → n)).mulVecLin) :=
  finrank_ker_submatrix_inl_eq
    (A := A.submatrix (finsetSumCompl R₀) (finsetSumCompl C₀))
    (B := B.submatrix (finsetSumCompl C₀) (finsetSumCompl R₀))
    (by rw [submatrix_mul_equiv, hAB, submatrix_one_equiv])
    (by rw [submatrix_mul_equiv, hBA, submatrix_one_equiv])

/-- **Complementary `Finset` submatrix rank identity.** Over a field `F`, for mutually inverse
matrices `A : Matrix m n F` and `B : Matrix n m F` (`A * B = 1`, `B * A = 1`) and `R₀ : Finset m`,
`C₀ : Finset n`,
`B[C₀, R₀].rank + (C₀ᶜ).card = A[R₀ᶜ, C₀ᶜ].rank + R₀.card`. -/
theorem rank_submatrix_finset_compl_add_card_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n F} {B : Matrix n m F} (hAB : A * B = 1) (hBA : B * A = 1)
    (R₀ : Finset m) (C₀ : Finset n) :
    (B.submatrix (Subtype.val : C₀ → n) (Subtype.val : R₀ → m)).rank + (C₀ᶜ : Finset n).card =
      (A.submatrix (Subtype.val : (R₀ᶜ : Finset m) → m)
        (Subtype.val : (C₀ᶜ : Finset n) → n)).rank + R₀.card := by
  have h := rank_submatrix_inl_add_card_eq
    (A := A.submatrix (finsetSumCompl R₀) (finsetSumCompl C₀))
    (B := B.submatrix (finsetSumCompl C₀) (finsetSumCompl R₀))
    (by rw [submatrix_mul_equiv, hAB, submatrix_one_equiv])
    (by rw [submatrix_mul_equiv, hBA, submatrix_one_equiv])
  rwa [Fintype.card_coe, Fintype.card_coe] at h

/-- **Off-diagonal `Finset` complementary submatrix rank invariance (`(Sᶜ, S)`).** For an
invertible matrix `A : Matrix m m F` and `S : Finset m`, `(A⁻¹)[Sᶜ, S]` and `A[Sᶜ, S]` have equal
rank. -/
theorem IsUnit.rank_inv_submatrix_finset_compl_eq
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m F} (hA : IsUnit A) (S : Finset m) :
    (A⁻¹.submatrix (Subtype.val : (Sᶜ : Finset m) → m) (Subtype.val : S → m)).rank =
      (A.submatrix (Subtype.val : (Sᶜ : Finset m) → m) (Subtype.val : S → m)).rank := by
  obtain ⟨hAe, hinv⟩ := submatrix_equiv_inv_eq hA (finsetSumCompl S)
  have h := IsUnit.rank_inv_submatrix_inr_inl_eq hAe
  rwa [hinv] at h

/-- **Off-diagonal `Finset` complementary submatrix rank invariance (`(S, Sᶜ)`).** For an
invertible matrix `A : Matrix m m F` and `S : Finset m`, `(A⁻¹)[S, Sᶜ]` and `A[S, Sᶜ]` have equal
rank. -/
theorem IsUnit.rank_inv_submatrix_finset_compl_right_eq
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m F} (hA : IsUnit A) (S : Finset m) :
    (A⁻¹.submatrix (Subtype.val : S → m) (Subtype.val : (Sᶜ : Finset m) → m)).rank =
      (A.submatrix (Subtype.val : S → m) (Subtype.val : (Sᶜ : Finset m) → m)).rank := by
  obtain ⟨hAe, hinv⟩ := submatrix_equiv_inv_eq hA (finsetSumCompl S)
  have h := IsUnit.rank_inv_submatrix_inl_inr_eq hAe
  rwa [hinv] at h

/-- **`Σ`-block off-diagonal complementary submatrix rank invariance (`(Sᶜ, S)`).** For a square
block-partitioned invertible matrix `A : Matrix (Σ i : V, η i) (Σ j : V, η j) F` and any vertex
subset `S : Finset V`, the induced `(Sᶜ, S)` block submatrix of `A⁻¹` has the same rank as that of
`A`. -/
theorem IsUnit.rank_inv_sigmaSubmatrix_compl_eq
    {V : Type*} {η : V → Type*} [Fintype V] [DecidableEq V]
    [∀ i, Fintype (η i)] [∀ i, DecidableEq (η i)]
    {A : Matrix (Σ i : V, η i) (Σ j : V, η j) F} (hA : IsUnit A) (S : Finset V) :
    (A⁻¹.submatrix (fun p : (Σ i : (Sᶜ : Finset V), η i.val) ↦ ⟨p.1.val, p.2⟩)
      (fun q : (Σ j : S, η j.val) ↦ ⟨q.1.val, q.2⟩)).rank =
    (A.submatrix (fun p : (Σ i : (Sᶜ : Finset V), η i.val) ↦ ⟨p.1.val, p.2⟩)
      (fun q : (Σ j : S, η j.val) ↦ ⟨q.1.val, q.2⟩)).rank := by
  obtain ⟨hAe, hinv⟩ := submatrix_equiv_inv_eq hA (sigmaFinsetSumCompl S)
  have h := IsUnit.rank_inv_submatrix_inr_inl_eq hAe
  rwa [hinv] at h

/-- **`Σ`-block off-diagonal complementary submatrix rank invariance (`(S, Sᶜ)`).** For a square
block-partitioned invertible matrix `A : Matrix (Σ i : V, η i) (Σ j : V, η j) F` and any vertex
subset `S : Finset V`, the induced `(S, Sᶜ)` block submatrix of `A⁻¹` has the same rank as that of
`A`. -/
theorem IsUnit.rank_inv_sigmaSubmatrix_compl_right_eq
    {V : Type*} {η : V → Type*} [Fintype V] [DecidableEq V]
    [∀ i, Fintype (η i)] [∀ i, DecidableEq (η i)]
    {A : Matrix (Σ i : V, η i) (Σ j : V, η j) F} (hA : IsUnit A) (S : Finset V) :
    (A⁻¹.submatrix (fun q : (Σ j : S, η j.val) ↦ ⟨q.1.val, q.2⟩)
      (fun p : (Σ i : (Sᶜ : Finset V), η i.val) ↦ ⟨p.1.val, p.2⟩)).rank =
    (A.submatrix (fun q : (Σ j : S, η j.val) ↦ ⟨q.1.val, q.2⟩)
      (fun p : (Σ i : (Sᶜ : Finset V), η i.val) ↦ ⟨p.1.val, p.2⟩)).rank := by
  obtain ⟨hAe, hinv⟩ := submatrix_equiv_inv_eq hA (sigmaFinsetSumCompl S)
  have h := IsUnit.rank_inv_submatrix_inl_inr_eq hAe
  rwa [hinv] at h

end Field

section Witnesses

private def sumSwapRat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
    | _, _ => 0

private def lowerUnitriangularThreeRat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i.val = j.val + 1 then 1 else 0

private def lowerUnitriangularThreeInvRat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i.val = j.val + 1 then -1 else if i.val = j.val + 2 then 1 else 0

private lemma lowerUnitriangularThreeRat_mul_inv :
    lowerUnitriangularThreeRat * lowerUnitriangularThreeInvRat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerUnitriangularThreeRat, lowerUnitriangularThreeInvRat, Matrix.mul_apply,
      Fin.sum_univ_three]

private lemma lowerUnitriangularThreeInvRat_mul :
    lowerUnitriangularThreeInvRat * lowerUnitriangularThreeRat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerUnitriangularThreeRat, lowerUnitriangularThreeInvRat, Matrix.mul_apply,
      Fin.sum_univ_three]

private lemma rank_eq_one_of_ne_zero_col_unique {m n : Type*}
    (huniq : Unique n) {M : Matrix m n ℚ} (hM : M ≠ 0) : M.rank = 1 := by
  let _ : Unique n := huniq
  have hcard : Fintype.card n = 1 := Fintype.card_unique
  have hker := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hcard, Matrix.finrank_range_mulVecLin] at hker
  have hker0 : Module.finrank ℚ (LinearMap.ker M.mulVecLin) = 0 := by
    have hsub : Subsingleton (LinearMap.ker M.mulVecLin) := by
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
      ext j
      rw [huniq.uniq j]
      by_contra hne
      apply hM
      ext i k
      rw [huniq.uniq k]
      have huv : M.mulVecLin (u - v) = 0 := by
        rw [map_sub, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv, sub_zero]
      have hi := congrFun huv i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
        Pi.zero_apply] at hi
      rw [Fintype.sum_eq_single huniq.default (fun x hx ↦ (hx (huniq.uniq x)).elim)] at hi
      exact (mul_eq_zero.mp hi).resolve_right (sub_ne_zero.mpr hne)
    exact Module.finrank_zero_of_subsingleton
  omega

/-- Non-vacuity witness on `(Fin 1 ⊕ Fin 1)` over `ℚ` where `A * B = 1`, `B * A = 1`, and the
isomorphic block kernels `ker B₁₁.mulVecLin` and `ker A₂₂.mulVecLin` are both `1`-dimensional. -/
theorem exists_finrank_ker_submatrix_inl_pos_rat :
    ∃ A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ,
      A * B = 1 ∧ B * A = 1 ∧
      Module.finrank ℚ (LinearMap.ker (B.submatrix Sum.inl Sum.inl).mulVecLin) = 1 ∧
      Module.finrank ℚ (LinearMap.ker (A.submatrix Sum.inr Sum.inr).mulVecLin) = 1 := by
  refine ⟨sumSwapRat, sumSwapRat, ?_, ?_, ?_, ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [sumSwapRat, Matrix.mul_apply, Fintype.sum_sum_type]
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [sumSwapRat, Matrix.mul_apply, Fintype.sum_sum_type]
  · have hzero : sumSwapRat.submatrix Sum.inl Sum.inl = 0 := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hzero, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · have hzero : sumSwapRat.submatrix Sum.inr Sum.inr = 0 := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hzero, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Concrete `3 × 3` witness over `ℚ` showing non-vacuous off-diagonal complementary submatrix
rank preservation (`rank = 1`) even when inversion creates fill-in so `(A⁻¹)[Sᶜ, S] ≠ A[Sᶜ, S]`
and `(A⁻¹)[Sᶜ, S] ≠ -A[Sᶜ, S]`. -/
theorem exists_rank_inv_submatrix_finset_compl_fillin_rat :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (S : Finset (Fin 3)),
      IsUnit A ∧
      A⁻¹.submatrix (Subtype.val : (Sᶜ : Finset (Fin 3)) → Fin 3) (Subtype.val : S → Fin 3) ≠
        A.submatrix (Subtype.val : (Sᶜ : Finset (Fin 3)) → Fin 3) (Subtype.val : S → Fin 3) ∧
      A⁻¹.submatrix (Subtype.val : (Sᶜ : Finset (Fin 3)) → Fin 3) (Subtype.val : S → Fin 3) ≠
        -A.submatrix (Subtype.val : (Sᶜ : Finset (Fin 3)) → Fin 3) (Subtype.val : S → Fin 3) ∧
      (A⁻¹.submatrix (Subtype.val : (Sᶜ : Finset (Fin 3)) → Fin 3)
        (Subtype.val : S → Fin 3)).rank = 1 ∧
      (A.submatrix (Subtype.val : (Sᶜ : Finset (Fin 3)) → Fin 3)
        (Subtype.val : S → Fin 3)).rank = 1 := by
  let S : Finset (Fin 3) := {0}
  have hunit : IsUnit lowerUnitriangularThreeRat :=
    ⟨⟨lowerUnitriangularThreeRat, lowerUnitriangularThreeInvRat,
      lowerUnitriangularThreeRat_mul_inv, lowerUnitriangularThreeInvRat_mul⟩, rfl⟩
  have hinv : lowerUnitriangularThreeRat⁻¹ = lowerUnitriangularThreeInvRat :=
    inv_eq_right_inv lowerUnitriangularThreeRat_mul_inv
  have h2c : (2 : Fin 3) ∈ (Sᶜ : Finset (Fin 3)) := by decide
  have h0S : (0 : Fin 3) ∈ S := Finset.mem_singleton_self 0
  have h1c : (1 : Fin 3) ∈ (Sᶜ : Finset (Fin 3)) := by decide
  have huniq : Unique S :=
    { default := ⟨0, h0S⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx) }
  have hA1 : (lowerUnitriangularThreeRat.submatrix
        (Subtype.val : (Sᶜ : Finset (Fin 3)) → Fin 3) (Subtype.val : S → Fin 3)).rank = 1 := by
    refine rank_eq_one_of_ne_zero_col_unique huniq ?_
    intro h0
    have h10 := congrArg (fun M ↦ M ⟨1, h1c⟩ ⟨0, h0S⟩) h0
    simp [lowerUnitriangularThreeRat] at h10
  refine ⟨lowerUnitriangularThreeRat, S, hunit, ?_, ?_, ?_, hA1⟩
  · intro heq
    have h20 := congrArg (fun M ↦ M ⟨2, h2c⟩ ⟨0, h0S⟩) heq
    rw [hinv] at h20
    simp [lowerUnitriangularThreeInvRat, lowerUnitriangularThreeRat] at h20
  · intro heq
    have h20 := congrArg (fun M ↦ M ⟨2, h2c⟩ ⟨0, h0S⟩) heq
    rw [hinv] at h20
    simp [lowerUnitriangularThreeInvRat, lowerUnitriangularThreeRat] at h20
  · rw [IsUnit.rank_inv_submatrix_finset_compl_eq hunit S, hA1]

/-- Sharpness witness over `ℚ` showing that invertibility cannot be weakened even to mutual
reflexive generalized inverses (`A * B * A = A` and `B * A * B = B`), nor omitted for `A⁻¹`:
there exist singular `2 × 2` matrices `A, B` and `S : Finset (Fin 2)` with `A * B * A = A`,
`B * A * B = B`, `B[Sᶜ, S].rank ≠ A[Sᶜ, S].rank`, and `(A⁻¹)[Sᶜ, S].rank ≠ A[Sᶜ, S].rank`. -/
theorem exists_generalized_inv_rank_submatrix_finset_compl_ne_rat :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℚ) (S : Finset (Fin 2)),
      ¬ IsUnit A ∧ A * B * A = A ∧ B * A * B = B ∧
      (B.submatrix (Subtype.val : (Sᶜ : Finset (Fin 2)) → Fin 2)
        (Subtype.val : S → Fin 2)).rank ≠
        (A.submatrix (Subtype.val : (Sᶜ : Finset (Fin 2)) → Fin 2)
          (Subtype.val : S → Fin 2)).rank ∧
      (A⁻¹.submatrix (Subtype.val : (Sᶜ : Finset (Fin 2)) → Fin 2)
        (Subtype.val : S → Fin 2)).rank ≠
        (A.submatrix (Subtype.val : (Sᶜ : Finset (Fin 2)) → Fin 2)
          (Subtype.val : S → Fin 2)).rank := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let S : Finset (Fin 2) := {1}
  have hdet0 : A.det = 0 := by
    simp [A, Matrix.det_fin_two]
  have hnotUnit : ¬ IsUnit A := by
    rw [isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  have h0c : (0 : Fin 2) ∈ (Sᶜ : Finset (Fin 2)) := by decide
  have h1S : (1 : Fin 2) ∈ S := Finset.mem_singleton_self 1
  have huniq : Unique S :=
    { default := ⟨1, h1S⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx) }
  have hArank :
      (A.submatrix (Subtype.val : (Sᶜ : Finset (Fin 2)) → Fin 2)
        (Subtype.val : S → Fin 2)).rank = 1 := by
    refine rank_eq_one_of_ne_zero_col_unique huniq ?_
    intro h0
    have h01 := congrArg (fun M ↦ M ⟨0, h0c⟩ ⟨1, h1S⟩) h0
    simp [A] at h01
  have hBzero :
      B.submatrix (Subtype.val : (Sᶜ : Finset (Fin 2)) → Fin 2)
        (Subtype.val : S → Fin 2) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by revert i hi; decide
    subst hi0
    simp [B]
  have hAinv0 :
      A⁻¹.submatrix (Subtype.val : (Sᶜ : Finset (Fin 2)) → Fin 2)
        (Subtype.val : S → Fin 2) = 0 := by
    have hAinv : A⁻¹ = 0 := nonsing_inv_apply_not_isUnit A (by rw [hdet0]; exact not_isUnit_zero)
    rw [hAinv]
    rfl
  refine ⟨A, B, S, hnotUnit, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  · rw [hBzero, Matrix.rank_zero, hArank]
    omega
  · rw [hAinv0, Matrix.rank_zero, hArank]
    omega

/-- Sharpness witness over `ℚ` showing that `(C₀ᶜ).card = R₀.card` cannot be omitted when deducing
unweighted equality `(A⁻¹)[C₀, R₀].rank = A[R₀ᶜ, C₀ᶜ].rank` from
`Matrix.rank_submatrix_finset_compl_add_card_eq`. -/
theorem exists_isUnit_rank_inv_submatrix_finset_ne_rat :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (R₀ C₀ : Finset (Fin 3)),
      IsUnit A ∧ (C₀ᶜ : Finset (Fin 3)).card ≠ R₀.card ∧
      (A⁻¹.submatrix (Subtype.val : C₀ → Fin 3) (Subtype.val : R₀ → Fin 3)).rank ≠
        (A.submatrix (Subtype.val : (R₀ᶜ : Finset (Fin 3)) → Fin 3)
          (Subtype.val : (C₀ᶜ : Finset (Fin 3)) → Fin 3)).rank := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := 1
  let R₀ : Finset (Fin 3) := {0, 1}
  refine ⟨A, R₀, R₀, isUnit_one, by decide, ?_⟩
  have hbal := rank_submatrix_finset_compl_add_card_eq
    (A := A) (B := A⁻¹) (by simp [A]) (by simp [A]) R₀ R₀
  have hcardR : R₀.card = 2 := by decide
  have hcardRc : (R₀ᶜ : Finset (Fin 3)).card = 1 := by decide
  omega

end Witnesses

end Matrix
