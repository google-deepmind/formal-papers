module

public import PaperLib.Algebra.Lie.Frobenius.Basic
public import PaperLib.Algebra.Lie.SpecialAffine
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# Semidirect Sums $\mathfrak{sl}_\iota(R) \ltimes (R^\iota)^\kappa$ and Lie Index Bounds

This module constructs the multi-copy special linear semidirect sum Lie algebra
$\mathfrak{sl}_\iota(R) \ltimes (R^\iota)^\kappa$ over an arbitrary commutative ring `R`, finite
matrix index type `ι`, and copy index type `κ`, built directly on `LieAlgebra.SemiDirectSum` and
`LieAlgebra.SpecialLinear.sl`, and develops its trace-dot Kirillov duality, Schur block-step
kernel reduction, Lie algebra index upper bounds, and singular-determinant corank-jump theory.

1. **Semidirect sum carrier and structural API**: `actionHom`, `SpecialLinearSemidirect`, `inl`,
   `inr`, `projSl`, `projVec`, `translationIdeal`, `slSubalgebra`, `quotientTranslationEquiv`,
   `toProdLinearEquiv`, `finrank_eq`, `equivSpecialAffine` ($k = 1$), and
   `lieEquivPiOfSubsingleton` / `index_eq_card_of_unique` ($|\iota| = 1$).
2. **Trace-dot dual equivalence and Kirillov kernel characterization**: `colMatrix`,
   `dualPairing`, `dualEquiv`, `dualEquivCharZero`, and `mem_ker_kirillovForm_dualPairing_iff`.
3. **Schur block-step reduction and Lie algebra index bounds**: `SlRaisKer`,
   `kerKirillovEquivSlRaisKer`, `finrank_slRaisKer_blockStep_sum`, `finrank_slRaisKer_blockStep`,
   `finrank_slRaisKer_base`, `index_le_of_mul_add`, and `index_le_of_rem_one_or_pred`.
4. **Equal-copy index and singular-determinant corank jump ($k = n$)**: `index_self_eq_one` and
   `exists_ne_zero_functionalIndex_ge_self`.

## Main declarations

* `LieAlgebra.SpecialLinearSemidirect`, `LieAlgebra.SpecialLinearSemidirect.actionHom`,
  `LieAlgebra.SpecialLinearSemidirect.inl`, `LieAlgebra.SpecialLinearSemidirect.inr`,
  `LieAlgebra.SpecialLinearSemidirect.projSl`, `LieAlgebra.SpecialLinearSemidirect.projVec`,
  `LieAlgebra.SpecialLinearSemidirect.translationIdeal`,
  `LieAlgebra.SpecialLinearSemidirect.slSubalgebra`,
  `LieAlgebra.SpecialLinearSemidirect.quotientTranslationEquiv`,
  `LieAlgebra.SpecialLinearSemidirect.toProdLinearEquiv`,
  `LieAlgebra.SpecialLinearSemidirect.finrank_eq`,
  `LieAlgebra.SpecialLinearSemidirect.equivSpecialAffine`,
  `LieAlgebra.SpecialLinearSemidirect.lieEquivPiOfSubsingleton`,
  `LieAlgebra.SpecialLinearSemidirect.index_eq_card_of_unique`.
* `LieAlgebra.SpecialLinearSemidirect.colMatrix`,
  `LieAlgebra.SpecialLinearSemidirect.dualPairing`,
  `LieAlgebra.SpecialLinearSemidirect.dualEquiv`,
  `LieAlgebra.SpecialLinearSemidirect.dualEquivCharZero`,
  `LieAlgebra.SpecialLinearSemidirect.mem_ker_kirillovForm_dualPairing_iff`.
* `LieAlgebra.SpecialLinearSemidirect.SlRaisKer`,
  `LieAlgebra.SpecialLinearSemidirect.kerKirillovEquivSlRaisKer`,
  `LieAlgebra.SpecialLinearSemidirect.finrank_slRaisKer_blockStep_sum`,
  `LieAlgebra.SpecialLinearSemidirect.finrank_slRaisKer_blockStep`,
  `LieAlgebra.SpecialLinearSemidirect.finrank_slRaisKer_base`,
  `LieAlgebra.SpecialLinearSemidirect.index_le_of_mul_add`,
  `LieAlgebra.SpecialLinearSemidirect.index_le_of_rem_one_or_pred`.
* `LieAlgebra.SpecialLinearSemidirect.index_self_eq_one`,
  `LieAlgebra.SpecialLinearSemidirect.exists_ne_zero_functionalIndex_ge_self`.

## References

* I. K. Kozlov, *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a
  commutative ideal*, arXiv:2409.04454 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SpecialLinearSemidirect

/-! ### 1. Semidirect Sum Carrier $\mathfrak{sl}_\iota(R) \ltimes (R^\iota)^\kappa$ -/

section Action

private theorem pi_lie_eq_zero {α R : Type*} [CommRing R] (x y : α → R) : ⁅x, y⁆ = 0 := by
  ext a; change x a * y a - y a * x a = 0; ring

private theorem pi2_lie_eq_zero {ι κ R : Type*} [CommRing R] (x y : κ → ι → R) :
    ⁅x, y⁆ = 0 := by
  ext j i; change x j i * y j i - y j i * x j i = 0; ring

variable (ι κ R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Simultaneous left action of `sl ι R` on the abelian `κ`-tuple module `κ → ι → R` by
columnwise matrix-vector multiplication `A ↦ (v ↦ fun j ↦ A.val *ᵥ v j)`. -/
def actionHom :
    SpecialLinear.sl ι R →ₗ⁅R⁆ LieDerivation R (κ → ι → R) (κ → ι → R) where
  toFun A :=
    { toFun := fun v j ↦ A.val *ᵥ v j
      map_add' := fun u v ↦ funext fun j ↦ Matrix.mulVec_add A.val (u j) (v j)
      map_smul' := fun c v ↦ funext fun j ↦ Matrix.mulVec_smul A.val c (v j)
      leibniz' := fun x y ↦ by
        rw [pi2_lie_eq_zero x y, map_zero, pi2_lie_eq_zero, pi2_lie_eq_zero, sub_self] }
  map_add' A B := by ext v j i; exact congrFun (Matrix.add_mulVec A.val B.val (v j)) i
  map_smul' r A := by ext v j i; exact congrFun (Matrix.smul_mulVec r A.val (v j)) i
  map_lie' {A B} := by
    ext v j i; rw [LieDerivation.commutator_apply]
    change ((A.val * B.val - B.val * A.val) *ᵥ v j) i =
      (A.val *ᵥ (B.val *ᵥ v j) - B.val *ᵥ (A.val *ᵥ v j)) i
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

variable {ι κ R} in
/-- Unapplied evaluation of `actionHom` on `v : κ → ι → R`. -/
theorem actionHom_apply (A : SpecialLinear.sl ι R) (v : κ → ι → R) :
    actionHom ι κ R A v = fun j ↦ A.val *ᵥ v j := by rfl

variable {ι κ R} in
/-- Pointwise copy evaluation of `LieAlgebra.SpecialLinearSemidirect.actionHom`. -/
@[simp, grind =]
theorem actionHom_apply_apply (A : SpecialLinear.sl ι R) (v : κ → ι → R) (j : κ) :
    actionHom ι κ R A v j = A.val *ᵥ v j := by rfl

end Action

end SpecialLinearSemidirect

/-- The multi-copy special linear semidirect sum Lie algebra
$\mathfrak{sl}_\iota(R) \ltimes (R^\iota)^\kappa$, realized as Mathlib's external semidirect sum
of the abelian Lie algebra `κ → ι → R` and `LieAlgebra.SpecialLinear.sl ι R` under columnwise
matrix-vector multiplication. -/
abbrev SpecialLinearSemidirect (ι κ R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :=
  LieAlgebra.SemiDirectSum (κ → ι → R) (SpecialLinear.sl ι R)
    (SpecialLinearSemidirect.actionHom ι κ R)

namespace SpecialLinearSemidirect

section Structure

variable (ι κ R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Canonical Lie inclusion of `κ → ι → R` into `SpecialLinearSemidirect ι κ R`. -/
def inl : (κ → ι → R) →ₗ⁅R⁆ SpecialLinearSemidirect ι κ R :=
  SemiDirectSum.inl (actionHom ι κ R)

/-- Canonical Lie inclusion of `sl ι R` into `SpecialLinearSemidirect ι κ R`. -/
def inr : SpecialLinear.sl ι R →ₗ⁅R⁆ SpecialLinearSemidirect ι κ R :=
  SemiDirectSum.inr (actionHom ι κ R)

/-- Canonical Lie projection `SpecialLinearSemidirect ι κ R →ₗ⁅R⁆ sl ι R`. -/
def projSl : SpecialLinearSemidirect ι κ R →ₗ⁅R⁆ SpecialLinear.sl ι R :=
  SemiDirectSum.projr (actionHom ι κ R)

/-- Canonical linear projection `SpecialLinearSemidirect ι κ R →ₗ[R] (κ → ι → R)`. -/
def projVec : SpecialLinearSemidirect ι κ R →ₗ[R] (κ → ι → R) :=
  SemiDirectSum.projl (actionHom ι κ R)

/-- The abelian translation ideal `ker (projSl ι κ R)`. -/
def translationIdeal : LieIdeal R (SpecialLinearSemidirect ι κ R) :=
  (projSl ι κ R).ker

/-- The complementary Levi subalgebra `range (inr ι κ R)`. -/
def slSubalgebra : LieSubalgebra R (SpecialLinearSemidirect ι κ R) :=
  (inr ι κ R).range

/-- Definitional unfolding of `inl`. -/
theorem inl_def : inl ι κ R = SemiDirectSum.inl (actionHom ι κ R) := by rfl

/-- Definitional unfolding of `inr`. -/
theorem inr_def : inr ι κ R = SemiDirectSum.inr (actionHom ι κ R) := by rfl

/-- Definitional unfolding of `projSl`. -/
theorem projSl_def : projSl ι κ R = SemiDirectSum.projr (actionHom ι κ R) := by rfl

/-- Definitional unfolding of `projVec`. -/
theorem projVec_def : projVec ι κ R = SemiDirectSum.projl (actionHom ι κ R) := by rfl

/-- Definitional unfolding of `translationIdeal`. -/
theorem translationIdeal_def : translationIdeal ι κ R = (projSl ι κ R).ker := by rfl

/-- Definitional unfolding of `slSubalgebra`. -/
theorem slSubalgebra_def : slSubalgebra ι κ R = (inr ι κ R).range := by rfl

variable {ι κ R}

@[simp, grind =] theorem inl_left (v : κ → ι → R) : (inl ι κ R v).left = v := by rfl

@[simp, grind =] theorem inl_right (v : κ → ι → R) : (inl ι κ R v).right = 0 := by rfl

@[simp, grind =] theorem inr_left (A : SpecialLinear.sl ι R) : (inr ι κ R A).left = 0 := by rfl

@[simp, grind =] theorem inr_right (A : SpecialLinear.sl ι R) : (inr ι κ R A).right = A := by rfl

@[simp, grind =] theorem projSl_apply (x : SpecialLinearSemidirect ι κ R) :
    projSl ι κ R x = x.right := by rfl

@[simp, grind =] theorem projVec_apply (x : SpecialLinearSemidirect ι κ R) :
    projVec ι κ R x = x.left := by rfl

/-- `inl ι κ R` is injective. -/
theorem inl_injective : Function.Injective (inl ι κ R) :=
  SemiDirectSum.inl_injective (actionHom ι κ R)

/-- `inr ι κ R` is injective. -/
theorem inr_injective : Function.Injective (inr ι κ R) :=
  fun _ _ h ↦ congrArg SemiDirectSum.right h

/-- `projSl ι κ R` is surjective. -/
theorem projSl_surjective : Function.Surjective (projSl ι κ R) :=
  SemiDirectSum.projr_surjective (actionHom ι κ R)

@[simp, grind =]
theorem mem_translationIdeal_iff {x : SpecialLinearSemidirect ι κ R} :
    x ∈ translationIdeal ι κ R ↔ x.right = 0 := by rfl

@[simp, grind =]
theorem mem_slSubalgebra_iff {x : SpecialLinearSemidirect ι κ R} :
    x ∈ slSubalgebra ι κ R ↔ x.left = 0 := by
  refine ⟨by rintro ⟨A, rfl⟩; rfl, fun h ↦ ⟨x.right, ?_⟩⟩
  ext1
  · exact h.symm
  · simp

/-- Decomposition of every element as `inl x.left + inr x.right`. -/
theorem eq_inl_add_inr (x : SpecialLinearSemidirect ι κ R) :
    x = inl ι κ R x.left + inr ι κ R x.right := by
  ext1 <;> simp

/-- Exact Lie bracket formula in `SpecialLinearSemidirect ι κ R`. -/
theorem bracket_eq (x y : SpecialLinearSemidirect ι κ R) :
    ⁅x, y⁆ = ⟨fun j ↦ x.right.val *ᵥ y.left j - y.right.val *ᵥ x.left j,
      ⁅x.right, y.right⁆⟩ := by
  ext1
  · change ⁅x.left, y.left⁆ + actionHom ι κ R x.right y.left -
      actionHom ι κ R y.right x.left = _
    rw [pi2_lie_eq_zero x.left y.left, zero_add]; rfl
  · rfl

/-- Bracket of an element of `sl ι R` with a vector tuple in `κ → ι → R`. -/
theorem lie_inr_inl (A : SpecialLinear.sl ι R) (v : κ → ι → R) :
    ⁅inr ι κ R A, inl ι κ R v⁆ = inl ι κ R (fun j ↦ A.val *ᵥ v j) := by
  rw [bracket_eq]; ext1 <;> simp

/-- Bracket of a vector tuple in `κ → ι → R` with an element of `sl ι R`. -/
theorem lie_inl_inr (v : κ → ι → R) (A : SpecialLinear.sl ι R) :
    ⁅inl ι κ R v, inr ι κ R A⁆ = -inl ι κ R (fun j ↦ A.val *ᵥ v j) := by
  rw [bracket_eq]
  ext1
  · ext j; simp
  · simp

/-- Bracket of two elements of the abelian translation ideal vanishes. -/
theorem lie_inl_inl (u v : κ → ι → R) : ⁅inl ι κ R u, inl ι κ R v⁆ = 0 := by
  rw [bracket_eq]
  ext1
  · ext j; simp
  · simp

/-- Bracket of two elements of `sl ι R` inside `SpecialLinearSemidirect ι κ R`. -/
theorem lie_inr_inr (A B : SpecialLinear.sl ι R) :
    ⁅inr ι κ R A, inr ι κ R B⁆ = inr ι κ R ⁅A, B⁆ :=
  ((inr ι κ R).map_lie A B).symm

/-- `translationIdeal ι κ R` is an abelian Lie ideal. -/
instance instIsLieAbelianTranslationIdeal : IsLieAbelian (translationIdeal ι κ R) where
  trivial x y := by
    apply Subtype.ext
    have hx : x.val.right = 0 := mem_translationIdeal_iff.mp x.property
    have hy : y.val.right = 0 := mem_translationIdeal_iff.mp y.property
    change ⁅x.val, y.val⁆ = 0
    rw [bracket_eq, hx, hy]
    ext1
    · ext j; simp
    · simp

/-- `translationIdeal ι κ R` and `slSubalgebra ι κ R` are complementary submodules. -/
theorem isCompl_translationIdeal_slSubalgebra :
    IsCompl (translationIdeal ι κ R).toSubmodule (slSubalgebra ι κ R).toSubmodule :=
  SemiDirectSum.isCompl_ker_projr_range_inr (actionHom ι κ R)

variable (ι κ R)

/-- Canonical Lie algebra isomorphism
`SpecialLinearSemidirect ι κ R ⧸ translationIdeal ι κ R ≃ₗ⁅R⁆ sl ι R`. -/
noncomputable def quotientTranslationEquiv :
    (SpecialLinearSemidirect ι κ R ⧸ translationIdeal ι κ R) ≃ₗ⁅R⁆ SpecialLinear.sl ι R :=
  LieHom.quotKerEquivOfSurjective (projSl ι κ R) projSl_surjective

@[simp]
theorem quotientTranslationEquiv_mk (x : SpecialLinearSemidirect ι κ R) :
    quotientTranslationEquiv ι κ R
      (LieSubmodule.Quotient.mk (N := translationIdeal ι κ R) x) = x.right :=
  LieHom.quotKerEquivOfSurjective_apply_mk (projSl ι κ R) projSl_surjective x

/-- `SpecialLinearSemidirect ι κ R` is linearly equivalent to `(κ → ι → R) × sl ι R`. -/
def toProdLinearEquiv :
    SpecialLinearSemidirect ι κ R ≃ₗ[R] (κ → ι → R) × SpecialLinear.sl ι R :=
  SemiDirectSum.toProdl (actionHom ι κ R)

/-- Definitional unfolding of `toProdLinearEquiv`. -/
theorem toProdLinearEquiv_def :
    toProdLinearEquiv ι κ R = SemiDirectSum.toProdl (actionHom ι κ R) := by rfl

@[simp, grind =]
theorem toProdLinearEquiv_apply (x : SpecialLinearSemidirect ι κ R) :
    toProdLinearEquiv ι κ R x = (x.left, x.right) := by rfl

@[simp, grind =]
theorem toProdLinearEquiv_symm_apply (p : (κ → ι → R) × SpecialLinear.sl ι R) :
    (toProdLinearEquiv ι κ R).symm p = ⟨p.1, p.2⟩ := by rfl

/-- `SpecialLinearSemidirect ι κ R` is a free `R`-module when `κ` is finite. -/
instance instModuleFree [Finite κ] : Module.Free R (SpecialLinearSemidirect ι κ R) :=
  Module.Free.of_equiv (toProdLinearEquiv ι κ R).symm

/-- `SpecialLinearSemidirect ι κ R` is a finite `R`-module when `κ` is finite. -/
instance instModuleFinite [Finite κ] : Module.Finite R (SpecialLinearSemidirect ι κ R) :=
  Module.Finite.equiv (toProdLinearEquiv ι κ R).symm

/-- Rank formula: over a commutative ring satisfying `StrongRankCondition`,
`finrank R (SpecialLinearSemidirect ι κ R) = card κ * card ι + (card ι ^ 2 - 1)`. -/
theorem finrank_eq [Fintype κ] [StrongRankCondition R] :
    Module.finrank R (SpecialLinearSemidirect ι κ R) =
      Fintype.card κ * Fintype.card ι + (Fintype.card ι ^ 2 - 1) := by
  classical
  rw [(toProdLinearEquiv ι κ R).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype, TauCeti.finrank_sl]
  simp

end Structure

section BoundaryEquivs

/-- Canonical Lie algebra isomorphism between `SpecialLinearSemidirect ι Unit R` and
`SpecialAffine ι R`. -/
def equivSpecialAffine (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    SpecialLinearSemidirect ι Unit R ≃ₗ⁅R⁆ SpecialAffine ι R where
  toFun z := ⟨z.left (), z.right⟩
  invFun w := ⟨fun _ ↦ w.left, w.right⟩
  left_inv _ := by ext1 <;> rfl
  right_inv _ := by ext1 <;> rfl
  map_add' _ _ := by ext1 <;> rfl
  map_smul' _ _ := by ext1 <;> rfl
  map_lie' {_ _} := by rw [bracket_eq, SpecialAffine.bracket_eq]

@[simp, grind =]
theorem equivSpecialAffine_apply_left {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : SpecialLinearSemidirect ι Unit R) :
    (equivSpecialAffine ι R z).left = z.left () := by rfl

@[simp, grind =]
theorem equivSpecialAffine_apply_right {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : SpecialLinearSemidirect ι Unit R) :
    (equivSpecialAffine ι R z).right = z.right := by rfl

private theorem sl_eq_zero_of_subsingleton {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] (A : SpecialLinear.sl ι R) : A = 0 := by
  apply Subtype.ext; ext i j
  cases Subsingleton.elim i j
  have htr : ∑ k : ι, A.val k k = 0 := A.property
  rwa [Finset.sum_eq_single i (fun k _ hki ↦ (hki (Subsingleton.elim k i)).elim)
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at htr

/-- When `ι` has a unique element (e.g. `ι = Fin 1`), `sl ι R` is trivial and
`SpecialLinearSemidirect ι κ R` is isomorphic as a Lie algebra to the abelian algebra `κ → R`. -/
def lieEquivPiOfSubsingleton (ι κ R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] [Unique ι] :
    SpecialLinearSemidirect ι κ R ≃ₗ⁅R⁆ (κ → R) where
  toFun z j := z.left j default
  invFun f := ⟨fun j _ ↦ f j, 0⟩
  left_inv z := by
    ext1
    · ext j i; rw [Unique.eq_default i]
    · exact (sl_eq_zero_of_subsingleton z.right).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by
    rw [pi_lie_eq_zero, bracket_eq, sl_eq_zero_of_subsingleton x.right,
      sl_eq_zero_of_subsingleton y.right]
    ext j; simp

@[simp, grind =]
theorem lieEquivPiOfSubsingleton_apply {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Unique ι] (z : SpecialLinearSemidirect ι κ R) (j : κ) :
    lieEquivPiOfSubsingleton ι κ R z j = z.left j default := by rfl

/-- When `ι` has a unique element, the Lie algebra index of `SpecialLinearSemidirect ι κ K`
equals `Fintype.card κ`. -/
theorem index_eq_card_of_unique {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Unique ι]
    [Fintype κ] :
    LieAlgebra.index K (SpecialLinearSemidirect ι κ K) = Fintype.card κ := by
  have hab : IsLieAbelian (κ → K) := ⟨fun x y ↦ pi_lie_eq_zero x y⟩
  rw [LieAlgebra.index_congr (lieEquivPiOfSubsingleton ι κ K),
    LieAlgebra.index_of_isLieAbelian, Module.finrank_pi]

end BoundaryEquivs

/-! ### 2. Trace-Dot Dual Equivalence and Kirillov Kernel Characterization -/

section DualAndKirillov

/-- Assembles a `κ`-tuple of vectors `v : κ → ι → R` as columns of an `ι × κ` matrix. -/
def colMatrix {ι κ R : Type*} (v : κ → ι → R) : Matrix ι κ R :=
  Matrix.of fun i j ↦ v j i

/-- Definitional unfolding of `colMatrix`. -/
theorem colMatrix_def {ι κ R : Type*} (v : κ → ι → R) :
    colMatrix v = Matrix.of fun i j ↦ v j i := by rfl

@[simp, grind =]
theorem colMatrix_apply {ι κ R : Type*} (v : κ → ι → R) (i : ι) (j : κ) :
    colMatrix v i j = v j i := by rfl

@[simp] theorem colMatrix_zero {ι κ R : Type*} [Zero R] : colMatrix (0 : κ → ι → R) = 0 := by
  ext i j; rfl

@[simp] theorem colMatrix_add {ι κ R : Type*} [Add R] (u v : κ → ι → R) :
    colMatrix (u + v) = colMatrix u + colMatrix v := by ext i j; rfl

@[simp] theorem colMatrix_sub {ι κ R : Type*} [Sub R] (u v : κ → ι → R) :
    colMatrix (u - v) = colMatrix u - colMatrix v := by ext i j; rfl

@[simp] theorem colMatrix_smul {ι κ R : Type*} [SMul R R] (c : R) (v : κ → ι → R) :
    colMatrix (c • v) = c • colMatrix v := by ext i j; rfl

private theorem colMatrix_mulVec {ι κ R : Type*} [CommRing R] [Fintype ι]
    (A : Matrix ι ι R) (v : κ → ι → R) :
    colMatrix (fun j ↦ A *ᵥ v j) = A * colMatrix v := by
  ext i j; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

private theorem sum_dotProduct_eq_trace_colMatrix {ι κ R : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] (l v : κ → ι → R) :
    (∑ j : κ, dotProduct (l j) (v j)) = ((colMatrix l)ᵀ * colMatrix v).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct]

/-- Trace-dot linear functional `dualPairing Y l` on `SpecialLinearSemidirect ι κ R`, sending
`z` to `(Y.val * z.right.val).trace + ∑ j, dotProduct (l j) (z.left j)`. -/
def dualPairing {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Y : SpecialLinear.sl ι R) (l : κ → ι → R) :
    Module.Dual R (SpecialLinearSemidirect ι κ R) where
  toFun z := (Y.val * z.right.val).trace + ∑ j : κ, dotProduct (l j) (z.left j)
  map_add' x y := by
    change (Y.val * (x.right.val + y.right.val)).trace +
        (∑ j : κ, dotProduct (l j) (x.left j + y.left j)) = _
    simp only [Matrix.mul_add, Matrix.trace_add, dotProduct_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    change (Y.val * (c • x.right.val)).trace +
        (∑ j : κ, dotProduct (l j) (c • x.left j)) = _
    simp only [Matrix.mul_smul, Matrix.trace_smul, dotProduct_smul, RingHom.id_apply,
      smul_eq_mul, ← Finset.mul_sum, mul_add]

@[simp, grind =]
theorem dualPairing_apply {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Y : SpecialLinear.sl ι R) (l : κ → ι → R) (z : SpecialLinearSemidirect ι κ R) :
    dualPairing Y l z = (Y.val * z.right.val).trace + ∑ j : κ, dotProduct (l j) (z.left j) := by
  rfl

@[simp]
theorem dualPairing_zero {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] :
    dualPairing (0 : SpecialLinear.sl ι R) (0 : κ → ι → R) = 0 := by
  ext z; simp

@[simp]
theorem dualPairing_add {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Y₁ Y₂ : SpecialLinear.sl ι R) (l₁ l₂ : κ → ι → R) :
    dualPairing (Y₁ + Y₂) (l₁ + l₂) = dualPairing Y₁ l₁ + dualPairing Y₂ l₂ := by
  ext z
  simp only [dualPairing_apply, LinearMap.add_apply, AddMemClass.coe_add, Matrix.add_mul,
    Matrix.trace_add, Pi.add_apply, add_dotProduct, Finset.sum_add_distrib]
  abel

@[simp]
theorem dualPairing_smul {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (c : R) (Y : SpecialLinear.sl ι R) (l : κ → ι → R) :
    dualPairing (c • Y) (c • l) = c • dualPairing Y l := by
  ext z
  simp only [dualPairing_apply, LinearMap.smul_apply, SetLike.val_smul, Matrix.smul_mul,
    Matrix.trace_smul, Pi.smul_apply, smul_dotProduct, smul_eq_mul, ← Finset.mul_sum, mul_add]

/-- Bundled `R`-linear map `(Y, l) ↦ dualPairing Y l`. -/
def dualPairingLinear (ι κ R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] :
    (SpecialLinear.sl ι R × (κ → ι → R)) →ₗ[R]
      Module.Dual R (SpecialLinearSemidirect ι κ R) where
  toFun p := dualPairing p.1 p.2
  map_add' p q := dualPairing_add p.1 q.1 p.2 q.2
  map_smul' c p := dualPairing_smul c p.1 p.2

@[simp, grind =]
theorem dualPairingLinear_apply {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (p : SpecialLinear.sl ι R × (κ → ι → R)) :
    dualPairingLinear ι κ R p = dualPairing p.1 p.2 := by rfl

private theorem trace_mul_single_one {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (i j : ι) :
    (M * Matrix.single i j (1 : R)).trace = M j i := by
  rw [Matrix.trace, Finset.sum_eq_single j]
  · simp [Matrix.diag, Matrix.mul_apply, Matrix.single]
  · intro _ _ hk; simp [Matrix.diag, Matrix.mul_apply, Matrix.single, hk.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem eq_smul_one_of_forall_trace_mul_sl_eq_zero {ι R : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι R}
    (hM : ∀ B : SpecialLinear.sl ι R, (M * B.val).trace = 0) :
    ∃ c : R, M = c • (1 : Matrix ι ι R) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨M i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag := hM (SpecialLinear.singleSubSingle i i₀ (1 : R))
    rw [SpecialLinear.val_singleSubSingle, Matrix.mul_sub, Matrix.trace_sub,
      trace_mul_single_one, trace_mul_single_one, sub_eq_zero] at hdiag
    simp [hdiag]
  · have hoff := hM (SpecialLinear.single j i (Ne.symm hij) (1 : R))
    rw [SpecialLinear.val_single, trace_mul_single_one] at hoff
    simp [hij, hoff]

/-- Pointwise cyclic-trace formula for `(dualPairing Y l).kirillovForm` over any commutative
ring. -/
theorem kirillovForm_dualPairing_apply {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (Y : SpecialLinear.sl ι R) (l : κ → ι → R)
    (x y : SpecialLinearSemidirect ι κ R) :
    (dualPairing Y l).kirillovForm x y =
      ((Y.val * x.right.val - x.right.val * Y.val -
          colMatrix x.left * (colMatrix l)ᵀ) * y.right.val).trace +
        (((colMatrix l)ᵀ * x.right.val) * colMatrix y.left).trace := by
  rw [Module.Dual.kirillovForm_apply, dualPairing_apply, sum_dotProduct_eq_trace_colMatrix,
    bracket_eq]
  change (Y.val * (x.right.val * y.right.val - y.right.val * x.right.val)).trace +
      ((colMatrix l)ᵀ * colMatrix ((fun j ↦ x.right.val *ᵥ y.left j) -
        (fun j ↦ y.right.val *ᵥ x.left j))).trace = _
  rw [colMatrix_sub, colMatrix_mulVec, colMatrix_mulVec]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have h1 : (Y.val * (x.right.val * y.right.val)).trace =
      ((Y.val * x.right.val) * y.right.val).trace := by rw [Matrix.mul_assoc]
  have h2 : (Y.val * (y.right.val * x.right.val)).trace =
      ((x.right.val * Y.val) * y.right.val).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Y.val * y.right.val) x.right.val,
      Matrix.mul_assoc]
  have h3 : ((colMatrix l)ᵀ * (x.right.val * colMatrix y.left)).trace =
      (((colMatrix l)ᵀ * x.right.val) * colMatrix y.left).trace := by rw [Matrix.mul_assoc]
  have h4 : ((colMatrix l)ᵀ * (y.right.val * colMatrix x.left)).trace =
      ((colMatrix x.left * (colMatrix l)ᵀ) * y.right.val).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((colMatrix l)ᵀ * y.right.val)
      (colMatrix x.left), Matrix.mul_assoc]
  rw [h1, h2, h3, h4]; abel

/-- Over a field `K` in which `(Fintype.card ι : K) ≠ 0`, `dualPairing` induces a `K`-linear
isomorphism `(sl ι K × (κ → ι → K)) ≃ₗ[K] Dual K (SpecialLinearSemidirect ι κ K)`. -/
noncomputable def dualEquiv {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hcard : (Fintype.card ι : K) ≠ 0) :
    (SpecialLinear.sl ι K × (κ → ι → K)) ≃ₗ[K]
      Module.Dual K (SpecialLinearSemidirect ι κ K) := by
  classical
  have hinj : Function.Injective (dualPairingLinear ι κ K) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨Y, l⟩ hker
    rw [LinearMap.mem_ker, dualPairingLinear_apply] at hker
    have hl : l = 0 := by
      ext j₀ i₀
      have hz := LinearMap.congr_fun hker
        (inl ι κ K (fun j i ↦ if j = j₀ ∧ i = i₀ then 1 else 0))
      simp only [dualPairing_apply, inl_right, ZeroMemClass.coe_zero, Matrix.mul_zero,
        Matrix.trace_zero, zero_add, inl_left, LinearMap.zero_apply, dotProduct] at hz
      rw [Finset.sum_eq_single j₀] at hz
      · rw [Finset.sum_eq_single i₀] at hz
        · simpa using hz
        · intro i _ hi; simp [hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      · intro j _ hj; exact Finset.sum_eq_zero fun i _ ↦ by simp [hj]
      · intro hj; exact (hj (Finset.mem_univ j₀)).elim
    have hne : Nonempty ι :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h0 ↦ hcard (by simp [h0]))
    have hY_tr : ∀ B : SpecialLinear.sl ι K, (Y.val * B.val).trace = 0 := fun B ↦ by
      simpa [dualPairing_apply, dotProduct] using LinearMap.congr_fun hker (inr ι κ K B)
    obtain ⟨c, hc⟩ := eq_smul_one_of_forall_trace_mul_sl_eq_zero hY_tr
    have htr : Y.val.trace = 0 := Y.property
    rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_eq_zero] at htr
    have hc0 : c = 0 := htr.resolve_right hcard
    exact Prod.ext (Subtype.ext (by rw [hc, hc0, zero_smul]; rfl)) hl
  have hfin : Module.finrank K (SpecialLinear.sl ι K × (κ → ι → K)) =
      Module.finrank K (Module.Dual K (SpecialLinearSemidirect ι κ K)) := by
    rw [Subspace.dual_finrank_eq, finrank_eq, Module.finrank_prod,
      TauCeti.finrank_sl, Module.finrank_pi_fintype]
    simp [Nat.add_comm]
  exact LinearEquiv.ofBijective (dualPairingLinear ι κ K)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

@[simp, grind =]
theorem dualEquiv_apply {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hcard : (Fintype.card ι : K) ≠ 0) (p : SpecialLinear.sl ι K × (κ → ι → K)) :
    dualEquiv hcard p = dualPairing p.1 p.2 := by rfl

/-- Characteristic-zero convenience wrapper for `dualEquiv` when `ι` is nonempty. -/
noncomputable def dualEquivCharZero (ι κ K : Type*) [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype κ] :
    (SpecialLinear.sl ι K × (κ → ι → K)) ≃ₗ[K]
      Module.Dual K (SpecialLinearSemidirect ι κ K) :=
  dualEquiv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

@[simp, grind =]
theorem dualEquivCharZero_apply {ι κ K : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype κ] (p : SpecialLinear.sl ι K × (κ → ι → K)) :
    dualEquivCharZero ι κ K p = dualPairing p.1 p.2 := by rfl

/-- **Kirillov kernel characterization**: over a field `K` with `(Fintype.card ι : K) ≠ 0`, an
element `z` lies in the kernel of `(dualPairing Y l).kirillovForm` if and only if
`(colMatrix l)ᵀ * z.right.val = 0` and `Y.val * z.right.val - z.right.val * Y.val -
colMatrix z.left * (colMatrix l)ᵀ` is a scalar multiple of the identity matrix. -/
theorem mem_ker_kirillovForm_dualPairing_iff {ι κ K : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [Fintype κ] (hcard : (Fintype.card ι : K) ≠ 0)
    (Y : SpecialLinear.sl ι K) (l : κ → ι → K) (z : SpecialLinearSemidirect ι κ K) :
    z ∈ LinearMap.ker (dualPairing Y l).kirillovForm ↔
      (colMatrix l)ᵀ * z.right.val = 0 ∧
        ∃ c : K, Y.val * z.right.val - z.right.val * Y.val -
          colMatrix z.left * (colMatrix l)ᵀ = c • (1 : Matrix ι ι K) := by
  classical
  have hne : Nonempty ι :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h0 ↦ hcard (by simp [h0]))
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun hz ↦ ⟨?_, ?_⟩, fun ⟨hW, c, hc⟩ y ↦ ?_⟩
  · ext j₀ i₀
    have hy := hz (inl ι κ K (fun j i ↦ if j = j₀ ∧ i = i₀ then 1 else 0))
    rw [kirillovForm_dualPairing_apply, inl_right, ZeroMemClass.coe_zero, Matrix.mul_zero,
      Matrix.trace_zero, zero_add, inl_left, LinearMap.zero_apply] at hy
    have hcol : colMatrix (fun j i ↦ if j = j₀ ∧ i = i₀ then (1 : K) else 0) =
        Matrix.single i₀ j₀ 1 := by ext i j; simp [Matrix.single, and_comm, eq_comm]
    rw [hcol, Matrix.trace, Finset.sum_eq_single j₀] at hy
    · simpa [Matrix.diag, Matrix.mul_apply, Matrix.single] using hy
    · intro j _ hj; simp [Matrix.diag, Matrix.mul_apply, Matrix.single, hj.symm]
    · intro hj; exact (hj (Finset.mem_univ j₀)).elim
  · apply eq_smul_one_of_forall_trace_mul_sl_eq_zero
    intro B
    have hy := hz (inr ι κ K B)
    rw [kirillovForm_dualPairing_apply] at hy
    simpa using hy
  · have hy_tr : y.right.val.trace = 0 := y.right.property
    rw [kirillovForm_dualPairing_apply, LinearMap.zero_apply, hW, Matrix.zero_mul,
      Matrix.trace_zero, add_zero, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      hy_tr, smul_zero]

end DualAndKirillov

/-! ### 3. Schur Block-Step Reduction and Lie Algebra Index Upper Bounds -/

section SchurReductionAndIndex

/-- Concrete matrix-covector coadjoint kernel submodule `SlRaisKer K W X`, consisting of pairs
`(V, A) : Matrix ι κ K × Matrix ι ι K` with `A.trace = 0`, `W * A = 0`, and
`(card ι : K) • (X * A - A * X - V * W) = -(V * W).trace • 1`. -/
def SlRaisKer (K : Type*) [CommRing K] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (W : Matrix κ ι K) (X : Matrix ι ι K) :
    Submodule K (Matrix ι κ K × Matrix ι ι K) where
  carrier := {p | p.2.trace = 0 ∧ W * p.2 = 0 ∧
    (Fintype.card ι : K) • (X * p.2 - p.2 * X - p.1 * W) =
      -(p.1 * W).trace • (1 : Matrix ι ι K)}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    rcases hp with ⟨hp1, hp2, hp3⟩; rcases hq with ⟨hq1, hq2, hq3⟩
    refine ⟨by simp [hp1, hq1], by simp [Matrix.mul_add, hp2, hq2], ?_⟩
    have hlhs : X * (p.2 + q.2) - (p.2 + q.2) * X - (p.1 + q.1) * W =
        (X * p.2 - p.2 * X - p.1 * W) + (X * q.2 - q.2 * X - q.1 * W) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    have hrhs : -((p.1 + q.1) * W).trace = -(p.1 * W).trace + -(q.1 * W).trace := by
      rw [Matrix.add_mul, Matrix.trace_add]; ring
    change (Fintype.card ι : K) • (X * (p.2 + q.2) - (p.2 + q.2) * X - (p.1 + q.1) * W) =
      -((p.1 + q.1) * W).trace • (1 : Matrix ι ι K)
    rw [hlhs, smul_add, hp3, hq3, hrhs, add_smul]
  smul_mem' c {p} hp := by
    rcases hp with ⟨hp1, hp2, hp3⟩
    refine ⟨by simp [hp1], by simp [Matrix.mul_smul, hp2], ?_⟩
    have hlhs : X * (c • p.2) - (c • p.2) * X - (c • p.1) * W =
        c • (X * p.2 - p.2 * X - p.1 * W) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    change (Fintype.card ι : K) • (X * (c • p.2) - (c • p.2) * X - (c • p.1) * W) =
      -((c • p.1) * W).trace • (1 : Matrix ι ι K)
    rw [hlhs, smul_comm (Fintype.card ι : K) c, hp3, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, neg_mul_eq_mul_neg, ← smul_smul]

@[simp, grind =]
theorem mem_slRaisKer_iff {K : Type*} [CommRing K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {W : Matrix κ ι K} {X : Matrix ι ι K} {p : Matrix ι κ K × Matrix ι ι K} :
    p ∈ SlRaisKer K W X ↔
      p.2.trace = 0 ∧ W * p.2 = 0 ∧
        (Fintype.card ι : K) • (X * p.2 - p.2 * X - p.1 * W) =
          -(p.1 * W).trace • (1 : Matrix ι ι K) := by rfl

/-- Scalar-multiple characterization of `SlRaisKer` over a field when `(card ι : K) ≠ 0`. -/
theorem mem_slRaisKer_iff_exists_smul_one {K : Type*} [Field K] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (hcard : (Fintype.card ι : K) ≠ 0)
    {W : Matrix κ ι K} {X : Matrix ι ι K} {p : Matrix ι κ K × Matrix ι ι K} :
    p ∈ SlRaisKer K W X ↔
      p.2.trace = 0 ∧ W * p.2 = 0 ∧
        ∃ c : K, X * p.2 - p.2 * X - p.1 * W = c • (1 : Matrix ι ι K) := by
  rw [mem_slRaisKer_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · refine ⟨-(p.1 * W).trace / (Fintype.card ι : K), ?_⟩
    have h' := congrArg ((Fintype.card ι : K)⁻¹ • ·) h
    rw [smul_smul, inv_mul_cancel₀ hcard, one_smul, smul_smul] at h'
    rwa [div_eq_inv_mul]
  · have htr := congrArg Matrix.trace hc
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm X p.2, sub_self, zero_sub,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
    rw [hc, smul_smul, mul_comm, ← htr]

private theorem mem_slRaisKer_submatrix {K : Type*} [CommRing K] {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [Fintype κ]
    {W : Matrix κ ι₁ K} {X : Matrix ι₁ ι₁ K} (e : ι₂ ≃ ι₁)
    {p : Matrix ι₁ κ K × Matrix ι₁ ι₁ K} (hp : p ∈ SlRaisKer K W X) :
    (p.1.submatrix e id, p.2.submatrix e e) ∈
      SlRaisKer K (W.submatrix id e) (X.submatrix e e) := by
  rw [mem_slRaisKer_iff] at hp ⊢
  rcases hp with ⟨htr, hW, hX⟩
  have hcard : Fintype.card ι₂ = Fintype.card ι₁ := Fintype.card_congr e
  refine ⟨?_, ?_, ?_⟩
  · rw [← htr, Matrix.trace, Matrix.trace]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · ext j i
    have h0 := congrFun (congrFun hW j) (e i)
    rw [Matrix.mul_apply, Matrix.zero_apply] at h0 ⊢
    rw [← h0]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · have htr_vw : (p.1.submatrix e id * W.submatrix id e).trace = (p.1 * W).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    ext i m
    have h0 := congrFun (congrFun hX (e i)) (e m)
    have hmul1 : (X.submatrix e e * p.2.submatrix e e) i m = (X * p.2) (e i) (e m) := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hmul2 : (p.2.submatrix e e * X.submatrix e e) i m = (p.2 * X) (e i) (e m) := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hone : (1 : Matrix ι₂ ι₂ K) i m = (1 : Matrix ι₁ ι₁ K) (e i) (e m) := by
      simp [Matrix.one_apply, e.injective.eq_iff]
    simp only [hcard, Matrix.smul_apply, Matrix.sub_apply, hmul1, hmul2, htr_vw, hone,
      Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h0 ⊢
    exact h0

/-- Reindexing `ι` along `e : ι₁ ≃ ι₂` induces a linear equivalence on `SlRaisKer`. -/
def slRaisKerReindexEquiv {K : Type*} [CommRing K] {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [Fintype κ] (W : Matrix κ ι₁ K) (X : Matrix ι₁ ι₁ K)
    (e : ι₁ ≃ ι₂) :
    SlRaisKer K (W.submatrix id e.symm) (X.submatrix e.symm e.symm) ≃ₗ[K] SlRaisKer K W X where
  toFun p := ⟨(p.val.1.submatrix e id, p.val.2.submatrix e e), by
    have h := mem_slRaisKer_submatrix e p.property
    simpa [Matrix.submatrix_submatrix] using h⟩
  invFun q := ⟨(q.val.1.submatrix e.symm id, q.val.2.submatrix e.symm e.symm),
    mem_slRaisKer_submatrix e.symm q.property⟩
  left_inv _ := by apply Subtype.ext; refine Prod.ext ?_ ?_ <;> ext i j <;> simp
  right_inv _ := by apply Subtype.ext; refine Prod.ext ?_ ?_ <;> ext i j <;> simp
  map_add' _ _ := by apply Subtype.ext; refine Prod.ext ?_ ?_ <;> ext i j <;> simp
  map_smul' _ _ := by apply Subtype.ext; refine Prod.ext ?_ ?_ <;> ext i j <;> simp

/-- Traceless shift `X - (X.trace / card ι) • 1 ∈ sl ι K` of a square matrix `X`. -/
noncomputable def tracelessShift {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (hcard : (Fintype.card ι : K) ≠ 0) (X : Matrix ι ι K) : SpecialLinear.sl ι K :=
  ⟨X - (X.trace / (Fintype.card ι : K)) • (1 : Matrix ι ι K), by
    change (X - (X.trace / (Fintype.card ι : K)) • (1 : Matrix ι ι K)).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ hcard, sub_self]⟩

@[simp, grind =]
theorem val_tracelessShift {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (hcard : (Fintype.card ι : K) ≠ 0) (X : Matrix ι ι K) :
    (tracelessShift hcard X).val = X - (X.trace / (Fintype.card ι : K)) • 1 := by rfl

/-- Row covectors `fun j i ↦ W j i` of `W : Matrix κ ι R`, satisfying `(colMatrix ...)ᵀ = W`. -/
def rowCovectors {ι κ R : Type*} (W : Matrix κ ι R) : κ → ι → R :=
  fun j i ↦ W j i

@[simp, grind =]
theorem rowCovectors_apply {ι κ R : Type*} (W : Matrix κ ι R) (j : κ) (i : ι) :
    rowCovectors W j i = W j i := by rfl

@[simp]
theorem transpose_colMatrix_rowCovectors {ι κ R : Type*} (W : Matrix κ ι R) :
    (colMatrix (rowCovectors W))ᵀ = W := by
  ext j i; simp

/-- Over a field `K` with `(card ι : K) ≠ 0`, `ker (dualPairing (tracelessShift hcard X)
(rowCovectors W)).kirillovForm` is linearly equivalent to `SlRaisKer K W X`. -/
noncomputable def kerKirillovEquivSlRaisKer {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hcard : (Fintype.card ι : K) ≠ 0) (W : Matrix κ ι K) (X : Matrix ι ι K) :
    LinearMap.ker (dualPairing (tracelessShift hcard X) (rowCovectors W)).kirillovForm ≃ₗ[K]
      SlRaisKer K W X where
  toFun z := ⟨(colMatrix z.val.left, z.val.right.val), by
    rw [mem_slRaisKer_iff_exists_smul_one hcard]
    have hz := (mem_ker_kirillovForm_dualPairing_iff hcard
      (tracelessShift hcard X) (rowCovectors W) z.val).mp z.property
    rw [transpose_colMatrix_rowCovectors] at hz
    obtain ⟨c, hc⟩ := hz.2
    have hcomm : (tracelessShift hcard X).val * z.val.right.val -
        z.val.right.val * (tracelessShift hcard X).val =
        X * z.val.right.val - z.val.right.val * X := by
      rw [val_tracelessShift, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]; abel
    exact ⟨z.val.right.property, hz.1, c, hcomm ▸ hc⟩⟩
  invFun p := ⟨⟨fun j i ↦ p.val.1 i j, ⟨p.val.2, p.property.1⟩⟩, by
    rw [mem_ker_kirillovForm_dualPairing_iff hcard, transpose_colMatrix_rowCovectors]
    have hp := (mem_slRaisKer_iff_exists_smul_one hcard).mp p.property
    obtain ⟨c, hc⟩ := hp.2.2
    have hcol : colMatrix (fun j i ↦ p.val.1 i j) = p.val.1 := by ext i j; simp
    have hcomm : (tracelessShift hcard X).val * p.val.2 - p.val.2 * (tracelessShift hcard X).val =
        X * p.val.2 - p.val.2 * X := by
      rw [val_tracelessShift, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]; abel
    exact ⟨hp.2.1, c, by rw [hcol, hcomm]; exact hc⟩⟩
  left_inv _ := by apply Subtype.ext; ext1 <;> rfl
  right_inv _ := by apply Subtype.ext; refine Prod.ext (by ext i j; simp) rfl
  map_add' _ _ := by apply Subtype.ext; refine Prod.ext (by ext i j; simp) rfl
  map_smul' _ _ := by apply Subtype.ext; refine Prod.ext (by ext i j; simp) rfl

/-- `functionalIndex` of `dualPairing (tracelessShift hcard X) (rowCovectors W)` equals
`finrank K (SlRaisKer K W X)`. -/
theorem functionalIndex_dualPairing_eq_finrank_slRaisKer {ι κ K : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [Fintype κ] (hcard : (Fintype.card ι : K) ≠ 0)
    (W : Matrix κ ι K) (X : Matrix ι ι K) :
    LieAlgebra.functionalIndex (dualPairing (tracelessShift hcard X) (rowCovectors W)) =
      Module.finrank K (SlRaisKer K W X) :=
  (kerKirillovEquivSlRaisKer hcard W X).finrank_eq

/-- Upper bound on `LieAlgebra.index` from any matrix pair `(W, X)` via `SlRaisKer`. -/
theorem index_le_finrank_slRaisKer {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hcard : (Fintype.card ι : K) ≠ 0) (W : Matrix κ ι K) (X : Matrix ι ι K) :
    LieAlgebra.index K (SpecialLinearSemidirect ι κ K) ≤
      Module.finrank K (SlRaisKer K W X) :=
  (LieAlgebra.index_le_functionalIndex _).trans_eq
    (functionalIndex_dualPairing_eq_finrank_slRaisKer hcard W X)

/-- Canonical block row projection matrix `[I_k | 0]` on `Fin k × (Fin k ⊕ Fin m)`. -/
def blockProj (K : Type*) [CommRing K] (k m : ℕ) : Matrix (Fin k) (Fin k ⊕ Fin m) K :=
  Matrix.of fun i idx ↦ Sum.casesOn idx (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0)

@[simp]
theorem blockProj_inl (K : Type*) [CommRing K] (k m : ℕ) (i j : Fin k) :
    blockProj K k m i (Sum.inl j) = if i = j then 1 else 0 := by rfl

@[simp]
theorem blockProj_inr (K : Type*) [CommRing K] (k m : ℕ) (i : Fin k) (j : Fin m) :
    blockProj K k m i (Sum.inr j) = 0 := by rfl

private theorem mul_blockProj_apply {K : Type*} [CommRing K] {k m : ℕ}
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) K) (idx l : Fin k ⊕ Fin m) :
    (V * blockProj K k m) idx l = Sum.casesOn l (fun j ↦ V idx j) (fun _ ↦ 0) := by
  cases l <;> simp [Matrix.mul_apply]

private theorem blockProj_mul_fromBlocks {K : Type*} [CommRing K] {k m : ℕ}
    (A₁₁ : Matrix (Fin k) (Fin k) K) (A₁₂ : Matrix (Fin k) (Fin m) K)
    (A₂₁ : Matrix (Fin m) (Fin k) K) (A₂₂ : Matrix (Fin m) (Fin m) K)
    (i : Fin k) (l : Fin k ⊕ Fin m) :
    (blockProj K k m * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) i l =
      Sum.casesOn l (fun j ↦ A₁₁ i j) (fun j ↦ A₁₂ i j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; cases l <;> simp

private theorem trace_fromBlocks_eq {K : Type*} [CommRing K] {k m : ℕ}
    (A₁₁ : Matrix (Fin k) (Fin k) K) (A₁₂ : Matrix (Fin k) (Fin m) K)
    (A₂₁ : Matrix (Fin m) (Fin k) K) (A₂₂ : Matrix (Fin m) (Fin m) K) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).trace = A₁₁.trace + A₂₂.trace := by
  simp [Matrix.trace, Matrix.diag]

/-- **Schur block-step linear equivalence** on `Fin k ⊕ Fin m`: when `(m : K) ≠ 0` and
`((k + m : ℕ) : K) ≠ 0`, `SlRaisKer K (blockProj K k m) (fromBlocks 0 W' 0 X')` is linearly
equivalent to `SlRaisKer K W' X'` via `(V, A) ↦ (A₂₁, A₂₂)`. -/
noncomputable def slRaisKerBlockStepEquiv {K : Type*} [Field K] {k m : ℕ}
    (hm : (m : K) ≠ 0) (hkm : ((k + m : ℕ) : K) ≠ 0)
    (W' : Matrix (Fin k) (Fin m) K) (X' : Matrix (Fin m) (Fin m) K) :
    SlRaisKer K (blockProj K k m) (Matrix.fromBlocks 0 W' 0 X') ≃ₗ[K] SlRaisKer K W' X' :=
  let X : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) K := Matrix.fromBlocks 0 W' 0 X'
  { toFun := fun p ↦ ⟨(p.val.2.toBlocks₂₁, p.val.2.toBlocks₂₂), by
      have hcard_sum : (Fintype.card (Fin k ⊕ Fin m) : K) ≠ 0 := by simpa using hkm
      have hcard_m : (Fintype.card (Fin m) : K) ≠ 0 := by simpa using hm
      rw [mem_slRaisKer_iff_exists_smul_one hcard_m]
      rcases (mem_slRaisKer_iff_exists_smul_one hcard_sum).mp p.property with ⟨htr, hW, c, hc⟩
      set A := p.val.2
      have hAeq : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks A).symm
      have h11 : A.toBlocks₁₁ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inl j)
        rwa [hAeq, blockProj_mul_fromBlocks] at hw
      have h12 : A.toBlocks₁₂ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inr j)
        rwa [hAeq, blockProj_mul_fromBlocks] at hw
      have hA : A = Matrix.fromBlocks 0 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
        conv_lhs => rw [hAeq, h11, h12]
      have htr22 : A.toBlocks₂₂.trace = 0 := by
        have ht : A.trace = (0 : Matrix (Fin k) (Fin k) K).trace + A.toBlocks₂₂.trace := by
          conv_lhs => rw [hA]
          exact trace_fromBlocks_eq 0 0 A.toBlocks₂₁ A.toBlocks₂₂
        rw [htr, Matrix.trace_zero, zero_add] at ht
        exact ht.symm
      have hp1 : X * A = Matrix.fromBlocks (W' * A.toBlocks₂₁) (W' * A.toBlocks₂₂)
          (X' * A.toBlocks₂₁) (X' * A.toBlocks₂₂) := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      have hp2 : A * X = Matrix.fromBlocks 0 0 0 (A.toBlocks₂₁ * W' + A.toBlocks₂₂ * X') := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      change X * A - A * X - p.val.1 * blockProj K k m = c • 1 at hc
      dsimp only
      refine ⟨htr22, ?_, c, ?_⟩
      · ext i j; have h12' := congrFun (congrFun hc (Sum.inl i)) (Sum.inr j)
        simpa [hp1, hp2, mul_blockProj_apply, Matrix.one_apply] using h12'
      · ext i j; have h22' := congrFun (congrFun hc (Sum.inr i)) (Sum.inr j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply,
          Sum.inr.injEq] at h22' ⊢
        rw [← h22']; abel⟩
    invFun := fun q ↦ ⟨(Matrix.of fun idx j ↦ Sum.casesOn idx
          (fun i ↦
            (W' * q.val.1 +
                ((m : K)⁻¹ * (q.val.1 * W').trace) • (1 : Matrix (Fin k) (Fin k) K)) i j)
          (fun i ↦ (X' * q.val.1) i j),
        Matrix.fromBlocks 0 0 q.val.1 q.val.2), by
      have hcard_sum : (Fintype.card (Fin k ⊕ Fin m) : K) ≠ 0 := by simpa using hkm
      have hcard_m : (Fintype.card (Fin m) : K) ≠ 0 := by simpa using hm
      rw [mem_slRaisKer_iff_exists_smul_one hcard_sum]
      rcases (mem_slRaisKer_iff_exists_smul_one hcard_m).mp q.property with ⟨htr, hW', c, hc⟩
      have hc_eq : c = -(m : K)⁻¹ * (q.val.1 * W').trace := by
        have ht := congrArg Matrix.trace hc
        rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm X' q.val.2, sub_self,
          zero_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have ht' : (m : K) * c = -(q.val.1 * W').trace := by rw [mul_comm, ← ht]
        calc c = (m : K)⁻¹ * ((m : K) * c) := by rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
          _ = -(m : K)⁻¹ * (q.val.1 * W').trace := by rw [ht']; ring
      let B : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) K := Matrix.fromBlocks 0 0 q.val.1 q.val.2
      dsimp only
      refine ⟨by rw [trace_fromBlocks_eq, Matrix.trace_zero, htr, add_zero],
        by ext i l; rw [blockProj_mul_fromBlocks]; cases l <;> rfl, c, ?_⟩
      have hp1 : X * B = Matrix.fromBlocks (W' * q.val.1) (W' * q.val.2)
          (X' * q.val.1) (X' * q.val.2) := by
        simp [X, B, Matrix.fromBlocks_multiply]
      have hp2 : B * X = Matrix.fromBlocks 0 0 0 (q.val.1 * W' + q.val.2 * X') := by
        simp [X, B, Matrix.fromBlocks_multiply]
      change X * B - B * X - _ * blockProj K k m = c • 1
      ext (i | i) (j | j)
      · simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.zero_apply, sub_zero, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Sum.inl.injEq, hc_eq]
        ring
      · simp [hp1, hp2, mul_blockProj_apply, hW', Matrix.one_apply]
      · simp [hp1, hp2, mul_blockProj_apply, Matrix.one_apply]
      · have hs := congrFun (congrFun hc i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at hs
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq]
        rw [← hs]; abel⟩
    left_inv := fun p ↦ by
      have hcard_sum : (Fintype.card (Fin k ⊕ Fin m) : K) ≠ 0 := by simpa using hkm
      rcases (mem_slRaisKer_iff_exists_smul_one hcard_sum).mp p.property with ⟨_, hW, c, hc⟩
      set V := p.val.1; set A := p.val.2
      have hAeq : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks A).symm
      have h11 : A.toBlocks₁₁ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inl j)
        rwa [hAeq, blockProj_mul_fromBlocks] at hw
      have h12 : A.toBlocks₁₂ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inr j)
        rwa [hAeq, blockProj_mul_fromBlocks] at hw
      have hA : A = Matrix.fromBlocks 0 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
        conv_lhs => rw [hAeq, h11, h12]
      have hp1 : X * A = Matrix.fromBlocks (W' * A.toBlocks₂₁) (W' * A.toBlocks₂₂)
          (X' * A.toBlocks₂₁) (X' * A.toBlocks₂₂) := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      have hp2 : A * X = Matrix.fromBlocks 0 0 0 (A.toBlocks₂₁ * W' + A.toBlocks₂₂ * X') := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      change X * A - A * X - V * blockProj K k m = c • 1 at hc
      have hc22 : X' * A.toBlocks₂₂ - A.toBlocks₂₂ * X' - A.toBlocks₂₁ * W' =
          c • (1 : Matrix (Fin m) (Fin m) K) := by
        ext i j; have h22' := congrFun (congrFun hc (Sum.inr i)) (Sum.inr j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply,
          Sum.inr.injEq] at h22' ⊢
        rw [← h22']; abel
      have hc_eq : c = -(m : K)⁻¹ * (A.toBlocks₂₁ * W').trace := by
        have ht := congrArg Matrix.trace hc22
        rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm X' A.toBlocks₂₂, sub_self,
          zero_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have ht' : (m : K) * c = -(A.toBlocks₂₁ * W').trace := by rw [mul_comm, ← ht]
        calc c = (m : K)⁻¹ * ((m : K) * c) := by rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
          _ = -(m : K)⁻¹ * (A.toBlocks₂₁ * W').trace := by rw [ht']; ring
      apply Subtype.ext
      dsimp only
      refine Prod.ext ?_ hA.symm
      ext (i | i) j
      · have h11' := congrFun (congrFun hc (Sum.inl i)) (Sum.inl j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq,
          hc_eq, smul_eq_mul] at h11'
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        have h11'' := sub_eq_iff_eq_add.mp h11'
        calc (W' * A.toBlocks₂₁) i j + (m : K)⁻¹ * (A.toBlocks₂₁ * W').trace *
              (if i = j then 1 else 0)
            = (-(m : K)⁻¹ * (A.toBlocks₂₁ * W').trace * (if i = j then 1 else 0) +
                V (Sum.inl i) j) +
              (m : K)⁻¹ * (A.toBlocks₂₁ * W').trace * (if i = j then 1 else 0) := by rw [h11'']
          _ = V (Sum.inl i) j := by ring
      · have h21' := congrFun (congrFun hc (Sum.inr i)) (Sum.inl j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq,
          ↓reduceIte, smul_zero] at h21'
        simp only [Matrix.of_apply]
        exact sub_eq_zero.mp h21'
    right_inv := fun _ ↦ by apply Subtype.ext; exact Prod.ext rfl rfl
    map_add' := fun _ _ ↦ by apply Subtype.ext; exact Prod.ext (by ext i j; rfl) (by ext i j; rfl)
    map_smul' := fun _ _ ↦ by
      apply Subtype.ext; exact Prod.ext (by ext i j; rfl) (by ext i j; rfl) }

/-- **Block-step dimension invariance** on `Fin k ⊕ Fin m`: extending `(W', X')` to
`([I_k | 0], fromBlocks 0 W' 0 X')` preserves `finrank K (SlRaisKer ...)`. -/
theorem finrank_slRaisKer_blockStep_sum {K : Type*} [Field K] {k m : ℕ}
    (hm : (m : K) ≠ 0) (hkm : ((k + m : ℕ) : K) ≠ 0)
    (W' : Matrix (Fin k) (Fin m) K) (X' : Matrix (Fin m) (Fin m) K) :
    Module.finrank K (SlRaisKer K (blockProj K k m) (Matrix.fromBlocks 0 W' 0 X')) =
      Module.finrank K (SlRaisKer K W' X') :=
  (slRaisKerBlockStepEquiv hm hkm W' X').finrank_eq

/-- Reindexed `[I_k | 0]` matrix on `Fin k × Fin (k + m)`. -/
def stepW (K : Type*) [CommRing K] (k m : ℕ) : Matrix (Fin k) (Fin (k + m)) K :=
  (blockProj K k m).submatrix id finSumFinEquiv.symm

/-- Reindexed block upper-shift matrix `fromBlocks 0 W' 0 X'` on `Fin (k + m) × Fin (k + m)`. -/
def stepX {K : Type*} [CommRing K] {k m : ℕ}
    (W' : Matrix (Fin k) (Fin m) K) (X' : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (k + m)) (Fin (k + m)) K :=
  (Matrix.fromBlocks 0 W' 0 X').submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- **Block-step dimension invariance** on `Fin (k + m)`. -/
theorem finrank_slRaisKer_blockStep {K : Type*} [Field K] {k m : ℕ}
    (hm : (m : K) ≠ 0) (hkm : ((k + m : ℕ) : K) ≠ 0)
    (W' : Matrix (Fin k) (Fin m) K) (X' : Matrix (Fin m) (Fin m) K) :
    Module.finrank K (SlRaisKer K (stepW K k m) (stepX W' X')) =
      Module.finrank K (SlRaisKer K W' X') :=
  (slRaisKerReindexEquiv (blockProj K k m) (Matrix.fromBlocks 0 W' 0 X')
    finSumFinEquiv).finrank_eq.trans (finrank_slRaisKer_blockStep_sum hm hkm W' X')

/-- Canonical base-case covector matrix `W₀ : Matrix (Fin k) (Fin r) K` having `I_r` in the top
`r` rows and `0` in the bottom `k - r` rows (for `r ≤ k`). -/
def baseW (K : Type*) [CommRing K] (k r : ℕ) : Matrix (Fin k) (Fin r) K :=
  Matrix.of fun j i ↦ if j.val = i.val then 1 else 0

@[simp, grind =]
theorem baseW_apply (K : Type*) [CommRing K] (k r : ℕ) (j : Fin k) (i : Fin r) :
    baseW K k r j i = if j.val = i.val then 1 else 0 := by rfl

private theorem mul_baseW_apply {K : Type*} [CommRing K] {k r : ℕ} (hrk : r ≤ k)
    (V : Matrix (Fin r) (Fin k) K) (i m : Fin r) :
    (V * baseW K k r) i m = V i ⟨m.val, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m.val, by omega⟩]
  · simp
  · intro j _ hj; simp [show j.val ≠ m.val from fun h ↦ hj (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Base-case linear equivalence**: for `1 ≤ r`, `r ≤ k`, and `(r : K) ≠ 0`,
`K × Matrix (Fin r) (Fin (k - r)) K` is linearly equivalent to `SlRaisKer K (baseW K k r) 0`. -/
noncomputable def slRaisKerBaseEquiv {K : Type*} [Field K] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hr : (r : K) ≠ 0) :
    (K × Matrix (Fin r) (Fin (k - r)) K) ≃ₗ[K]
      SlRaisKer K (baseW K k r) (0 : Matrix (Fin r) (Fin r) K) where
  toFun p := ⟨(Matrix.of fun i j ↦
        if hj : j.val < r then (if i.val = j.val then p.1 else 0)
        else p.2 i ⟨j.val - r, by omega⟩,
      0), by
    have hcard : (Fintype.card (Fin r) : K) ≠ 0 := by simpa using hr
    rw [mem_slRaisKer_iff_exists_smul_one hcard]
    dsimp only
    refine ⟨Matrix.trace_zero _ _, Matrix.mul_zero _, -p.1, ?_⟩
    ext i m
    simp only [Matrix.sub_apply, Matrix.mul_zero, zero_sub, Matrix.neg_apply,
      mul_baseW_apply hrk, Matrix.of_apply, m.isLt, ↓reduceDIte, Matrix.smul_apply, neg_smul,
      Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> simp⟩
  invFun q :=
    (q.val.1 ⟨0, by omega⟩ ⟨0, by omega⟩,
      Matrix.of fun i (s : Fin (k - r)) ↦ q.val.1 i ⟨r + s.val, by omega⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · have h0 : (0 : ℕ) < r := by omega
      simp [h0]
    · ext i s
      have hnr : ¬(r + s.val < r) := by omega
      simp only [Matrix.of_apply, hnr, ↓reduceDIte]
      exact congrArg (p.2 i) (Fin.ext (Nat.add_sub_cancel_left r s.val))
  right_inv q := by
    have hcard : (Fintype.card (Fin r) : K) ≠ 0 := by simpa using hr
    rcases (mem_slRaisKer_iff_exists_smul_one hcard).mp q.property with ⟨_, hW, c, hc⟩
    have hA0 : q.val.2 = 0 := by
      ext i m
      have hw := congrFun (congrFun hW ⟨i.val, by omega⟩) m
      rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single i] at hw
      · simpa using hw
      · intro s _ hsi; simp [show i.val ≠ s.val from fun h ↦ hsi (Fin.ext h.symm)]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_sub] at hc
    have hV : ∀ i m : Fin r, q.val.1 i ⟨m.val, by omega⟩ = if i.val = m.val then -c else 0 := by
      intro i m
      have hcm := congrFun (congrFun hc i) m
      simp only [Matrix.neg_apply, mul_baseW_apply hrk, Matrix.smul_apply, Matrix.one_apply,
        Fin.ext_iff, smul_eq_mul] at hcm
      rw [neg_eq_iff_eq_neg.mp hcm]; split_ifs <;> ring
    have hc0 : q.val.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = -c := by
      simpa using hV ⟨0, by omega⟩ ⟨0, by omega⟩
    apply Subtype.ext
    change (_, _) = _
    refine Prod.ext ?_ hA0.symm
    ext i j
    change (if hj : j.val < r then if i.val = j.val then q.val.1 ⟨0, by omega⟩ ⟨0, by omega⟩ else 0
        else q.val.1 i ⟨r + (j.val - r), by omega⟩) = q.val.1 i j
    by_cases hj : j.val < r
    · simp only [hj, ↓reduceDIte, hc0]
      exact (hV i ⟨j.val, hj⟩).symm
    · simp only [hj, ↓reduceDIte]
      exact congrArg (q.val.1 i) (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj)))
  map_add' x y := by
    apply Subtype.ext
    change (_, _) = (_, _)
    refine Prod.ext ?_ (by simp)
    ext i j
    change (if hj : j.val < r then if i.val = j.val then x.1 + y.1 else 0
        else (x.2 + y.2) i ⟨j.val - r, by omega⟩) =
      (if hj : j.val < r then if i.val = j.val then x.1 else 0
        else x.2 i ⟨j.val - r, by omega⟩) +
      (if hj : j.val < r then if i.val = j.val then y.1 else 0
        else y.2 i ⟨j.val - r, by omega⟩)
    split_ifs <;> simp
  map_smul' c x := by
    apply Subtype.ext
    change (_, _) = (_, _)
    refine Prod.ext ?_ (by simp)
    ext i j
    change (if hj : j.val < r then if i.val = j.val then c * x.1 else 0
        else (c • x.2) i ⟨j.val - r, by omega⟩) =
      c * (if hj : j.val < r then if i.val = j.val then x.1 else 0
        else x.2 i ⟨j.val - r, by omega⟩)
    split_ifs <;> simp

/-- **Base-case kernel dimension**: for `1 ≤ r`, `r ≤ k`, and `(r : K) ≠ 0`,
`finrank K (SlRaisKer K (baseW K k r) 0) = k * r - r ^ 2 + 1`. -/
theorem finrank_slRaisKer_base {K : Type*} [Field K] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hr : (r : K) ≠ 0) :
    Module.finrank K (SlRaisKer K (baseW K k r) (0 : Matrix (Fin r) (Fin r) K)) =
      k * r - r ^ 2 + 1 := by
  rw [← (slRaisKerBaseEquiv hr1 hrk hr).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  have hmul : r * (k - r) + r ^ 2 = k * r := by zify [hrk]; ring
  omega

private theorem exists_slRaisKer_finrank_eq (K : Type*) [Field K] [CharZero K] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (d : ℕ) :
    ∃ (W : Matrix (Fin k) (Fin (k * d + r)) K)
      (X : Matrix (Fin (k * d + r)) (Fin (k * d + r)) K),
      Module.finrank K (SlRaisKer K W X) = k * r - r ^ 2 + 1 := by
  induction d with
  | zero =>
    let e : Fin r ≃ Fin (k * 0 + r) := finCongr (by omega)
    refine ⟨(baseW K k r).submatrix id e.symm,
      (0 : Matrix (Fin r) (Fin r) K).submatrix e.symm e.symm, ?_⟩
    rw [(slRaisKerReindexEquiv (baseW K k r) 0 e).finrank_eq]
    exact finrank_slRaisKer_base hr1 hrk (Nat.cast_ne_zero.mpr (by omega))
  | succ d ih =>
    obtain ⟨W', X', hfin⟩ := ih
    have hm : ((k * d + r : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm : ((k + (k * d + r) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let e : Fin (k + (k * d + r)) ≃ Fin (k * (d + 1) + r) := finCongr (by ring)
    refine ⟨(stepW K k (k * d + r)).submatrix id e.symm,
      (stepX W' X').submatrix e.symm e.symm, ?_⟩
    rw [(slRaisKerReindexEquiv _ _ e).finrank_eq, finrank_slRaisKer_blockStep hm hkm, hfin]

/-- **Lie algebra index upper bound** for $\mathfrak{sl}_n(K) \ltimes (K^n)^k$ in characteristic
zero: when `n = k * d + r` with `1 ≤ r ≤ k`,
`index K (SpecialLinearSemidirect (Fin n) (Fin k) K) ≤ k * r - r ^ 2 + 1`. -/
theorem index_le_of_mul_add {K : Type*} [Field K] [CharZero K] {n k d r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hn : n = k * d + r) :
    LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin k) K) ≤
      k * r - r ^ 2 + 1 := by
  subst hn
  obtain ⟨W, X, hfin⟩ := exists_slRaisKer_finrank_eq K hr1 hrk d
  have hcard : (Fintype.card (Fin (k * d + r)) : K) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by omega)
  exact (index_le_finrank_slRaisKer hcard W X).trans_eq hfin

/-- **Special-remainder index bound**: in characteristic zero, if `0 < k < n`, `n = k * d + r`,
and `r = 1 ∨ r = k - 1`, then
`index K (SpecialLinearSemidirect (Fin n) (Fin k) K) ≤ k`. -/
theorem index_le_of_rem_one_or_pred {K : Type*} [Field K] [CharZero K] {n k d r : ℕ}
    (hk : 0 < k) (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin k) K) ≤ k := by
  by_cases hk1 : k = 1
  · subst hk1
    have hn' : n = 1 * (n - 1) + 1 := by omega
    exact (index_le_of_mul_add (K := K) le_rfl le_rfl hn').trans_eq (by omega)
  · rcases hr with rfl | rfl
    · exact (index_le_of_mul_add (K := K) le_rfl (by omega) hn).trans_eq (by omega)
    · have hle := index_le_of_mul_add (K := K) (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ k) hn
      have hval : k * (k - 1) - (k - 1) ^ 2 + 1 = k := by
        have hmul : k * (k - 1) = (k - 1) ^ 2 + (k - 1) := by zify [hk]; ring
        omega
      exact hle.trans_eq hval

end SchurReductionAndIndex

/-! ### 4. Equal-Copy Index and Singular-Determinant Corank Jump ($k = n$) -/

section CorankJump

/-- For $n \ge 1$ in characteristic zero, the equal-copy semidirect sum
$\mathfrak{sl}_n(K) \ltimes (K^n)^n$ has Lie algebra index equal to $1$. -/
theorem index_self_eq_one {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin n) K) = 1 := by
  have hle : LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin n) K) ≤ 1 := by
    have hn_eq : n = n * 0 + n := by omega
    exact (index_le_of_mul_add (K := K) hn le_rfl hn_eq).trans_eq (by rw [← sq]; simp)
  have heven : Even (Module.finrank K (SpecialLinearSemidirect (Fin n) (Fin n) K) -
      LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin n) K)) :=
    LieAlgebra.even_finrank_sub_index
  rw [finrank_eq, Fintype.card_fin] at heven
  have hsq : 1 ≤ n ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ := heven
  have hnn : n * n = n ^ 2 := (sq n).symm
  omega

private theorem exists_ne_zero_det_eq_zero {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (hn : 1 ≤ n) (W₀ W₁ : Matrix (Fin n) (Fin n) K) :
    ∃ p : K × K, p ≠ 0 ∧ (p.1 • W₀ + p.2 • W₁).det = 0 := by
  by_cases hW₁ : W₁.det = 0
  · exact ⟨(0, 1), by simp, by simpa using hW₁⟩
  · have hunit : IsUnit W₁.det := isUnit_iff_ne_zero.mpr hW₁
    let B : Matrix (Fin n) (Fin n) K := -(W₀ * W₁⁻¹)
    have hdeg_nat : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hB0 : B.charpoly ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hdeg_nat; omega
    have hdeg : B.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hB0, hdeg_nat]
      exact_mod_cast (by omega : n ≠ 0)
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root B.charpoly hdeg
    have hdet_char : (Matrix.scalar (Fin n) lam - B).det = 0 := by
      rw [← Matrix.eval_charpoly]; exact hlam
    refine ⟨(1, lam), fun h ↦ one_ne_zero (congrArg Prod.fst h), ?_⟩
    have hfac : (1 : K) • W₀ + lam • W₁ = (Matrix.scalar (Fin n) lam - B) * W₁ := by
      have hsc : Matrix.scalar (Fin n) lam = lam • (1 : Matrix (Fin n) (Fin n) K) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc, one_smul]
      dsimp only [B]
      rw [sub_neg_eq_add, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul W₁ hunit, Matrix.mul_one, add_comm]
    rw [hfac, Matrix.det_mul, hdet_char, zero_mul]

/-- **Singular-determinant corank-jump theorem**: over an algebraically closed field `K` of
characteristic zero, for every $n \ge 1$ and every pair of linear functionals
`x, a : Dual K (SpecialLinearSemidirect (Fin n) (Fin n) K)`, there exists a nonzero scalar pair
`p : K × K` such that `n ≤ functionalIndex (p.1 • x + p.2 • a)`. -/
theorem exists_ne_zero_functionalIndex_ge_self {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n)
    (x a : Module.Dual K (SpecialLinearSemidirect (Fin n) (Fin n) K)) :
    ∃ p : K × K, p ≠ 0 ∧ n ≤ LieAlgebra.functionalIndex (p.1 • x + p.2 • a) := by
  have hcard : (Fintype.card (Fin n) : K) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨⟨Y₀, l₀⟩, hx⟩ := (dualEquiv hcard).surjective x
  obtain ⟨⟨Y₁, l₁⟩, ha⟩ := (dualEquiv hcard).surjective a
  rw [dualEquiv_apply] at hx ha; subst hx ha
  obtain ⟨p, hp_ne, hdet⟩ :=
    exists_ne_zero_det_eq_zero hn (colMatrix l₀)ᵀ (colMatrix l₁)ᵀ
  refine ⟨p, hp_ne, ?_⟩
  set Y := p.1 • Y₀ + p.2 • Y₁
  set l := p.1 • l₀ + p.2 • l₁
  have hlin : p.1 • dualPairing Y₀ l₀ + p.2 • dualPairing Y₁ l₁ = dualPairing Y l := by
    rw [← dualPairing_smul, ← dualPairing_smul, ← dualPairing_add]
  rw [hlin, LieAlgebra.functionalIndex_def]
  set W : Matrix (Fin n) (Fin n) K := (colMatrix l)ᵀ
  have hW_eq : W = p.1 • (colMatrix l₀)ᵀ + p.2 • (colMatrix l₁)ᵀ := by ext j i; simp [W, l]
  have hW_det : Wᵀ.det = 0 := by rw [Matrix.det_transpose, hW_eq, hdet]
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hW_det
  obtain ⟨j₀, huj₀⟩ := Function.ne_iff.mp hu_ne
  let φ : (Fin n → K) →ₗ[K] LinearMap.ker (dualPairing Y l).kirillovForm :=
    { toFun := fun z ↦ ⟨inl (Fin n) (Fin n) K (fun j i ↦ u j * z i), by
        rw [mem_ker_kirillovForm_dualPairing_iff hcard]
        refine ⟨by simp, 0, ?_⟩
        rw [zero_smul, inl_right, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.zero_mul,
          sub_self, zero_sub, neg_eq_zero, inl_left]
        ext i m
        simp only [Matrix.mul_apply, colMatrix_apply, Matrix.zero_apply]
        have hsum : (∑ j : Fin n, u j * z i * W j m) = z i * (Wᵀ *ᵥ u) m := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, hu_ker, Pi.zero_apply, mul_zero]⟩
      map_add' := fun z₁ z₂ ↦ by
        apply Subtype.ext; ext1
        · ext j i; exact mul_add (u j) (z₁ i) (z₂ i)
        · simp
      map_smul' := fun c z ↦ by
        apply Subtype.ext; ext1
        · ext j i; change u j * (c * z i) = c * (u j * z i); ring
        · simp }
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦ by
    have hleft := congrArg (fun q : LinearMap.ker _ ↦ q.val.left) hz
    ext i; exact mul_left_cancel₀ huj₀ (congrFun (congrFun hleft j₀) i)
  have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
  rwa [Module.finrank_pi, Fintype.card_fin] at hle

end CorankJump

end SpecialLinearSemidirect

end LieAlgebra
