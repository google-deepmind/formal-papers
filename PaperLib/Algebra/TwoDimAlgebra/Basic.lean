module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Foundations of Two-Dimensional Non-Associative Algebras

General non-associative algebra substructures and invariants (`NonAssocAlgebra`), together with
two-dimensional structure-constants algebras (`TwoDimAlgebra.StructMatrix`, `StructMatrix.Alg`),
the abstract basis bridge (`ofBasis`, `ofBasisAlgEquiv`, `exists_algEquiv_structMatrix`), the
`GL (Fin 2) F` change-of-basis action (`changeBasis`), and `GL₂`-covariant trace vectors and
trace determinant.

## Main declarations

- `NonAssocAlgebra.nontrivialSubalgebras`, `NonAssocAlgebra.nontrivialSubalgebrasEquiv`,
  `NonAssocAlgebra.encard_nontrivialSubalgebras_congr`
- `NonAssocAlgebra.IsNonzeroIdempotent`, `NonAssocAlgebra.nonzeroIdempotents`,
  `NonAssocAlgebra.nonzeroIdempotentsEquiv`, `NonAssocAlgebra.encard_nonzeroIdempotents_congr`
- `NonAssocAlgebra.IsLeftIdealSubmodule`, `NonAssocAlgebra.IsRightIdealSubmodule`,
  `NonAssocAlgebra.IsTwoSidedIdealSubmodule`, `NonAssocAlgebra.nontrivialLeftIdeals`,
  `NonAssocAlgebra.nontrivialRightIdeals`, `NonAssocAlgebra.nontrivialTwoSidedIdeals`, and
  transport / `Set.encard` invariance
- `NonAssocAlgebra.IsNonZeroMul`, `NonAssocAlgebra.IsSimple`,
  `NonAssocAlgebra.isSimple_iff_nontrivialTwoSidedIdeals_eq_empty`,
  `NonAssocAlgebra.IsLeftQuasiunit`, `NonAssocAlgebra.leftQuasiunits`,
  `NonAssocAlgebra.leftQuasiunitsEquiv`, `NonAssocAlgebra.encard_leftQuasiunits_congr`,
  `NonAssocAlgebra.nonempty_leftQuasiunits_congr`
- `TwoDimAlgebra.StructMatrix`, `TwoDimAlgebra.StructMatrix.Alg`, `TwoDimAlgebra.kronPairVec`,
  `TwoDimAlgebra.StructMatrix.toMatrix2x4`, `TwoDimAlgebra.StructMatrix.stdBasis`,
  `TwoDimAlgebra.StructMatrix.finrank_alg`, `TwoDimAlgebra.StructMatrix.spanE2`,
  `TwoDimAlgebra.StructMatrix.spanVec`, `TwoDimAlgebra.StructMatrix.ofBasis`,
  `TwoDimAlgebra.StructMatrix.ofBasisAlgEquiv`, `TwoDimAlgebra.exists_algEquiv_structMatrix`
- `TwoDimAlgebra.gl2Mk`, `TwoDimAlgebra.StructMatrix.changeBasis`,
  `TwoDimAlgebra.StructMatrix.changeBasisAlgEquiv`,
  `TwoDimAlgebra.StructMatrix.nonempty_algEquiv_iff_exists_changeBasis`,
  `TwoDimAlgebra.StructMatrix.leftTrace₁`, `TwoDimAlgebra.StructMatrix.leftTrace₂`,
  `TwoDimAlgebra.StructMatrix.rightTrace₁`, `TwoDimAlgebra.StructMatrix.rightTrace₂`,
  `TwoDimAlgebra.StructMatrix.traceDet`, and their `GL₂`-covariance theorems
-/

public section

open scoped NonUnitalAlgEquiv

namespace NonAssocAlgebra

/-! ### Underlying linear equivalence and nontrivial subalgebras -/

section LinearEquivHelper
variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
  [Module R A] [Module R B]
/-- The underlying `R`-linear equivalence of `e : A ≃ₙₐ[R] B`. -/
@[expose] def toLinearEquiv (e : A ≃ₙₐ[R] B) : A ≃ₗ[R] B where
  toFun := e; invFun := e.symm; left_inv := e.symm_apply_apply; right_inv := e.apply_symm_apply
  map_add' := map_add e; map_smul' := map_smul e

@[simp, grind =] theorem toLinearEquiv_apply (e : A ≃ₙₐ[R] B) (a : A) :
    toLinearEquiv e a = e a := rfl

@[simp, grind =] theorem toLinearEquiv_symm_apply (e : A ≃ₙₐ[R] B) (b : B) :
    (toLinearEquiv e).symm b = e.symm b := rfl
end LinearEquivHelper

section NontrivialSubalgebras
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- The set of proper nonzero non-unital `R`-subalgebras of `A`. -/
@[expose] def nontrivialSubalgebras : Set (NonUnitalSubalgebra R A) := {S | S ≠ ⊥ ∧ S ≠ ⊤}

theorem nontrivialSubalgebras_def :
    nontrivialSubalgebras R A = {S : NonUnitalSubalgebra R A | S ≠ ⊥ ∧ S ≠ ⊤} := rfl
variable {R A}
@[simp, grind =] theorem mem_nontrivialSubalgebras_iff {S : NonUnitalSubalgebra R A} :
    S ∈ nontrivialSubalgebras R A ↔ S ≠ ⊥ ∧ S ≠ ⊤ := Iff.rfl
variable {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B]

/-- Transport of nontrivial non-unital subalgebras along `e : A ≃ₙₐ[R] B`. -/
@[expose] def nontrivialSubalgebrasEquiv (e : A ≃ₙₐ[R] B) :
    nontrivialSubalgebras R A ≃ nontrivialSubalgebras R B :=
  have hcomp : ∀ S : NonUnitalSubalgebra R A,
      (S.map e.toNonUnitalAlgHom).map e.symm.toNonUnitalAlgHom = S := fun _ ↦
    SetLike.coe_injective <| by ext a; simp [e.symm_apply_apply]
  Equiv.subtypeEquiv
    ⟨NonUnitalSubalgebra.map e.toNonUnitalAlgHom, NonUnitalSubalgebra.map e.symm.toNonUnitalAlgHom,
      hcomp, fun _ ↦ SetLike.coe_injective <| by ext b; simp [e.apply_symm_apply]⟩
    fun S ↦ by
      have hbot : S.map e.toNonUnitalAlgHom = ⊥ ↔ S = ⊥ :=
        ⟨fun h ↦ by simpa [hcomp S] using
            congrArg (NonUnitalSubalgebra.map e.symm.toNonUnitalAlgHom) h, fun h ↦ by simp [h]⟩
      have htop : S.map e.toNonUnitalAlgHom = ⊤ ↔ S = ⊤ :=
        ⟨fun h ↦ NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ by
            rcases NonUnitalSubalgebra.mem_map.mp (h ▸ NonUnitalAlgebra.mem_top (x := e a))
              with ⟨x, hx, hxa⟩
            exact (e.injective hxa) ▸ hx,
          fun h ↦ by rw [h, NonUnitalAlgebra.map_top, NonUnitalAlgebra.range_eq_top]
                     exact e.surjective⟩
      change S ≠ ⊥ ∧ S ≠ ⊤ ↔ S.map e.toNonUnitalAlgHom ≠ ⊥ ∧ S.map e.toNonUnitalAlgHom ≠ ⊤
      rw [ne_eq, ne_eq, ne_eq, ne_eq, hbot, htop]

@[simp, grind =] theorem nontrivialSubalgebrasEquiv_apply (e : A ≃ₙₐ[R] B)
    (S : nontrivialSubalgebras R A) :
    (nontrivialSubalgebrasEquiv e S : NonUnitalSubalgebra R B) =
        S.val.map e.toNonUnitalAlgHom := rfl

@[simp, grind =] theorem nontrivialSubalgebrasEquiv_symm_apply (e : A ≃ₙₐ[R] B)
    (T : nontrivialSubalgebras R B) :
    ((nontrivialSubalgebrasEquiv e).symm T : NonUnitalSubalgebra R A) =
      T.val.map e.symm.toNonUnitalAlgHom := rfl

/-- Isomorphic algebras have the same extended cardinality of nontrivial subalgebras. -/
theorem encard_nontrivialSubalgebras_congr (e : A ≃ₙₐ[R] B) :
    (nontrivialSubalgebras R A).encard = (nontrivialSubalgebras R B).encard :=
  ENat.card_congr (nontrivialSubalgebrasEquiv e)
end NontrivialSubalgebras

/-! ### Nonzero idempotents -/

section NonzeroIdempotents
variable {A : Type*} [Mul A] [Zero A]
/-- An element `u` is a nonzero idempotent if `u ≠ 0` and `u * u = u`. -/
@[expose] def IsNonzeroIdempotent (u : A) : Prop := u ≠ 0 ∧ u * u = u

theorem isNonzeroIdempotent_def (u : A) : IsNonzeroIdempotent u = (u ≠ 0 ∧ u * u = u) := rfl

@[simp, grind =] theorem isNonzeroIdempotent_iff (u : A) :
    IsNonzeroIdempotent u ↔ u ≠ 0 ∧ u * u = u := Iff.rfl

variable (A) in
/-- The set of nonzero idempotents of `A`. -/
@[expose] def nonzeroIdempotents : Set A := {u | IsNonzeroIdempotent u}

variable (A) in
theorem nonzeroIdempotents_def : nonzeroIdempotents A = {u : A | IsNonzeroIdempotent u} := rfl

@[simp, grind =] theorem mem_nonzeroIdempotents_iff (u : A) :
    u ∈ nonzeroIdempotents A ↔ IsNonzeroIdempotent u := Iff.rfl
end NonzeroIdempotents

section NonzeroIdempotentsEquiv
variable {R A B : Type*} [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
  [SMul R A] [SMul R B]
theorem isNonzeroIdempotent_map_iff (e : A ≃ₙₐ[R] B) (u : A) :
    IsNonzeroIdempotent (e u) ↔ IsNonzeroIdempotent u := by
  simp only [isNonzeroIdempotent_iff, ← map_mul e, ne_eq, map_eq_zero_iff e e.injective,
    EmbeddingLike.apply_eq_iff_eq]

/-- Transport of nonzero idempotents along `e : A ≃ₙₐ[R] B`. -/
@[expose] def nonzeroIdempotentsEquiv (e : A ≃ₙₐ[R] B) :
    nonzeroIdempotents A ≃ nonzeroIdempotents B :=
  Equiv.subtypeEquiv e.toEquiv fun u ↦ (isNonzeroIdempotent_map_iff e u).symm

@[simp, grind =] theorem nonzeroIdempotentsEquiv_apply (e : A ≃ₙₐ[R] B)
    (u : nonzeroIdempotents A) : (nonzeroIdempotentsEquiv e u : B) = e u.val := rfl

@[simp, grind =] theorem nonzeroIdempotentsEquiv_symm_apply (e : A ≃ₙₐ[R] B)
    (v : nonzeroIdempotents B) : ((nonzeroIdempotentsEquiv e).symm v : A) = e.symm v.val := rfl

/-- Isomorphic non-unital algebras have the same extended cardinality of nonzero idempotents. -/
theorem encard_nonzeroIdempotents_congr (e : A ≃ₙₐ[R] B) :
    (nonzeroIdempotents A).encard = (nonzeroIdempotents B).encard :=
  ENat.card_congr (nonzeroIdempotentsEquiv e)
end NonzeroIdempotentsEquiv

/-! ### One-sided and two-sided ideal submodules -/

section IdealSubmodules
variable (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
/-- A submodule `I` of `A` is a left ideal submodule if `a * x ∈ I` for all `a : A`, `x ∈ I`. -/
@[expose] def IsLeftIdealSubmodule (I : Submodule R A) : Prop := ∀ a : A, ∀ x ∈ I, a * x ∈ I

/-- A submodule `I` of `A` is a right ideal submodule if `x * a ∈ I` for all `x ∈ I`, `a : A`. -/
@[expose] def IsRightIdealSubmodule (I : Submodule R A) : Prop := ∀ x ∈ I, ∀ a : A, x * a ∈ I

/-- A submodule `I` of `A` is a two-sided ideal submodule if it is both left and right. -/
@[expose] def IsTwoSidedIdealSubmodule (I : Submodule R A) : Prop :=
  IsLeftIdealSubmodule R I ∧ IsRightIdealSubmodule R I

theorem isLeftIdealSubmodule_def (I : Submodule R A) :
    IsLeftIdealSubmodule R I = (∀ a : A, ∀ x ∈ I, a * x ∈ I) := rfl

theorem isRightIdealSubmodule_def (I : Submodule R A) :
    IsRightIdealSubmodule R I = (∀ x ∈ I, ∀ a : A, x * a ∈ I) := rfl

theorem isTwoSidedIdealSubmodule_def (I : Submodule R A) :
    IsTwoSidedIdealSubmodule R I = (IsLeftIdealSubmodule R I ∧ IsRightIdealSubmodule R I) := rfl

@[simp, grind =] theorem isLeftIdealSubmodule_iff (I : Submodule R A) :
    IsLeftIdealSubmodule R I ↔ ∀ a : A, ∀ x ∈ I, a * x ∈ I := Iff.rfl

@[simp, grind =] theorem isRightIdealSubmodule_iff (I : Submodule R A) :
    IsRightIdealSubmodule R I ↔ ∀ x ∈ I, ∀ a : A, x * a ∈ I := Iff.rfl

@[simp, grind =] theorem isTwoSidedIdealSubmodule_iff (I : Submodule R A) :
    IsTwoSidedIdealSubmodule R I ↔ IsLeftIdealSubmodule R I ∧ IsRightIdealSubmodule R I := Iff.rfl

theorem isLeftIdealSubmodule_bot : IsLeftIdealSubmodule R (⊥ : Submodule R A) :=
  fun _ _ hx ↦ by simp [(Submodule.mem_bot R).mp hx]

theorem isLeftIdealSubmodule_top : IsLeftIdealSubmodule R (⊤ : Submodule R A) :=
  fun _ _ _ ↦ Submodule.mem_top

theorem isRightIdealSubmodule_bot : IsRightIdealSubmodule R (⊥ : Submodule R A) :=
  fun _ hx _ ↦ by simp [(Submodule.mem_bot R).mp hx]

theorem isRightIdealSubmodule_top : IsRightIdealSubmodule R (⊤ : Submodule R A) :=
  fun _ _ _ ↦ Submodule.mem_top

theorem isTwoSidedIdealSubmodule_bot : IsTwoSidedIdealSubmodule R (⊥ : Submodule R A) :=
  ⟨isLeftIdealSubmodule_bot R, isRightIdealSubmodule_bot R⟩

theorem isTwoSidedIdealSubmodule_top : IsTwoSidedIdealSubmodule R (⊤ : Submodule R A) :=
  ⟨isLeftIdealSubmodule_top R, isRightIdealSubmodule_top R⟩

theorem isLeftIdealSubmodule_span_singleton_iff [SMulCommClass R A A] (v : A) :
    IsLeftIdealSubmodule R (Submodule.span R {v}) ↔ ∀ a : A, a * v ∈ Submodule.span R {v} :=
  ⟨fun h a ↦ h a v (Submodule.subset_span (Set.mem_singleton v)), fun h a x hx ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [mul_smul_comm]; exact Submodule.smul_mem _ r (h a)⟩

theorem isRightIdealSubmodule_span_singleton_iff [IsScalarTower R A A] (v : A) :
    IsRightIdealSubmodule R (Submodule.span R {v}) ↔ ∀ a : A, v * a ∈ Submodule.span R {v} :=
  ⟨fun h a ↦ h v (Submodule.subset_span (Set.mem_singleton v)) a, fun h x hx a ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (h a)⟩

theorem isTwoSidedIdealSubmodule_span_singleton_iff
    [IsScalarTower R A A] [SMulCommClass R A A] (v : A) :
    IsTwoSidedIdealSubmodule R (Submodule.span R {v}) ↔
      (∀ a : A, a * v ∈ Submodule.span R {v}) ∧ (∀ a : A, v * a ∈ Submodule.span R {v}) := by
  rw [isTwoSidedIdealSubmodule_iff, isLeftIdealSubmodule_span_singleton_iff,
    isRightIdealSubmodule_span_singleton_iff]
variable (A)
/-- The set of proper nonzero left ideal submodules of `A`. -/
@[expose] def nontrivialLeftIdeals : Set (Submodule R A) :=
  {I | IsLeftIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤}

/-- The set of proper nonzero right ideal submodules of `A`. -/
@[expose] def nontrivialRightIdeals : Set (Submodule R A) :=
  {I | IsRightIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤}

/-- The set of proper nonzero two-sided ideal submodules of `A`. -/
@[expose] def nontrivialTwoSidedIdeals : Set (Submodule R A) :=
  {I | IsTwoSidedIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤}

theorem nontrivialLeftIdeals_def :
    nontrivialLeftIdeals R A = {I : Submodule R A | IsLeftIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤} :=
  rfl

theorem nontrivialRightIdeals_def :
    nontrivialRightIdeals R A = {I : Submodule R A | IsRightIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤} :=
  rfl

theorem nontrivialTwoSidedIdeals_def :
    nontrivialTwoSidedIdeals R A =
      {I : Submodule R A | IsTwoSidedIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤} := rfl
variable {R A}
@[simp, grind =] theorem mem_nontrivialLeftIdeals_iff {I : Submodule R A} :
    I ∈ nontrivialLeftIdeals R A ↔ IsLeftIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl

@[simp, grind =] theorem mem_nontrivialRightIdeals_iff {I : Submodule R A} :
    I ∈ nontrivialRightIdeals R A ↔ IsRightIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl

@[simp, grind =] theorem mem_nontrivialTwoSidedIdeals_iff {I : Submodule R A} :
    I ∈ nontrivialTwoSidedIdeals R A ↔ IsTwoSidedIdealSubmodule R I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl
end IdealSubmodules

section IdealSubmodulesEquiv
variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
  [Module R A] [Module R B]

theorem isLeftIdealSubmodule_map_iff (e : A ≃ₙₐ[R] B) (I : Submodule R A) :
    IsLeftIdealSubmodule R (I.map (toLinearEquiv e).toLinearMap) ↔ IsLeftIdealSubmodule R I :=
  ⟨fun hI a x hx ↦ by
      rcases Submodule.mem_map.mp (hI (e a) (e x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
        with ⟨y, hy, hyEq⟩
      exact (e.injective (by simpa [map_mul] using hyEq) : y = a * x) ▸ hy,
    fun hI b y hy ↦ by
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨e.symm b * x, hI (e.symm b) x hx, by simp [map_mul]⟩⟩

theorem isRightIdealSubmodule_map_iff (e : A ≃ₙₐ[R] B) (I : Submodule R A) :
    IsRightIdealSubmodule R (I.map (toLinearEquiv e).toLinearMap) ↔ IsRightIdealSubmodule R I :=
  ⟨fun hI x hx a ↦ by
      rcases Submodule.mem_map.mp (hI (e x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) (e a))
        with ⟨y, hy, hyEq⟩
      exact (e.injective (by simpa [map_mul] using hyEq) : y = x * a) ▸ hy,
    fun hI y hy b ↦ by
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨x * e.symm b, hI x hx (e.symm b), by simp [map_mul]⟩⟩

theorem isTwoSidedIdealSubmodule_map_iff (e : A ≃ₙₐ[R] B) (I : Submodule R A) :
    IsTwoSidedIdealSubmodule R (I.map (toLinearEquiv e).toLinearMap) ↔
      IsTwoSidedIdealSubmodule R I := by
  rw [isTwoSidedIdealSubmodule_iff, isTwoSidedIdealSubmodule_iff,
    isLeftIdealSubmodule_map_iff, isRightIdealSubmodule_map_iff]

/-- Transport of nontrivial left ideal submodules along `e : A ≃ₙₐ[R] B`. -/
@[expose] def nontrivialLeftIdealsEquiv (e : A ≃ₙₐ[R] B) :
    nontrivialLeftIdeals R A ≃ nontrivialLeftIdeals R B :=
  Equiv.subtypeEquiv (Submodule.orderIsoMapComap (toLinearEquiv e)).toEquiv fun _ ↦ by
    simp only [mem_nontrivialLeftIdeals_iff, OrderIso.coe_toEquiv, Submodule.orderIsoMapComap_apply,
      isLeftIdealSubmodule_map_iff, ne_eq, Submodule.map_eq_bot_iff, Submodule.map_eq_top_iff]

/-- Transport of nontrivial right ideal submodules along `e : A ≃ₙₐ[R] B`. -/
@[expose] def nontrivialRightIdealsEquiv (e : A ≃ₙₐ[R] B) :
    nontrivialRightIdeals R A ≃ nontrivialRightIdeals R B :=
  Equiv.subtypeEquiv (Submodule.orderIsoMapComap (toLinearEquiv e)).toEquiv fun _ ↦ by
    simp only [mem_nontrivialRightIdeals_iff, OrderIso.coe_toEquiv,
      Submodule.orderIsoMapComap_apply, isRightIdealSubmodule_map_iff, ne_eq,
      Submodule.map_eq_bot_iff, Submodule.map_eq_top_iff]

/-- Transport of nontrivial two-sided ideal submodules along `e : A ≃ₙₐ[R] B`. -/
@[expose] def nontrivialTwoSidedIdealsEquiv (e : A ≃ₙₐ[R] B) :
    nontrivialTwoSidedIdeals R A ≃ nontrivialTwoSidedIdeals R B :=
  Equiv.subtypeEquiv (Submodule.orderIsoMapComap (toLinearEquiv e)).toEquiv fun _ ↦ by
    simp only [mem_nontrivialTwoSidedIdeals_iff, OrderIso.coe_toEquiv,
      Submodule.orderIsoMapComap_apply, isTwoSidedIdealSubmodule_map_iff, ne_eq,
      Submodule.map_eq_bot_iff, Submodule.map_eq_top_iff]

@[simp, grind =] theorem nontrivialLeftIdealsEquiv_apply (e : A ≃ₙₐ[R] B)
    (I : nontrivialLeftIdeals R A) :
    (nontrivialLeftIdealsEquiv e I : Submodule R B) = I.val.map (toLinearEquiv e).toLinearMap := rfl

@[simp, grind =] theorem nontrivialRightIdealsEquiv_apply (e : A ≃ₙₐ[R] B)
    (I : nontrivialRightIdeals R A) :
    (nontrivialRightIdealsEquiv e I : Submodule R B) =
        I.val.map (toLinearEquiv e).toLinearMap := rfl

@[simp, grind =] theorem nontrivialTwoSidedIdealsEquiv_apply (e : A ≃ₙₐ[R] B)
    (I : nontrivialTwoSidedIdeals R A) :
    (nontrivialTwoSidedIdealsEquiv e I : Submodule R B) =
      I.val.map (toLinearEquiv e).toLinearMap := rfl

/-- Isomorphic algebras have the same extended cardinality of nontrivial left ideals. -/
theorem encard_nontrivialLeftIdeals_congr (e : A ≃ₙₐ[R] B) :
    (nontrivialLeftIdeals R A).encard = (nontrivialLeftIdeals R B).encard :=
  ENat.card_congr (nontrivialLeftIdealsEquiv e)

/-- Isomorphic algebras have the same extended cardinality of nontrivial right ideals. -/
theorem encard_nontrivialRightIdeals_congr (e : A ≃ₙₐ[R] B) :
    (nontrivialRightIdeals R A).encard = (nontrivialRightIdeals R B).encard :=
  ENat.card_congr (nontrivialRightIdealsEquiv e)

/-- Isomorphic algebras have the same extended cardinality of nontrivial two-sided ideals. -/
theorem encard_nontrivialTwoSidedIdeals_congr (e : A ≃ₙₐ[R] B) :
    (nontrivialTwoSidedIdeals R A).encard = (nontrivialTwoSidedIdeals R B).encard :=
  ENat.card_congr (nontrivialTwoSidedIdealsEquiv e)
end IdealSubmodulesEquiv

/-! ### Nonzero multiplication, simplicity, and left quasiunits -/

section Simple
/-- A magma with zero has nonzero multiplication if there exist `x, y` with `x * y ≠ 0`. -/
@[expose] def IsNonZeroMul (A : Type*) [Mul A] [Zero A] : Prop := ∃ x y : A, x * y ≠ 0

theorem isNonZeroMul_def (A : Type*) [Mul A] [Zero A] :
    IsNonZeroMul A = (∃ x y : A, x * y ≠ 0) := rfl

@[simp, grind =] theorem isNonZeroMul_iff (A : Type*) [Mul A] [Zero A] :
    IsNonZeroMul A ↔ ∃ x y : A, x * y ≠ 0 := Iff.rfl

/-- A non-unital `R`-algebra `A` is simple if its multiplication is nonzero and its only two-sided
ideal submodules are `⊥` and `⊤`. -/
@[expose] def IsSimple (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    Prop :=
  IsNonZeroMul A ∧ ∀ I : Submodule R A, IsTwoSidedIdealSubmodule R I → I = ⊥ ∨ I = ⊤

theorem isSimple_def (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    IsSimple R A =
      (IsNonZeroMul A ∧ ∀ I : Submodule R A, IsTwoSidedIdealSubmodule R I → I = ⊥ ∨ I = ⊤) := rfl

@[simp, grind =] theorem isSimple_iff (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] :
    IsSimple R A ↔
      IsNonZeroMul A ∧ ∀ I : Submodule R A, IsTwoSidedIdealSubmodule R I → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- Nonzero multiplication is invariant under non-unital algebra equivalence. -/
theorem isNonZeroMul_congr {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    IsNonZeroMul A ↔ IsNonZeroMul B :=
  ⟨fun ⟨x, y, h⟩ ↦ ⟨e x, e y, by rw [← map_mul e]; exact (map_ne_zero_iff e e.injective).mpr h⟩,
    fun ⟨x, y, h⟩ ↦ ⟨e.symm x, e.symm y,
      by rw [← map_mul e.symm]; exact (map_ne_zero_iff e.symm e.symm.injective).mpr h⟩⟩

/-- Simplicity of non-unital `R`-algebras is invariant under non-unital algebra equivalence. -/
theorem isSimple_congr {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Module R A] [Module R B] (e : A ≃ₙₐ[R] B) :
    IsSimple R A ↔ IsSimple R B := by
  let φ := Submodule.orderIsoMapComap (toLinearEquiv e)
  refine ⟨fun ⟨hm, hI⟩ ↦ ⟨(isNonZeroMul_congr e).mp hm, fun J hJ ↦ ?_⟩,
    fun ⟨hm, hJ⟩ ↦ ⟨(isNonZeroMul_congr e).mpr hm, fun I hI ↦ ?_⟩⟩
  · have hpre : IsTwoSidedIdealSubmodule R (φ.symm J) := by
      rw [← isTwoSidedIdealSubmodule_map_iff e]
      change IsTwoSidedIdealSubmodule R (φ (φ.symm J)); rwa [φ.apply_symm_apply]
    rcases hI _ hpre with h | h
    · exact Or.inl (by rw [← φ.apply_symm_apply J, h, map_bot])
    · exact Or.inr (by rw [← φ.apply_symm_apply J, h, map_top])
  · rcases hJ (φ I) ((isTwoSidedIdealSubmodule_map_iff e I).mpr hI) with h | h
    · exact Or.inl (by rw [← φ.symm_apply_apply I, h, map_bot])
    · exact Or.inr (by rw [← φ.symm_apply_apply I, h, map_top])

/-- A two-dimensional algebra over a field is simple iff it has no nontrivial two-sided ideals. -/
theorem isSimple_iff_nontrivialTwoSidedIdeals_eq_empty {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] (hdim : Module.finrank F A = 2) :
    IsSimple F A ↔ nontrivialTwoSidedIdeals F A = ∅ := by
  constructor
  · intro hS; ext I
    simp only [mem_nontrivialTwoSidedIdeals_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hI hb ht; rcases hS.2 I hI with rfl | rfl; exacts [hb rfl, ht rfl]
  · intro hempty
    have hno : ∀ I : Submodule F A, IsTwoSidedIdealSubmodule F I → I = ⊥ ∨ I = ⊤ := fun I hI ↦ by
      by_contra h; push Not at h
      exact (Set.ext_iff.mp hempty I).mp ⟨hI, h.1, h.2⟩
    refine ⟨?_, hno⟩
    by_contra hz; simp only [isNonZeroMul_iff, not_exists, not_not] at hz
    have hnt : Nontrivial A := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      have : Module.finrank F A = 0 := Module.finrank_zero_of_subsingleton; omega
    obtain ⟨v, hv⟩ := exists_ne (0 : A)
    let I : Submodule F A := Submodule.span F {v}
    have hI : IsTwoSidedIdealSubmodule F I :=
      ⟨fun a x _ ↦ by rw [hz a x]; exact I.zero_mem, fun x _ a ↦ by rw [hz x a]; exact I.zero_mem⟩
    rcases hno I hI with hb | ht
    · exact hv ((Submodule.mem_bot F).mp (hb ▸ Submodule.subset_span (Set.mem_singleton v)))
    · have h1 : Module.finrank F I = 1 := finrank_span_singleton hv
      have h2 : Module.finrank F I = 2 := by rw [ht, finrank_top, hdim]
      omega
end Simple

section LeftQuasiunits
variable {A : Type*} [NonUnitalNonAssocRing A]
/-- An element `e` is a left quasiunit if `e * (u * v) = (e * u) * v + u * (e * v) - u * v`. -/
@[expose] def IsLeftQuasiunit (e : A) : Prop :=
  ∀ u v : A, e * (u * v) = (e * u) * v + u * (e * v) - u * v

theorem isLeftQuasiunit_def (e : A) :
    IsLeftQuasiunit e = (∀ u v : A, e * (u * v) = (e * u) * v + u * (e * v) - u * v) := rfl

@[simp, grind =] theorem isLeftQuasiunit_iff (e : A) :
    IsLeftQuasiunit e ↔ ∀ u v : A, e * (u * v) = (e * u) * v + u * (e * v) - u * v := Iff.rfl

variable (A) in
/-- The set of left quasiunits of `A`. -/
@[expose] def leftQuasiunits : Set A := {e | IsLeftQuasiunit e}

variable (A) in
theorem leftQuasiunits_def : leftQuasiunits A = {e : A | IsLeftQuasiunit e} := rfl

@[simp, grind =] theorem mem_leftQuasiunits_iff (e : A) :
    e ∈ leftQuasiunits A ↔ IsLeftQuasiunit e := Iff.rfl
variable {R B : Type*} [NonUnitalNonAssocRing B] [SMul R A] [SMul R B]
theorem isLeftQuasiunit_map_iff (e : A ≃ₙₐ[R] B) (x : A) :
    IsLeftQuasiunit (e x) ↔ IsLeftQuasiunit x :=
  ⟨fun hx u v ↦ e.injective <| by
      have h := hx (e u) (e v)
      simp only [map_mul, map_add, map_sub, NonUnitalAlgEquiv.coe_toRingEquiv]; exact h,
    fun hx u v ↦ by
      simpa only [map_mul, map_add, map_sub, NonUnitalAlgEquiv.coe_toRingEquiv,
        NonUnitalAlgEquiv.apply_symm_apply] using congrArg e (hx (e.symm u) (e.symm v))⟩

/-- Transport of left quasiunits along `e : A ≃ₙₐ[R] B`. -/
@[expose] def leftQuasiunitsEquiv (e : A ≃ₙₐ[R] B) : leftQuasiunits A ≃ leftQuasiunits B :=
  Equiv.subtypeEquiv e.toEquiv fun x ↦ (isLeftQuasiunit_map_iff e x).symm

@[simp, grind =] theorem leftQuasiunitsEquiv_apply (e : A ≃ₙₐ[R] B) (x : leftQuasiunits A) :
    (leftQuasiunitsEquiv e x : B) = e x.val := rfl

@[simp, grind =] theorem leftQuasiunitsEquiv_symm_apply (e : A ≃ₙₐ[R] B) (y : leftQuasiunits B) :
    ((leftQuasiunitsEquiv e).symm y : A) = e.symm y.val := rfl

/-- Isomorphic non-unital rings have the same extended cardinality of left quasiunits. -/
theorem encard_leftQuasiunits_congr (e : A ≃ₙₐ[R] B) :
    (leftQuasiunits A).encard = (leftQuasiunits B).encard :=
  ENat.card_congr (leftQuasiunitsEquiv e)

/-- Existence of a left quasiunit is invariant under non-unital algebra equivalence. -/
theorem nonempty_leftQuasiunits_congr (e : A ≃ₙₐ[R] B) :
    (leftQuasiunits A).Nonempty ↔ (leftQuasiunits B).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e x, (isLeftQuasiunit_map_iff e x).mpr hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, (isLeftQuasiunit_map_iff e.symm y).mpr hy⟩⟩
end LeftQuasiunits

end NonAssocAlgebra

/-! ### Two-dimensional structure-constants algebras -/

namespace TwoDimAlgebra

/-- Eight structure constants defining a two-dimensional algebra multiplication on `R²` via
`eᵢ * eⱼ = α_{2i+j+1} e₁ + β_{2i+j+1} e₂`. -/
@[ext]
structure StructMatrix (R : Type*) where
  /-- First coordinate of `e₁ * e₁`. -/ α₁ : R
  /-- First coordinate of `e₁ * e₂`. -/ α₂ : R
  /-- First coordinate of `e₂ * e₁`. -/ α₃ : R
  /-- First coordinate of `e₂ * e₂`. -/ α₄ : R
  /-- Second coordinate of `e₁ * e₁`. -/ β₁ : R
  /-- Second coordinate of `e₁ * e₂`. -/ β₂ : R
  /-- Second coordinate of `e₂ * e₁`. -/ β₃ : R
  /-- Second coordinate of `e₂ * e₂`. -/ β₄ : R

/-- The Kronecker product vector `![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]`. -/
@[expose] def kronPairVec {R : Type*} [Mul R] (u v : Fin 2 → R) : Fin 4 → R :=
  ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]
section Kron
variable {R : Type*} [Mul R] (u v : Fin 2 → R)
theorem kronPairVec_def : kronPairVec u v = ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1] := rfl

@[simp, grind =] theorem kronPairVec_zero : kronPairVec u v 0 = u 0 * v 0 := rfl

@[simp, grind =] theorem kronPairVec_one : kronPairVec u v 1 = u 0 * v 1 := rfl

@[simp, grind =] theorem kronPairVec_two : kronPairVec u v 2 = u 1 * v 0 := rfl

@[simp, grind =] theorem kronPairVec_three : kronPairVec u v 3 = u 1 * v 1 := rfl
end Kron

namespace StructMatrix

/-- The zero structure-constants matrix. -/
@[expose] def zero (R : Type*) [Zero R] : StructMatrix R := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Zero structure-constants matrix instance on `StructMatrix R`. -/
instance instZero {R : Type*} [Zero R] : Zero (StructMatrix R) := ⟨zero R⟩

/-- The `2 × 4` matrix of structure constants of `M`. -/
@[expose] def toMatrix2x4 {R : Type*} (M : StructMatrix R) : Matrix (Fin 2) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => M.α₁ | 0, 1 => M.α₂ | 0, 2 => M.α₃ | 0, 3 => M.α₄
    | 1, 0 => M.β₁ | 1, 1 => M.β₂ | 1, 2 => M.β₃ | 1, 3 => M.β₄

/-- The two-dimensional non-associative algebra carrier associated to `M`. -/
@[ext]
structure Alg {R : Type*} (M : StructMatrix R) where
  /-- First coordinate with respect to `(e₁, e₂)`. -/ fst : R
  /-- Second coordinate with respect to `(e₁, e₂)`. -/ snd : R

/-- Construct an element of `M.Alg` from coordinates `(x, y)`. -/
@[expose] def mkVec {R : Type*} (M : StructMatrix R) (x y : R) : M.Alg := ⟨x, y⟩

/-- Coordinate vector `![u.fst, u.snd]` of an element `u : M.Alg`. -/
@[expose] def coords {R : Type*} (M : StructMatrix R) (u : M.Alg) : Fin 2 → R := ![u.fst, u.snd]

/-- First standard basis vector `(1, 0)` of `M.Alg`. -/
@[expose] def e₁ {R : Type*} [Zero R] [One R] (M : StructMatrix R) : M.Alg := M.mkVec 1 0

/-- Second standard basis vector `(0, 1)` of `M.Alg`. -/
@[expose] def e₂ {R : Type*} [Zero R] [One R] (M : StructMatrix R) : M.Alg := M.mkVec 0 1

section BasicAPI
variable {R : Type*} (M : StructMatrix R)
@[simp, grind =] theorem toMatrix2x4_0_0 : M.toMatrix2x4 0 0 = M.α₁ := rfl

@[simp, grind =] theorem toMatrix2x4_0_1 : M.toMatrix2x4 0 1 = M.α₂ := rfl

@[simp, grind =] theorem toMatrix2x4_0_2 : M.toMatrix2x4 0 2 = M.α₃ := rfl

@[simp, grind =] theorem toMatrix2x4_0_3 : M.toMatrix2x4 0 3 = M.α₄ := rfl

@[simp, grind =] theorem toMatrix2x4_1_0 : M.toMatrix2x4 1 0 = M.β₁ := rfl

@[simp, grind =] theorem toMatrix2x4_1_1 : M.toMatrix2x4 1 1 = M.β₂ := rfl

@[simp, grind =] theorem toMatrix2x4_1_2 : M.toMatrix2x4 1 2 = M.β₃ := rfl

@[simp, grind =] theorem toMatrix2x4_1_3 : M.toMatrix2x4 1 3 = M.β₄ := rfl

@[simp, grind =] theorem mkVec_fst (x y : R) : (M.mkVec x y).fst = x := rfl

@[simp, grind =] theorem mkVec_snd (x y : R) : (M.mkVec x y).snd = y := rfl

@[simp, grind =] theorem coords_zero (u : M.Alg) : M.coords u 0 = u.fst := rfl

@[simp, grind =] theorem coords_one (u : M.Alg) : M.coords u 1 = u.snd := rfl

@[simp, grind =] theorem e₁_fst [Zero R] [One R] : M.e₁.fst = 1 := rfl

@[simp, grind =] theorem e₁_snd [Zero R] [One R] : M.e₁.snd = 0 := rfl

@[simp, grind =] theorem e₂_fst [Zero R] [One R] : M.e₂.fst = 0 := rfl

@[simp, grind =] theorem e₂_snd [Zero R] [One R] : M.e₂.snd = 1 := rfl
end BasicAPI

section CommRing
variable {R : Type*} [CommRing R] (M : StructMatrix R)

/-- Zero element of `M.Alg`. -/
instance instZeroAlg : Zero M.Alg := ⟨⟨0, 0⟩⟩

/-- Inhabited instance on `M.Alg`. -/
instance instInhabitedAlg : Inhabited M.Alg := ⟨0⟩

/-- Addition on `M.Alg`. -/
instance instAddAlg : Add M.Alg := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

/-- Negation on `M.Alg`. -/
instance instNegAlg : Neg M.Alg := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

/-- Subtraction on `M.Alg`. -/
instance instSubAlg : Sub M.Alg := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

/-- Bilinear multiplication on `M.Alg` determined by `M`. -/
instance instMulAlg : Mul M.Alg :=
  ⟨fun u v ↦
    ⟨M.α₁ * (u.fst * v.fst) + M.α₂ * (u.fst * v.snd) +
      M.α₃ * (u.snd * v.fst) + M.α₄ * (u.snd * v.snd),
     M.β₁ * (u.fst * v.fst) + M.β₂ * (u.fst * v.snd) +
      M.β₃ * (u.snd * v.fst) + M.β₄ * (u.snd * v.snd)⟩⟩

/-- Scalar multiplication by `R` on `M.Alg`. -/
instance instSMulAlg : SMul R M.Alg := ⟨fun r u ↦ ⟨r * u.fst, r * u.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : M.Alg).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : M.Alg).snd = 0 := rfl

@[simp, grind =] theorem add_fst (u v : M.Alg) : (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =] theorem add_snd (u v : M.Alg) : (u + v).snd = u.snd + v.snd := rfl

@[simp, grind =] theorem neg_fst (u : M.Alg) : (-u).fst = -u.fst := rfl

@[simp, grind =] theorem neg_snd (u : M.Alg) : (-u).snd = -u.snd := rfl

@[simp, grind =] theorem sub_fst (u v : M.Alg) : (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =] theorem sub_snd (u v : M.Alg) : (u - v).snd = u.snd - v.snd := rfl

@[simp, grind =] theorem smul_fst (r : R) (u : M.Alg) : (r • u).fst = r * u.fst := rfl

@[simp, grind =] theorem smul_snd (r : R) (u : M.Alg) : (r • u).snd = r * u.snd := rfl

@[simp, grind =] theorem mul_fst (u v : M.Alg) :
    (u * v).fst = M.α₁ * (u.fst * v.fst) + M.α₂ * (u.fst * v.snd) +
      M.α₃ * (u.snd * v.fst) + M.α₄ * (u.snd * v.snd) := rfl

@[simp, grind =] theorem mul_snd (u v : M.Alg) :
    (u * v).snd = M.β₁ * (u.fst * v.fst) + M.β₂ * (u.fst * v.snd) +
      M.β₃ * (u.snd * v.fst) + M.β₄ * (u.snd * v.snd) := rfl

/-- Non-unital non-associative ring structure on `M.Alg`. -/
instance instNonUnitalNonAssocRingAlg : NonUnitalNonAssocRing M.Alg where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec; zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp

/-- `R`-module structure on `M.Alg`. -/
instance instModuleAlg : Module R M.Alg where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Left scalar associativity on `M.Alg`. -/
instance instIsScalarTowerAlg : IsScalarTower R M.Alg M.Alg where
  smul_assoc _ _ _ := by ext <;> simp <;> ring

/-- Right scalar commutativity on `M.Alg`. -/
instance instSMulCommClassAlg : SMulCommClass R M.Alg M.Alg where
  smul_comm _ _ _ := by ext <;> simp <;> ring

/-- `M.Alg` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivialAlg [Nontrivial R] : Nontrivial M.Alg :=
  ⟨⟨M.e₁, 0, by simp [Alg.ext_iff]⟩⟩

@[simp, grind =] theorem e₁_mul_e₁ : M.e₁ * M.e₁ = M.mkVec M.α₁ M.β₁ := by ext <;> simp

@[simp, grind =] theorem e₁_mul_e₂ : M.e₁ * M.e₂ = M.mkVec M.α₂ M.β₂ := by ext <;> simp

@[simp, grind =] theorem e₂_mul_e₁ : M.e₂ * M.e₁ = M.mkVec M.α₃ M.β₃ := by ext <;> simp

@[simp, grind =] theorem e₂_mul_e₂ : M.e₂ * M.e₂ = M.mkVec M.α₄ M.β₄ := by ext <;> simp

/-- Matrix-vector formula for multiplication in `M.Alg`. -/
theorem coords_mul_eq_toMatrix2x4_mulVec (u v : M.Alg) :
    M.coords (u * v) = M.toMatrix2x4.mulVec (kronPairVec (M.coords u) (M.coords v)) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, coords, kronPairVec]

/-- The standard `R`-basis `(e₁, e₂)` of `M.Alg`. -/
@[expose] noncomputable def stdBasis : Module.Basis (Fin 2) R M.Alg :=
  Module.Basis.ofEquivFun
    { toFun := M.coords, invFun := fun f ↦ M.mkVec (f 0) (f 1)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =] theorem stdBasis_zero : M.stdBasis 0 = M.e₁ := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]

@[simp, grind =] theorem stdBasis_one : M.stdBasis 1 = M.e₂ := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]

@[simp, grind =] theorem stdBasis_repr_zero (u : M.Alg) : M.stdBasis.repr u 0 = u.fst := rfl

@[simp, grind =] theorem stdBasis_repr_one (u : M.Alg) : M.stdBasis.repr u 1 = u.snd := rfl

/-- `M.Alg` has nonzero multiplication iff at least one structure constant is nonzero. -/
theorem isNonZeroMul_alg_iff :
    NonAssocAlgebra.IsNonZeroMul M.Alg ↔
      M.α₁ ≠ 0 ∨ M.α₂ ≠ 0 ∨ M.α₃ ≠ 0 ∨ M.α₄ ≠ 0 ∨
        M.β₁ ≠ 0 ∨ M.β₂ ≠ 0 ∨ M.β₃ ≠ 0 ∨ M.β₄ ≠ 0 := by
  rw [← not_iff_not, NonAssocAlgebra.isNonZeroMul_iff]; push Not
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ _ _ ↦ by
      ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]⟩
  have h1 := h M.e₁ M.e₁; have h2 := h M.e₁ M.e₂; have h3 := h M.e₂ M.e₁; have h4 := h M.e₂ M.e₂
  simp only [e₁_mul_e₁, e₁_mul_e₂, e₂_mul_e₁, e₂_mul_e₂, Alg.ext_iff, mkVec_fst, mkVec_snd,
    zero_fst, zero_snd] at h1 h2 h3 h4
  exact ⟨h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2⟩

/-- Multiplication on `M.Alg` is commutative iff `M.α₂ = M.α₃` and `M.β₂ = M.β₃`. -/
theorem isCommutative_alg_iff :
    (∀ u v : M.Alg, u * v = v * u) ↔ M.α₂ = M.α₃ ∧ M.β₂ = M.β₃ :=
  ⟨fun hc ↦ ⟨by simpa using congrArg Alg.fst (hc M.e₁ M.e₂),
      by simpa using congrArg Alg.snd (hc M.e₁ M.e₂)⟩,
    fun ⟨hα, hβ⟩ _ _ ↦ by ext <;> simp [hα, hβ] <;> ring⟩

/-- The vertical line submodule `R · e₂` in `M.Alg`. -/
@[expose] def spanE2 : Submodule R M.Alg := Submodule.span R {M.e₂}

/-- The sloped line submodule `R · (1, y)` in `M.Alg`. -/
@[expose] def spanVec (y : R) : Submodule R M.Alg := Submodule.span R {M.mkVec 1 y}

@[simp, grind =] theorem mem_spanE2_iff (u : M.Alg) : u ∈ M.spanE2 ↔ u.fst = 0 := by
  rw [spanE2, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, hr⟩ ↦ by rw [← hr]; simp, fun h ↦ ⟨u.snd, by ext <;> simp [h]⟩⟩

@[simp, grind =] theorem mem_spanVec_iff (y : R) (u : M.Alg) :
    u ∈ M.spanVec y ↔ u.snd = y * u.fst := by
  rw [spanVec, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, hr⟩ ↦ by rw [← hr]; simp [mul_comm],
    fun h ↦ ⟨u.fst, by ext <;> simp [h, mul_comm]⟩⟩

theorem spanE2_ne_bot [Nontrivial R] : M.spanE2 ≠ ⊥ := fun h ↦
  one_ne_zero (congrArg Alg.snd ((Submodule.mem_bot R).mp (h ▸ (by simp : M.e₂ ∈ M.spanE2))))

theorem spanE2_ne_top [Nontrivial R] : M.spanE2 ≠ ⊤ := fun h ↦
  one_ne_zero ((mem_spanE2_iff M M.e₁).mp (h ▸ Submodule.mem_top))

theorem spanVec_ne_bot [Nontrivial R] (y : R) : M.spanVec y ≠ ⊥ := fun h ↦
  one_ne_zero (congrArg Alg.fst
    ((Submodule.mem_bot R).mp (h ▸ (by simp : M.mkVec 1 y ∈ M.spanVec y))))

theorem spanVec_ne_top [Nontrivial R] (y : R) : M.spanVec y ≠ ⊤ := fun h ↦ by
  have hmem : M.e₂ ∈ M.spanVec y := h ▸ Submodule.mem_top; simp at hmem

theorem spanE2_ne_spanVec [Nontrivial R] (y : R) : M.spanE2 ≠ M.spanVec y := fun h ↦ by
  have hmem : M.e₂ ∈ M.spanVec y := h ▸ (by simp); simp at hmem

theorem spanVec_injective : Function.Injective M.spanVec := fun y₁ y₂ h ↦ by
  have hmem : M.mkVec 1 y₁ ∈ M.spanVec y₂ := h ▸ (by simp); simpa using hmem

/-- First component of the left trace vector `tr(L_{e₁}) = α₁ + β₂`. -/
@[expose] def leftTrace₁ : R := M.α₁ + M.β₂

/-- Second component of the left trace vector `tr(L_{e₂}) = α₃ + β₄`. -/
@[expose] def leftTrace₂ : R := M.α₃ + M.β₄

/-- First component of the right trace vector `tr(R_{e₁}) = α₁ + β₃`. -/
@[expose] def rightTrace₁ : R := M.α₁ + M.β₃

/-- Second component of the right trace vector `tr(R_{e₂}) = α₂ + β₄`. -/
@[expose] def rightTrace₂ : R := M.α₂ + M.β₄

/-- Determinant of the `2 × 2` matrix formed by the left and right trace vectors. -/
@[expose] def traceDet : R := M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁

theorem leftTrace₁_def : M.leftTrace₁ = M.α₁ + M.β₂ := rfl

theorem leftTrace₂_def : M.leftTrace₂ = M.α₃ + M.β₄ := rfl

theorem rightTrace₁_def : M.rightTrace₁ = M.α₁ + M.β₃ := rfl

theorem rightTrace₂_def : M.rightTrace₂ = M.α₂ + M.β₄ := rfl

theorem traceDet_def :
    M.traceDet = M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ := rfl
end CommRing

/-! ### Field-level dimension, one-dimensional subspaces, and abstract basis bridge -/

section Field
variable {F : Type*} [Field F] (M : StructMatrix F)

/-- Every structure-constants algebra `M.Alg` over a field `F` has dimension `2`. -/
theorem finrank_alg : Module.finrank F M.Alg = 2 := by
  rw [Module.finrank_eq_card_basis M.stdBasis, Fintype.card_fin]

theorem finrank_spanE2 : Module.finrank F M.spanE2 = 1 :=
  finrank_span_singleton (by simp [Alg.ext_iff])

theorem finrank_spanVec (y : F) : Module.finrank F (M.spanVec y) = 1 :=
  finrank_span_singleton (by simp [Alg.ext_iff])

/-- Any proper nonzero subspace of `M.Alg` over a field `F` has dimension `1`. -/
theorem finrank_eq_one_of_ne_bot_of_ne_top {I : Submodule F M.Alg} (hb : I ≠ ⊥) (ht : I ≠ ⊤) :
    Module.finrank F I = 1 := by
  have : Module.Finite F M.Alg := Module.Finite.of_basis M.stdBasis
  have hpos : 0 < Module.finrank F I := Module.finrank_pos_iff_exists_ne_zero.mpr <| by
    obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    exact ⟨⟨v, hvI⟩, by simpa using hv0⟩
  have hlt : Module.finrank F I < Module.finrank F M.Alg := Submodule.finrank_lt ht
  rw [M.finrank_alg] at hlt; omega

/-- Every one-dimensional subspace of `M.Alg` over a field `F` is `M.spanE2` or `M.spanVec y`. -/
theorem eq_spanE2_or_spanVec_of_finrank_eq_one {I : Submodule F M.Alg}
    (hI : Module.finrank F I = 1) : I = M.spanE2 ∨ ∃ y : F, I = M.spanVec y := by
  have : Module.Finite F M.Alg := Module.Finite.of_basis M.stdBasis
  have hne : I ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hI; omega
  obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hEq : Submodule.span F {v} = I := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem v I).mpr hvI) (by rw [finrank_span_singleton hv0, hI])
  by_cases hfst : v.fst = 0
  · left; have hsnd : v.snd ≠ 0 := fun h ↦ hv0 (by ext <;> assumption)
    rw [← hEq]; ext u; rw [mem_spanE2_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, hr⟩ ↦ by rw [← hr]; simp [hfst],
      fun hu ↦ ⟨u.snd * v.snd⁻¹, by ext <;> simp [hfst, hu, inv_mul_cancel_right₀ hsnd]⟩⟩
  · right; refine ⟨v.fst⁻¹ * v.snd, ?_⟩
    rw [← hEq]; ext u; rw [mem_spanVec_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨_, hr⟩ ↦ by rw [← hr]; simp only [smul_fst, smul_snd]; field_simp [hfst],
      fun hu ↦ ⟨u.fst * v.fst⁻¹, by
        ext; · simp [mul_assoc, inv_mul_cancel₀ hfst]
        · simp only [smul_snd, hu]; field_simp [hfst]⟩⟩

/-- Structure-constants matrix of a two-dimensional algebra `A` in a basis `b`. -/
@[expose] noncomputable def ofBasis {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    (b : Module.Basis (Fin 2) F A) : StructMatrix F where
  α₁ := b.repr (b 0 * b 0) 0; α₂ := b.repr (b 0 * b 1) 0
  α₃ := b.repr (b 1 * b 0) 0; α₄ := b.repr (b 1 * b 1) 0
  β₁ := b.repr (b 0 * b 0) 1; β₂ := b.repr (b 0 * b 1) 1
  β₃ := b.repr (b 1 * b 0) 1; β₄ := b.repr (b 1 * b 1) 1

section OfBasisEquiv
variable {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] (b : Module.Basis (Fin 2) F A)
/-- The canonical non-unital algebra equivalence `A ≃ₙₐ[F] (ofBasis b).Alg`. -/
@[expose] noncomputable def ofBasisAlgEquiv : A ≃ₙₐ[F] (ofBasis b).Alg where
  toFun a := ⟨b.repr a 0, b.repr a 1⟩
  invFun u := u.fst • b 0 + u.snd • b 1
  left_inv a := by have h := b.sum_repr a; rwa [Fin.sum_univ_two] at h
  right_inv _ := by ext <;> simp [map_add, map_smul, Module.Basis.repr_self]
  map_mul' x y := by
    have hx := b.sum_repr x; rw [Fin.sum_univ_two] at hx
    have hy := b.sum_repr y; rw [Fin.sum_univ_two] at hy
    conv_lhs => rw [← hx, ← hy]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ext
    · change _ = (ofBasis b).α₁ * _ + (ofBasis b).α₂ * _ + (ofBasis b).α₃ * _ + (ofBasis b).α₄ * _
      simp only [ofBasis]; ring
    · change _ = (ofBasis b).β₁ * _ + (ofBasis b).β₂ * _ + (ofBasis b).β₃ * _ + (ofBasis b).β₄ * _
      simp only [ofBasis]; ring
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem ofBasisAlgEquiv_apply_fst (a : A) :
    (ofBasisAlgEquiv b a).fst = b.repr a 0 := rfl

@[simp, grind =] theorem ofBasisAlgEquiv_apply_snd (a : A) :
    (ofBasisAlgEquiv b a).snd = b.repr a 1 := rfl

@[simp, grind =] theorem ofBasisAlgEquiv_symm_apply (u : (ofBasis b).Alg) :
    (ofBasisAlgEquiv b).symm u = u.fst • b 0 + u.snd • b 1 := rfl
end OfBasisEquiv
end Field
end StructMatrix

/-- Every two-dimensional non-associative algebra over a field `F` is isomorphic to `M.Alg` for
some structure-constants matrix `M : StructMatrix F`. -/
theorem exists_algEquiv_structMatrix {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (hdim : Module.finrank F A = 2) :
    ∃ M : StructMatrix F, Nonempty (A ≃ₙₐ[F] M.Alg) := by
  have : Module.Finite F A := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) F A := Module.finBasisOfFinrankEq F A hdim
  exact ⟨StructMatrix.ofBasis b, ⟨StructMatrix.ofBasisAlgEquiv b⟩⟩

/-! ### Explicit `GL (Fin 2) F` constructor, `changeBasis`, and trace covariance -/

section GL2
variable {F : Type*} [Field F]

/-- Construct an element of `GL (Fin 2) F` from four entries with `a * d - b * c ≠ 0`. -/
@[expose] def gl2Mk (a b c d : F) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) F where
  val := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
  inv := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => d * (a * d - b * c)⁻¹ | 0, 1 => -b * (a * d - b * c)⁻¹
    | 1, 0 => -c * (a * d - b * c)⁻¹ | 1, 1 => a * (a * d - b * c)⁻¹
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true]
    · trans (a * d - b * c) * (a * d - b * c)⁻¹; · ring
      exact mul_inv_cancel₀ hdet
    · ring
    · ring
    · trans (a * d - b * c) * (a * d - b * c)⁻¹; · ring
      exact mul_inv_cancel₀ hdet
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true]
    · trans (a * d - b * c) * (a * d - b * c)⁻¹; · ring
      exact mul_inv_cancel₀ hdet
    · ring
    · ring
    · trans (a * d - b * c) * (a * d - b * c)⁻¹; · ring
      exact mul_inv_cancel₀ hdet

section GL2Entries
variable (a b c d : F) (hdet : a * d - b * c ≠ 0)
@[simp, grind =] theorem gl2Mk_0_0 : (gl2Mk a b c d hdet) 0 0 = a := rfl

@[simp, grind =] theorem gl2Mk_0_1 : (gl2Mk a b c d hdet) 0 1 = b := rfl

@[simp, grind =] theorem gl2Mk_1_0 : (gl2Mk a b c d hdet) 1 0 = c := rfl

@[simp, grind =] theorem gl2Mk_1_1 : (gl2Mk a b c d hdet) 1 1 = d := rfl

@[simp, grind =] theorem gl2Mk_inv_0_0 : (gl2Mk a b c d hdet)⁻¹ 0 0 = d * (a * d - b * c)⁻¹ := rfl

@[simp, grind =] theorem gl2Mk_inv_0_1 : (gl2Mk a b c d hdet)⁻¹ 0 1 = -b * (a * d - b * c)⁻¹ := rfl

@[simp, grind =] theorem gl2Mk_inv_1_0 : (gl2Mk a b c d hdet)⁻¹ 1 0 = -c * (a * d - b * c)⁻¹ := rfl

@[simp, grind =] theorem gl2Mk_inv_1_1 : (gl2Mk a b c d hdet)⁻¹ 1 1 = a * (a * d - b * c)⁻¹ := rfl
end GL2Entries

private theorem gl2_det_ne_zero (g : GL (Fin 2) F) : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero g

private theorem gl2_eq_gl2Mk (g : GL (Fin 2) F) :
    g = gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl2_det_ne_zero g) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise identities for `g * g⁻¹ = 1` in `GL (Fin 2) F`. -/
theorem gl2_mul_inv_entries (g : GL (Fin 2) F) :
    (g 0 0 * g⁻¹ 0 0 + g 0 1 * g⁻¹ 1 0 = 1) ∧ (g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0) ∧
    (g 1 0 * g⁻¹ 0 0 + g 1 1 * g⁻¹ 1 0 = 0) ∧ (g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1) :=
  ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.mul_inv 0) 0,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.mul_inv 0) 1,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.mul_inv 1) 0,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.mul_inv 1) 1⟩

/-- Entrywise identities for `g⁻¹ * g = 1` in `GL (Fin 2) F`. -/
theorem gl2_inv_mul_entries (g : GL (Fin 2) F) :
    (g⁻¹ 0 0 * g 0 0 + g⁻¹ 0 1 * g 1 0 = 1) ∧ (g⁻¹ 0 0 * g 0 1 + g⁻¹ 0 1 * g 1 1 = 0) ∧
    (g⁻¹ 1 0 * g 0 0 + g⁻¹ 1 1 * g 1 0 = 0) ∧ (g⁻¹ 1 0 * g 0 1 + g⁻¹ 1 1 * g 1 1 = 1) :=
  ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.inv_mul 0) 0,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.inv_mul 0) 1,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.inv_mul 1) 0,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.inv_mul 1) 1⟩

namespace StructMatrix

/-- Change of basis of `M` by `g : GL (Fin 2) F`, with new basis
`e'₁ = g 0 0 • e₁ + g 1 0 • e₂`, `e'₂ = g 0 1 • e₁ + g 1 1 • e₂`. -/
@[expose] def changeBasis (M : StructMatrix F) (g : GL (Fin 2) F) : StructMatrix F :=
  let e'₁ : M.Alg := M.mkVec (g 0 0) (g 1 0); let e'₂ : M.Alg := M.mkVec (g 0 1) (g 1 1)
  let p₁₁ := e'₁ * e'₁; let p₁₂ := e'₁ * e'₂; let p₂₁ := e'₂ * e'₁; let p₂₂ := e'₂ * e'₂
  { α₁ := g⁻¹ 0 0 * p₁₁.fst + g⁻¹ 0 1 * p₁₁.snd, α₂ := g⁻¹ 0 0 * p₁₂.fst + g⁻¹ 0 1 * p₁₂.snd
    α₃ := g⁻¹ 0 0 * p₂₁.fst + g⁻¹ 0 1 * p₂₁.snd, α₄ := g⁻¹ 0 0 * p₂₂.fst + g⁻¹ 0 1 * p₂₂.snd
    β₁ := g⁻¹ 1 0 * p₁₁.fst + g⁻¹ 1 1 * p₁₁.snd, β₂ := g⁻¹ 1 0 * p₁₂.fst + g⁻¹ 1 1 * p₁₂.snd
    β₃ := g⁻¹ 1 0 * p₂₁.fst + g⁻¹ 1 1 * p₂₁.snd, β₄ := g⁻¹ 1 0 * p₂₂.fst + g⁻¹ 1 1 * p₂₂.snd }

/-- The non-unital algebra equivalence `M.Alg ≃ₙₐ[F] (M.changeBasis g).Alg` induced by `g`. -/
@[expose] def changeBasisAlgEquiv (M : StructMatrix F) (g : GL (Fin 2) F) :
    M.Alg ≃ₙₐ[F] (M.changeBasis g).Alg where
  toFun u := ⟨g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd, g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd⟩
  invFun v := ⟨g 0 0 * v.fst + g 0 1 * v.snd, g 1 0 * v.fst + g 1 1 * v.snd⟩
  left_inv u := by
    obtain ⟨h00, h01, h10, h11⟩ := gl2_mul_inv_entries g
    ext; · dsimp; linear_combination u.fst * h00 + u.snd * h01
    · dsimp; linear_combination u.fst * h10 + u.snd * h11
  right_inv v := by
    obtain ⟨h00, h01, h10, h11⟩ := gl2_inv_mul_entries g
    ext; · dsimp; linear_combination v.fst * h00 + v.snd * h01
    · dsimp; linear_combination v.fst * h10 + v.snd * h11
  map_mul' u v := by
    obtain ⟨h00, h01, h10, h11⟩ := gl2_mul_inv_entries g
    set u'₀ := g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd; set u'₁ := g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd
    set v'₀ := g⁻¹ 0 0 * v.fst + g⁻¹ 0 1 * v.snd; set v'₁ := g⁻¹ 1 0 * v.fst + g⁻¹ 1 1 * v.snd
    have hu0 : u.fst = g 0 0 * u'₀ + g 0 1 * u'₁ := by
      dsimp only [u'₀, u'₁]; linear_combination -(u.fst * h00 + u.snd * h01)
    have hu1 : u.snd = g 1 0 * u'₀ + g 1 1 * u'₁ := by
      dsimp only [u'₀, u'₁]; linear_combination -(u.fst * h10 + u.snd * h11)
    have hv0 : v.fst = g 0 0 * v'₀ + g 0 1 * v'₁ := by
      dsimp only [v'₀, v'₁]; linear_combination -(v.fst * h00 + v.snd * h01)
    have hv1 : v.snd = g 1 0 * v'₀ + g 1 1 * v'₁ := by
      dsimp only [v'₀, v'₁]; linear_combination -(v.fst * h10 + v.snd * h11)
    ext
    · change _ = (M.changeBasis g).α₁ * (u'₀ * v'₀) + (M.changeBasis g).α₂ * (u'₀ * v'₁) +
        (M.changeBasis g).α₃ * (u'₁ * v'₀) + (M.changeBasis g).α₄ * (u'₁ * v'₁)
      simp only [changeBasis, mul_fst, mul_snd, mkVec_fst, mkVec_snd, hu0, hu1, hv0, hv1]; ring
    · change _ = (M.changeBasis g).β₁ * (u'₀ * v'₀) + (M.changeBasis g).β₂ * (u'₀ * v'₁) +
        (M.changeBasis g).β₃ * (u'₁ * v'₀) + (M.changeBasis g).β₄ * (u'₁ * v'₁)
      simp only [changeBasis, mul_fst, mul_snd, mkVec_fst, mkVec_snd, hu0, hu1, hv0, hv1]; ring
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

@[simp, grind =] theorem changeBasisAlgEquiv_apply_fst (M : StructMatrix F) (g : GL (Fin 2) F)
    (u : M.Alg) : (M.changeBasisAlgEquiv g u).fst = g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd := rfl

@[simp, grind =] theorem changeBasisAlgEquiv_apply_snd (M : StructMatrix F) (g : GL (Fin 2) F)
    (u : M.Alg) : (M.changeBasisAlgEquiv g u).snd = g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd := rfl

@[simp, grind =] theorem changeBasisAlgEquiv_symm_apply_fst (M : StructMatrix F) (g : GL (Fin 2) F)
    (v : (M.changeBasis g).Alg) :
    ((M.changeBasisAlgEquiv g).symm v).fst = g 0 0 * v.fst + g 0 1 * v.snd := rfl

@[simp, grind =] theorem changeBasisAlgEquiv_symm_apply_snd (M : StructMatrix F) (g : GL (Fin 2) F)
    (v : (M.changeBasis g).Alg) :
    ((M.changeBasisAlgEquiv g).symm v).snd = g 1 0 * v.fst + g 1 1 * v.snd := rfl

private theorem eq_changeBasis_of_algEquiv {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (g : GL (Fin 2) F) (he1 : M.mkVec (g 0 0) (g 1 0) = e.symm N.e₁)
    (he2 : M.mkVec (g 0 1) (g 1 1) = e.symm N.e₂)
    (hfwd : ∀ u : M.Alg, g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd = (e u).fst ∧
      g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd = (e u).snd) : M.changeBasis g = N := by
  ext
  · simpa [changeBasis, he1, map_mul] using (hfwd (e.symm N.e₁ * e.symm N.e₁)).1
  · simpa [changeBasis, he1, he2, map_mul] using (hfwd (e.symm N.e₁ * e.symm N.e₂)).1
  · simpa [changeBasis, he1, he2, map_mul] using (hfwd (e.symm N.e₂ * e.symm N.e₁)).1
  · simpa [changeBasis, he2, map_mul] using (hfwd (e.symm N.e₂ * e.symm N.e₂)).1
  · simpa [changeBasis, he1, map_mul] using (hfwd (e.symm N.e₁ * e.symm N.e₁)).2
  · simpa [changeBasis, he1, he2, map_mul] using (hfwd (e.symm N.e₁ * e.symm N.e₂)).2
  · simpa [changeBasis, he1, he2, map_mul] using (hfwd (e.symm N.e₂ * e.symm N.e₁)).2
  · simpa [changeBasis, he2, map_mul] using (hfwd (e.symm N.e₂ * e.symm N.e₂)).2

/-- The identity matrix acts trivially on structure-constants matrices. -/
@[simp, grind =] theorem changeBasis_one (M : StructMatrix F) : M.changeBasis 1 = M := by
  ext <;> simp [changeBasis]

/-- `changeBasis` is a right action of `GL (Fin 2) F` on `StructMatrix F`. -/
theorem changeBasis_mul (M : StructMatrix F) (g h : GL (Fin 2) F) :
    (M.changeBasis g).changeBasis h = M.changeBasis (g * h) := by
  symm
  refine eq_changeBasis_of_algEquiv
    ((M.changeBasisAlgEquiv g).trans ((M.changeBasis g).changeBasisAlgEquiv h)) (g * h)
    (by ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) fun u ↦ ?_
  have h00 : (g * h)⁻¹ 0 0 = h⁻¹ 0 0 * g⁻¹ 0 0 + h⁻¹ 0 1 * g⁻¹ 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (g * h)⁻¹ 0 1 = h⁻¹ 0 0 * g⁻¹ 0 1 + h⁻¹ 0 1 * g⁻¹ 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (g * h)⁻¹ 1 0 = h⁻¹ 1 0 * g⁻¹ 0 0 + h⁻¹ 1 1 * g⁻¹ 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (g * h)⁻¹ 1 1 = h⁻¹ 1 0 * g⁻¹ 0 1 + h⁻¹ 1 1 * g⁻¹ 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨by simp only [NonUnitalAlgEquiv.trans_apply, changeBasisAlgEquiv_apply_fst,
      changeBasisAlgEquiv_apply_snd, h00, h01]; ring,
    by simp only [NonUnitalAlgEquiv.trans_apply, changeBasisAlgEquiv_apply_fst,
      changeBasisAlgEquiv_apply_snd, h10, h11]; ring⟩

/-- Two structure-constants algebras `M.Alg` and `N.Alg` over a field `F` are isomorphic iff
`N = M.changeBasis g` for some `g : GL (Fin 2) F`. -/
theorem nonempty_algEquiv_iff_exists_changeBasis (M N : StructMatrix F) :
    Nonempty (M.Alg ≃ₙₐ[F] N.Alg) ↔ ∃ g : GL (Fin 2) F, M.changeBasis g = N := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ ⟨M.changeBasisAlgEquiv g⟩⟩
  let A : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (e.symm N.e₁).fst | 0, 1 => (e.symm N.e₂).fst
    | 1, 0 => (e.symm N.e₁).snd | 1, 1 => (e.symm N.e₂).snd
  let B : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (e M.e₁).fst | 0, 1 => (e M.e₂).fst
    | 1, 0 => (e M.e₁).snd | 1, 1 => (e M.e₂).snd
  have hlin : ∀ u : M.Alg, e u = u.fst • e M.e₁ + u.snd • e M.e₂ := fun u ↦ by
    conv_lhs => rw [show u = u.fst • M.e₁ + u.snd • M.e₂ by ext <;> simp]
    simp [map_add, map_smul]
  have hlinS : ∀ v : N.Alg, e.symm v = v.fst • e.symm N.e₁ + v.snd • e.symm N.e₂ := fun v ↦ by
    conv_lhs => rw [show v = v.fst • N.e₁ + v.snd • N.e₂ by ext <;> simp]
    simp [map_add, map_smul]
  have hAB : A * B = 1 := by
    have h1 := e.symm_apply_apply M.e₁; have h2 := e.symm_apply_apply M.e₂; rw [hlinS] at h1 h2
    ext i j; fin_cases i <;> fin_cases j
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h1
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h2
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h1
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h2
  have hBA : B * A = 1 := by
    have h1 := e.apply_symm_apply N.e₁; have h2 := e.apply_symm_apply N.e₂; rw [hlin] at h1 h2
    ext i j; fin_cases i <;> fin_cases j
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h1
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h2
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h1
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h2
  let g : GL (Fin 2) F := ⟨A, B, hAB, hBA⟩
  exact ⟨g, eq_changeBasis_of_algEquiv e g (by ext <;> rfl) (by ext <;> rfl) fun u ↦
    ⟨by simpa [g, B, mul_comm] using (congrArg Alg.fst (hlin u)).symm,
      by simpa [g, B, mul_comm] using (congrArg Alg.snd (hlin u)).symm⟩⟩

section ChangeBasisGL2
variable (M : StructMatrix F) (a b c d : F) (hdet : a * d - b * c ≠ 0)
theorem changeBasis_gl2Mk_α₁ : (M.changeBasis (gl2Mk a b c d hdet)).α₁ =
    (d * (M.α₁ * a * a + M.α₂ * a * c + M.α₃ * c * a + M.α₄ * c * c) -
      b * (M.β₁ * a * a + M.β₂ * a * c + M.β₃ * c * a + M.β₄ * c * c)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_inv_0_0, gl2Mk_inv_0_1, mul_fst, mul_snd,
    mkVec_fst, mkVec_snd]; ring

theorem changeBasis_gl2Mk_α₂ : (M.changeBasis (gl2Mk a b c d hdet)).α₂ =
    (d * (M.α₁ * a * b + M.α₂ * a * d + M.α₃ * c * b + M.α₄ * c * d) -
      b * (M.β₁ * a * b + M.β₂ * a * d + M.β₃ * c * b + M.β₄ * c * d)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, gl2Mk_inv_0_0, gl2Mk_inv_0_1,
    mul_fst, mul_snd, mkVec_fst, mkVec_snd]; ring

theorem changeBasis_gl2Mk_α₃ : (M.changeBasis (gl2Mk a b c d hdet)).α₃ =
    (d * (M.α₁ * b * a + M.α₂ * b * c + M.α₃ * d * a + M.α₄ * d * c) -
      b * (M.β₁ * b * a + M.β₂ * b * c + M.β₃ * d * a + M.β₄ * d * c)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, gl2Mk_inv_0_0, gl2Mk_inv_0_1,
    mul_fst, mul_snd, mkVec_fst, mkVec_snd]; ring

theorem changeBasis_gl2Mk_α₄ : (M.changeBasis (gl2Mk a b c d hdet)).α₄ =
    (d * (M.α₁ * b * b + M.α₂ * b * d + M.α₃ * d * b + M.α₄ * d * d) -
      b * (M.β₁ * b * b + M.β₂ * b * d + M.β₃ * d * b + M.β₄ * d * d)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_1, gl2Mk_1_1, gl2Mk_inv_0_0, gl2Mk_inv_0_1, mul_fst, mul_snd,
    mkVec_fst, mkVec_snd]; ring

theorem changeBasis_gl2Mk_β₁ : (M.changeBasis (gl2Mk a b c d hdet)).β₁ =
    (-c * (M.α₁ * a * a + M.α₂ * a * c + M.α₃ * c * a + M.α₄ * c * c) +
      a * (M.β₁ * a * a + M.β₂ * a * c + M.β₃ * c * a + M.β₄ * c * c)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_inv_1_0, gl2Mk_inv_1_1, mul_fst, mul_snd,
    mkVec_fst, mkVec_snd]; ring

theorem changeBasis_gl2Mk_β₂ : (M.changeBasis (gl2Mk a b c d hdet)).β₂ =
    (-c * (M.α₁ * a * b + M.α₂ * a * d + M.α₃ * c * b + M.α₄ * c * d) +
      a * (M.β₁ * a * b + M.β₂ * a * d + M.β₃ * c * b + M.β₄ * c * d)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, gl2Mk_inv_1_0, gl2Mk_inv_1_1,
    mul_fst, mul_snd, mkVec_fst, mkVec_snd]; ring

theorem changeBasis_gl2Mk_β₃ : (M.changeBasis (gl2Mk a b c d hdet)).β₃ =
    (-c * (M.α₁ * b * a + M.α₂ * b * c + M.α₃ * d * a + M.α₄ * d * c) +
      a * (M.β₁ * b * a + M.β₂ * b * c + M.β₃ * d * a + M.β₄ * d * c)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, gl2Mk_inv_1_0, gl2Mk_inv_1_1,
    mul_fst, mul_snd, mkVec_fst, mkVec_snd]; ring

theorem changeBasis_gl2Mk_β₄ : (M.changeBasis (gl2Mk a b c d hdet)).β₄ =
    (-c * (M.α₁ * b * b + M.α₂ * b * d + M.α₃ * d * b + M.α₄ * d * d) +
      a * (M.β₁ * b * b + M.β₂ * b * d + M.β₃ * d * b + M.β₄ * d * d)) * (a * d - b * c)⁻¹ := by
  simp only [changeBasis, gl2Mk_0_1, gl2Mk_1_1, gl2Mk_inv_1_0, gl2Mk_inv_1_1, mul_fst, mul_snd,
    mkVec_fst, mkVec_snd]; ring
end ChangeBasisGL2

section TraceCovariance
variable (M : StructMatrix F) (g : GL (Fin 2) F)
/-- Covariance of `leftTrace₁` under `GL (Fin 2) F` change of basis. -/
theorem leftTrace₁_changeBasis :
    (M.changeBasis g).leftTrace₁ = g 0 0 * M.leftTrace₁ + g 1 0 * M.leftTrace₂ := by
  have hd := gl2_det_ne_zero g; apply mul_right_cancel₀ hd
  conv_lhs => arg 1; rw [gl2_eq_gl2Mk g]
  simp only [leftTrace₁, leftTrace₂, changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_β₂, add_mul,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]; ring

/-- Covariance of `leftTrace₂` under `GL (Fin 2) F` change of basis. -/
theorem leftTrace₂_changeBasis :
    (M.changeBasis g).leftTrace₂ = g 0 1 * M.leftTrace₁ + g 1 1 * M.leftTrace₂ := by
  have hd := gl2_det_ne_zero g; apply mul_right_cancel₀ hd
  conv_lhs => arg 1; rw [gl2_eq_gl2Mk g]
  simp only [leftTrace₁, leftTrace₂, changeBasis_gl2Mk_α₃, changeBasis_gl2Mk_β₄, add_mul,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]; ring

/-- Covariance of `rightTrace₁` under `GL (Fin 2) F` change of basis. -/
theorem rightTrace₁_changeBasis :
    (M.changeBasis g).rightTrace₁ = g 0 0 * M.rightTrace₁ + g 1 0 * M.rightTrace₂ := by
  have hd := gl2_det_ne_zero g; apply mul_right_cancel₀ hd
  conv_lhs => arg 1; rw [gl2_eq_gl2Mk g]
  simp only [rightTrace₁, rightTrace₂, changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_β₃, add_mul,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]; ring

/-- Covariance of `rightTrace₂` under `GL (Fin 2) F` change of basis. -/
theorem rightTrace₂_changeBasis :
    (M.changeBasis g).rightTrace₂ = g 0 1 * M.rightTrace₁ + g 1 1 * M.rightTrace₂ := by
  have hd := gl2_det_ne_zero g; apply mul_right_cancel₀ hd
  conv_lhs => arg 1; rw [gl2_eq_gl2Mk g]
  simp only [rightTrace₁, rightTrace₂, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_β₄, add_mul,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]; ring

/-- The trace determinant transforms by multiplication by `det g` under `changeBasis`. -/
theorem traceDet_changeBasis :
    (M.changeBasis g).traceDet = (g 0 0 * g 1 1 - g 0 1 * g 1 0) * M.traceDet := by
  simp only [traceDet, leftTrace₁_changeBasis, leftTrace₂_changeBasis,
    rightTrace₁_changeBasis, rightTrace₂_changeBasis]; ring

/-- Nonvanishing of `traceDet` (Stratum I) is invariant under `changeBasis`. -/
theorem traceDet_ne_zero_iff_of_changeBasis : (M.changeBasis g).traceDet ≠ 0 ↔ M.traceDet ≠ 0 := by
  rw [traceDet_changeBasis, mul_ne_zero_iff]; exact and_iff_right (gl2_det_ne_zero g)

/-- Vanishing of `traceDet` is invariant under `changeBasis`. -/
theorem traceDet_eq_zero_iff_of_changeBasis : (M.changeBasis g).traceDet = 0 ↔ M.traceDet = 0 := by
  rw [← not_iff_not]; exact traceDet_ne_zero_iff_of_changeBasis M g

/-- Simultaneous vanishing of both trace vectors (Stratum III) is invariant under `changeBasis`. -/
theorem traces_eq_zero_iff_of_changeBasis :
    ((M.changeBasis g).leftTrace₁ = 0 ∧ (M.changeBasis g).leftTrace₂ = 0 ∧
      (M.changeBasis g).rightTrace₁ = 0 ∧ (M.changeBasis g).rightTrace₂ = 0) ↔
    (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 ∧ M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) := by
  refine ⟨fun ⟨hl1, hl2, hr1, hr2⟩ ↦ ?_, fun ⟨hl1, hl2, hr1, hr2⟩ ↦ by
    simp [leftTrace₁_changeBasis, leftTrace₂_changeBasis,
      rightTrace₁_changeBasis, rightTrace₂_changeBasis, hl1, hl2, hr1, hr2]⟩
  have hd := gl2_det_ne_zero g
  rw [leftTrace₁_changeBasis] at hl1; rw [leftTrace₂_changeBasis] at hl2
  rw [rightTrace₁_changeBasis] at hr1; rw [rightTrace₂_changeBasis] at hr2
  exact ⟨mul_left_cancel₀ hd (by linear_combination g 1 1 * hl1 - g 1 0 * hl2),
    mul_left_cancel₀ hd (by linear_combination -g 0 1 * hl1 + g 0 0 * hl2),
    mul_left_cancel₀ hd (by linear_combination g 1 1 * hr1 - g 1 0 * hr2),
    mul_left_cancel₀ hd (by linear_combination -g 0 1 * hr1 + g 0 0 * hr2)⟩
end TraceCovariance

/-- Nonvanishing of `traceDet` is invariant under non-unital algebra isomorphism. -/
theorem traceDet_ne_zero_congr {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    M.traceDet ≠ 0 ↔ N.traceDet ≠ 0 := by
  obtain ⟨g, rfl⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  exact (traceDet_ne_zero_iff_of_changeBasis M g).symm

/-- Simultaneous vanishing of all four trace entries is invariant under isomorphism. -/
theorem traces_eq_zero_congr {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 ∧ M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) ↔
    (N.leftTrace₁ = 0 ∧ N.leftTrace₂ = 0 ∧ N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) := by
  obtain ⟨g, rfl⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  exact (traces_eq_zero_iff_of_changeBasis M g).symm

end StructMatrix
end GL2
end TwoDimAlgebra

/-! ### Non-vacuity and non-tautology witnesses on `[Nontrivial]` carriers -/

namespace NonAssocAlgebra

/-- Positive witness for `IsNonZeroMul` on `ℚ`. -/
theorem isNonZeroMul_rat : IsNonZeroMul ℚ := ⟨1, 1, by norm_num⟩

/-- Negative witness for `IsNonZeroMul` on the zero-multiplication 2D algebra over `ℚ`. -/
theorem not_isNonZeroMul_zeroAlg_rat :
    ¬ IsNonZeroMul (TwoDimAlgebra.StructMatrix.zero ℚ).Alg := by
  rw [TwoDimAlgebra.StructMatrix.isNonZeroMul_alg_iff]; simp [TwoDimAlgebra.StructMatrix.zero]

/-- Positive witness for `IsSimple` on `ℚ`. -/
theorem isSimple_rat : IsSimple ℚ ℚ := by
  refine ⟨isNonZeroMul_rat, fun I _ ↦ ?_⟩
  by_cases h : I = ⊥
  · exact Or.inl h
  · right; obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    rw [Submodule.eq_top_iff']; intro y
    exact (show (y * x⁻¹) • x = y by simp [smul_eq_mul, inv_mul_cancel_right₀ hx0]) ▸
      I.smul_mem (y * x⁻¹) hxI

/-- Positive witness for `IsTwoSidedIdealSubmodule` on `ℚ · (1, 0) ⊆ ℚ × ℚ`. -/
theorem isTwoSidedIdealSubmodule_fst_ratProd :
    IsTwoSidedIdealSubmodule ℚ (Submodule.span ℚ {((1, 0) : ℚ × ℚ)}) := by
  rw [isTwoSidedIdealSubmodule_span_singleton_iff]
  exact ⟨fun a ↦ Submodule.mem_span_singleton.mpr ⟨a.1, by ext <;> simp⟩,
    fun a ↦ Submodule.mem_span_singleton.mpr ⟨a.1, by ext <;> simp⟩⟩

/-- Positive witness for `IsLeftIdealSubmodule` on `ℚ × ℚ`. -/
theorem isLeftIdealSubmodule_fst_ratProd :
    IsLeftIdealSubmodule ℚ (Submodule.span ℚ {((1, 0) : ℚ × ℚ)}) :=
  isTwoSidedIdealSubmodule_fst_ratProd.1

/-- Positive witness for `IsRightIdealSubmodule` on `ℚ × ℚ`. -/
theorem isRightIdealSubmodule_fst_ratProd :
    IsRightIdealSubmodule ℚ (Submodule.span ℚ {((1, 0) : ℚ × ℚ)}) :=
  isTwoSidedIdealSubmodule_fst_ratProd.2

/-- Negative witness for `IsSimple` on `ℚ × ℚ`. -/
theorem not_isSimple_ratProd : ¬ IsSimple ℚ (ℚ × ℚ) := fun hS ↦ by
  rcases hS.2 _ isTwoSidedIdealSubmodule_fst_ratProd with hbot | htop
  · exact one_ne_zero (congrArg Prod.fst
      ((Submodule.mem_bot ℚ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))))
  · rcases Submodule.mem_span_singleton.mp
        (show ((0, 1) : ℚ × ℚ) ∈ _ by rw [htop]; exact Submodule.mem_top) with ⟨r, hr⟩
    have h0 := congrArg Prod.snd hr; simp at h0

/-- Negative witness for `IsLeftIdealSubmodule` on `ℚ · (1, 1) ⊆ ℚ × ℚ`. -/
theorem not_isLeftIdealSubmodule_diag_ratProd :
    ¬ IsLeftIdealSubmodule ℚ (Submodule.span ℚ {((1, 1) : ℚ × ℚ)}) := fun h ↦ by
  rcases Submodule.mem_span_singleton.mp
      (h (1, 0) (1, 1) (Submodule.subset_span (Set.mem_singleton _))) with ⟨r, hr⟩
  exact one_ne_zero ((by simpa using congrArg Prod.fst hr : r = 1).symm.trans
    (by simpa using congrArg Prod.snd hr : r = 0))

/-- Negative witness for `IsRightIdealSubmodule` on `ℚ · (1, 1) ⊆ ℚ × ℚ`. -/
theorem not_isRightIdealSubmodule_diag_ratProd :
    ¬ IsRightIdealSubmodule ℚ (Submodule.span ℚ {((1, 1) : ℚ × ℚ)}) := fun h ↦ by
  rcases Submodule.mem_span_singleton.mp
      (h (1, 1) (Submodule.subset_span (Set.mem_singleton _)) (1, 0)) with ⟨r, hr⟩
  exact one_ne_zero ((by simpa using congrArg Prod.fst hr : r = 1).symm.trans
    (by simpa using congrArg Prod.snd hr : r = 0))

/-- Negative witness for `IsTwoSidedIdealSubmodule` on `ℚ × ℚ`. -/
theorem not_isTwoSidedIdealSubmodule_diag_ratProd :
    ¬ IsTwoSidedIdealSubmodule ℚ (Submodule.span ℚ {((1, 1) : ℚ × ℚ)}) :=
  fun h ↦ not_isLeftIdealSubmodule_diag_ratProd h.1

/-- Positive witness for `IsNonzeroIdempotent` on `ℚ`. -/
theorem isNonzeroIdempotent_one_rat : IsNonzeroIdempotent (1 : ℚ) := ⟨one_ne_zero, one_mul 1⟩

/-- Negative witness for `IsNonzeroIdempotent` on `ℚ`. -/
theorem not_isNonzeroIdempotent_two_rat : ¬ IsNonzeroIdempotent (2 : ℚ) :=
  fun ⟨_, h⟩ ↦ by norm_num at h

/-- Positive witness for `IsLeftQuasiunit` on `ℚ`. -/
theorem isLeftQuasiunit_one_rat : IsLeftQuasiunit (1 : ℚ) := fun _ _ ↦ by ring

/-- Negative witness for `IsLeftQuasiunit` on `ℚ`. -/
theorem not_isLeftQuasiunit_zero_rat : ¬ IsLeftQuasiunit (0 : ℚ) :=
  fun h ↦ by have h1 := h 1 1; norm_num at h1

end NonAssocAlgebra
