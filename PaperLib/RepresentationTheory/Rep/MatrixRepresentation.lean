module

public import Mathlib.RepresentationTheory.Character

import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.RepresentationTheory.Irreducible

/-!
# Matrix Representations, Brauer--Nesbitt Conjugacy, Schur Torsors, and Integral Lattices

This module develops concrete matrix representations of monoids on finite free modules, their
matrix intertwiner submodules, endomorphism subalgebras, invertible intertwiner torsors, Schur
automorphism subgroups, integral general linear subgroups, Artinian kernel stabilization, and the
characteristic-free Brauer--Nesbitt matrix conjugacy theorem over algebraically closed fields.

## Main declarations

* `Representation.ofMatrixGL`, `Representation.matrixAlgHom`, `Representation.char_ofMatrixGL`,
  `Representation.IsIrreducibleMatrixRep`: linear representation on `n → R` attached to
  `σ : G →* Matrix.GeneralLinearGroup n R`, its `R[G]`-algebra lift, character trace formula, and
  irreducibility predicate.
* `Representation.matrixIntertwinerSubmodule`, `Representation.matrixIntertwinerSubalgebra`,
  `Representation.matrixIntertwinerTorsor`, `Representation.matrixAutSubgroup`: matrix intertwiner
  submodules, endomorphism subalgebras, invertible intertwiner torsors, and Schur automorphism
  subgroups.
* `Matrix.GeneralLinearGroup.integralSubgroup`, `Matrix.GeneralLinearGroup.equivIntegralSubgroup`:
  integral general linear subgroup `Γ_n(O) ≤ GL n E` and canonical isomorphism `GL n O ≃* Γ_n(O)`.
* `Representation.matrixIntertwinerLinearEquiv`, `Representation.matrixIntertwinerAlgEquiv`,
  `Representation.matrixIntertwinerTorsorEquiv`, `Representation.matrixAutSubgroupEquivTorsor`,
  `Representation.matrixIntertwinerEquivOfTorsor`: module/algebra/torsor bridges and right torsor
  freeness and transitivity.
* `Representation.exists_fin_matrixIntertwinerSubmodule_eq_iInf`,
  `Representation.exists_fin_matrixIntertwinerSubmodule_eq_iInf_of_isArtinianRing`: finite-tuple
  intersection stabilization over Artinian modules and Artinian commutative rings.
* `Representation.exists_conj_iff_trace_eq_of_isIrreducibleMatrixRep`,
  `Representation.intUnipotentFinTwo`, `Representation.not_exists_conj_intUnipotentFinTwo_one`,
  `Representation.isIrreducibleMatrixRep_id_fin_two`,
  `Representation.not_isIrreducibleMatrixRep_one_fin_two`: characteristic-free Brauer--Nesbitt
  matrix conjugacy, reducible rank-`2` counterexample, and rank-`2` irreducibility witnesses.
-/

@[expose] public section

open Matrix
open scoped MonoidAlgebra

/-! ### Associated module representations, monoid-algebra lifts, and intertwiners -/

namespace Representation

section CommSemiring

variable {R G m n : Type*} [CommSemiring R] [Monoid G] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The `R`-linear representation on the finite free module `n → R` attached to a matrix
representation `σ : G →* Matrix.GeneralLinearGroup n R`, acting via matrix-vector multiplication
`Matrix.mulVecLin (σ g : Matrix n n R)`. -/
def ofMatrixGL (σ : G →* Matrix.GeneralLinearGroup n R) : Representation R G (n → R) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := R) (n := n))).comp
    ((Units.coeHom (Matrix n n R)).comp σ)

/-- Definitional expansion of `Representation.ofMatrixGL`. -/
theorem ofMatrixGL_def (σ : G →* Matrix.GeneralLinearGroup n R) :
    ofMatrixGL σ = (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := R) (n := n))).comp
      ((Units.coeHom (Matrix n n R)).comp σ) := rfl

/-- Linear endomorphism of `n → R` attached to `ofMatrixGL σ g`. -/
@[simp, grind =]
theorem ofMatrixGL_apply (σ : G →* Matrix.GeneralLinearGroup n R) (g : G) :
    ofMatrixGL σ g = Matrix.mulVecLin (σ g : Matrix n n R) := rfl

/-- Evaluation formula for `Representation.ofMatrixGL`. -/
@[simp, grind =]
theorem ofMatrixGL_apply_apply (σ : G →* Matrix.GeneralLinearGroup n R) (g : G) (v : n → R) :
    ofMatrixGL σ g v = (σ g : Matrix n n R) *ᵥ v := rfl

/-- The `R`-algebra homomorphism `R[G] →ₐ[R] Matrix n n R` extending a matrix representation
`σ : G →* Matrix.GeneralLinearGroup n R` by `R`-linearity from `g ↦ (σ g : Matrix n n R)`. -/
noncomputable def matrixAlgHom (σ : G →* Matrix.GeneralLinearGroup n R) :
    R[G] →ₐ[R] Matrix n n R :=
  MonoidAlgebra.lift R (Matrix n n R) G ((Units.coeHom (Matrix n n R)).comp σ)

/-- Definitional expansion of `Representation.matrixAlgHom`. -/
theorem matrixAlgHom_def (σ : G →* Matrix.GeneralLinearGroup n R) :
    matrixAlgHom σ =
      MonoidAlgebra.lift R (Matrix n n R) G ((Units.coeHom (Matrix n n R)).comp σ) := rfl

/-- Action of `Representation.matrixAlgHom` on a single monomial `MonoidAlgebra.single g c`. -/
@[simp, grind =]
theorem matrixAlgHom_single (σ : G →* Matrix.GeneralLinearGroup n R) (g : G) (c : R) :
    matrixAlgHom σ (MonoidAlgebra.single g c) = c • (σ g : Matrix n n R) := by
  simp [matrixAlgHom_def]

/-- Action of `Representation.matrixAlgHom` on a basis generator `MonoidAlgebra.of R G g`. -/
@[grind =]
theorem matrixAlgHom_of (σ : G →* Matrix.GeneralLinearGroup n R) (g : G) :
    matrixAlgHom σ (MonoidAlgebra.of R G g) = (σ g : Matrix n n R) := by
  simp

/-- The monoid-algebra endomorphism map `(ofMatrixGL σ).asAlgebraHom` factors through
`matrixAlgHom σ` and `Matrix.toLinAlgEquiv'`. -/
theorem asAlgebraHom_ofMatrixGL (σ : G →* Matrix.GeneralLinearGroup n R) :
    (ofMatrixGL σ).asAlgebraHom =
      (Matrix.toLinAlgEquiv' (R := R) (n := n)).toAlgHom.comp (matrixAlgHom σ) := by
  ext g v i
  simp

/-- The `R`-submodule of `Matrix m n R` consisting of matrices `T` that intertwine
`σ₁ : G →* Matrix.GeneralLinearGroup n R` and `σ₂ : G →* Matrix.GeneralLinearGroup m R`, i.e.
satisfy `T * (σ₁ g : Matrix n n R) = (σ₂ g : Matrix m m R) * T` for all `g : G`. -/
def matrixIntertwinerSubmodule (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R) : Submodule R (Matrix m n R) where
  carrier := {T : Matrix m n R | ∀ g : G, T * (σ₁ g : Matrix n n R) = (σ₂ g : Matrix m m R) * T}
  add_mem' {S T} hS hT g := by rw [Matrix.add_mul, Matrix.mul_add, hS g, hT g]
  zero_mem' _ := by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c {T} hT g := by rw [Matrix.smul_mul, Matrix.mul_smul, hT g]

/-- Underlying set characterization of `Representation.matrixIntertwinerSubmodule`. -/
theorem matrixIntertwinerSubmodule_def (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R) :
    (matrixIntertwinerSubmodule σ₁ σ₂ : Set (Matrix m n R)) =
      {T : Matrix m n R | ∀ g : G, T * (σ₁ g : Matrix n n R) = (σ₂ g : Matrix m m R) * T} := rfl

/-- Membership characterization for `Representation.matrixIntertwinerSubmodule`. -/
@[simp, grind =]
theorem mem_matrixIntertwinerSubmodule_iff {σ₁ : G →* Matrix.GeneralLinearGroup n R}
    {σ₂ : G →* Matrix.GeneralLinearGroup m R} {T : Matrix m n R} :
    T ∈ matrixIntertwinerSubmodule σ₁ σ₂ ↔
      ∀ g : G, T * (σ₁ g : Matrix n n R) = (σ₂ g : Matrix m m R) * T := Iff.rfl

/-- The identity matrix belongs to `Representation.matrixIntertwinerSubmodule σ σ`. -/
theorem one_mem_matrixIntertwinerSubmodule (σ : G →* Matrix.GeneralLinearGroup n R) :
    (1 : Matrix n n R) ∈ matrixIntertwinerSubmodule σ σ := fun _ ↦ by
  rw [Matrix.one_mul, Matrix.mul_one]

/-- Matrix multiplication sends `matrixIntertwinerSubmodule σ₂ σ₃` and
`matrixIntertwinerSubmodule σ₁ σ₂` into `matrixIntertwinerSubmodule σ₁ σ₃`. -/
theorem mul_mem_matrixIntertwinerSubmodule {l : Type*} [Fintype l] [DecidableEq l]
    {σ₁ : G →* Matrix.GeneralLinearGroup n R} {σ₂ : G →* Matrix.GeneralLinearGroup m R}
    {σ₃ : G →* Matrix.GeneralLinearGroup l R} {S : Matrix l m R} {T : Matrix m n R}
    (hS : S ∈ matrixIntertwinerSubmodule σ₂ σ₃) (hT : T ∈ matrixIntertwinerSubmodule σ₁ σ₂) :
    S * T ∈ matrixIntertwinerSubmodule σ₁ σ₃ := fun g ↦ by
  rw [Matrix.mul_assoc, hT g, ← Matrix.mul_assoc, hS g, Matrix.mul_assoc]

/-- The `R`-subalgebra of `Matrix n n R` consisting of matrices commuting with `σ g` for every
`g : G`. -/
def matrixIntertwinerSubalgebra (σ : G →* Matrix.GeneralLinearGroup n R) :
    Subalgebra R (Matrix n n R) where
  carrier := matrixIntertwinerSubmodule σ σ
  mul_mem' {S T} hS hT := mul_mem_matrixIntertwinerSubmodule hS hT
  one_mem' := one_mem_matrixIntertwinerSubmodule σ
  add_mem' {S T} hS hT := (matrixIntertwinerSubmodule σ σ).add_mem hS hT
  zero_mem' := (matrixIntertwinerSubmodule σ σ).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (matrixIntertwinerSubmodule σ σ).smul_mem c (one_mem_matrixIntertwinerSubmodule σ)

/-- Underlying set characterization of `Representation.matrixIntertwinerSubalgebra`. -/
theorem matrixIntertwinerSubalgebra_def (σ : G →* Matrix.GeneralLinearGroup n R) :
    (matrixIntertwinerSubalgebra σ : Set (Matrix n n R)) =
      {T : Matrix n n R | ∀ g : G, T * (σ g : Matrix n n R) = (σ g : Matrix n n R) * T} := rfl

/-- Membership characterization for `Representation.matrixIntertwinerSubalgebra`. -/
@[simp, grind =]
theorem mem_matrixIntertwinerSubalgebra_iff {σ : G →* Matrix.GeneralLinearGroup n R}
    {T : Matrix n n R} :
    T ∈ matrixIntertwinerSubalgebra σ ↔
      ∀ g : G, T * (σ g : Matrix n n R) = (σ g : Matrix n n R) * T := Iff.rfl

/-- Underlying `R`-submodule of `Representation.matrixIntertwinerSubalgebra σ`. -/
@[simp]
theorem toSubmodule_matrixIntertwinerSubalgebra (σ : G →* Matrix.GeneralLinearGroup n R) :
    Subalgebra.toSubmodule (matrixIntertwinerSubalgebra σ) = matrixIntertwinerSubmodule σ σ := rfl

end CommSemiring

/-! ### Invertible intertwiner torsors and Schur automorphism subgroups -/

section SemiringTorsor

variable {R G n : Type*} [Semiring R] [Monoid G] [Fintype n] [DecidableEq n]

/-- The invertible intertwiner torsor between `σ₁, σ₂ : G →* Matrix.GeneralLinearGroup n R`,
consisting of all `P : Matrix.GeneralLinearGroup n R` satisfying `P⁻¹ * σ₁ g * P = σ₂ g` for every
`g : G`. -/
def matrixIntertwinerTorsor (σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R) :
    Set (Matrix.GeneralLinearGroup n R) :=
  {P : Matrix.GeneralLinearGroup n R | ∀ g : G, P⁻¹ * σ₁ g * P = σ₂ g}

/-- Definitional expansion of `Representation.matrixIntertwinerTorsor`. -/
theorem matrixIntertwinerTorsor_def (σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R) :
    matrixIntertwinerTorsor σ₁ σ₂ =
      {P : Matrix.GeneralLinearGroup n R | ∀ g : G, P⁻¹ * σ₁ g * P = σ₂ g} := rfl

/-- Membership characterization for `Representation.matrixIntertwinerTorsor`. -/
@[simp, grind =]
theorem mem_matrixIntertwinerTorsor_iff {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P : Matrix.GeneralLinearGroup n R} :
    P ∈ matrixIntertwinerTorsor σ₁ σ₂ ↔ ∀ g : G, P⁻¹ * σ₁ g * P = σ₂ g := Iff.rfl

/-- An invertible matrix `P` satisfies `P⁻¹ * σ₁ g * P = σ₂ g` for all `g` if and only if
`P * σ₂ g = σ₁ g * P` for all `g`. -/
theorem mem_matrixIntertwinerTorsor_iff_mul_eq {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P : Matrix.GeneralLinearGroup n R} :
    P ∈ matrixIntertwinerTorsor σ₁ σ₂ ↔ ∀ g : G, P * σ₂ g = σ₁ g * P := by
  rw [mem_matrixIntertwinerTorsor_iff]
  refine forall_congr' fun g ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    group
  · calc
      P⁻¹ * σ₁ g * P = P⁻¹ * (σ₁ g * P) := by group
      _ = P⁻¹ * (P * σ₂ g) := by rw [h]
      _ = σ₂ g := by group

/-- The identity matrix belongs to `Representation.matrixIntertwinerTorsor σ σ`. -/
theorem one_mem_matrixIntertwinerTorsor (σ : G →* Matrix.GeneralLinearGroup n R) :
    (1 : Matrix.GeneralLinearGroup n R) ∈ matrixIntertwinerTorsor σ σ := fun _ ↦ by simp

/-- Inversion reverses direction in `Representation.matrixIntertwinerTorsor`. -/
theorem inv_mem_matrixIntertwinerTorsor {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P : Matrix.GeneralLinearGroup n R} (hP : P ∈ matrixIntertwinerTorsor σ₁ σ₂) :
    P⁻¹ ∈ matrixIntertwinerTorsor σ₂ σ₁ := fun g ↦ by
  rw [← hP g]
  group

/-- The Schur automorphism subgroup of `σ : G →* Matrix.GeneralLinearGroup n R`, consisting of all
`P : Matrix.GeneralLinearGroup n R` commuting with `σ g` for every `g : G`. -/
def matrixAutSubgroup (σ : G →* Matrix.GeneralLinearGroup n R) :
    Subgroup (Matrix.GeneralLinearGroup n R) where
  carrier := {P : Matrix.GeneralLinearGroup n R | ∀ g : G, P * σ g = σ g * P}
  mul_mem' {P Q} hP hQ g := by rw [mul_assoc, hQ g, ← mul_assoc, hP g, mul_assoc]
  one_mem' _ := by rw [one_mul, mul_one]
  inv_mem' {P} hP g := by
    calc
      P⁻¹ * σ g = P⁻¹ * (σ g * P) * P⁻¹ := by group
      _ = P⁻¹ * (P * σ g) * P⁻¹ := by rw [hP g]
      _ = σ g * P⁻¹ := by group

/-- Underlying set characterization of `Representation.matrixAutSubgroup`. -/
theorem matrixAutSubgroup_def (σ : G →* Matrix.GeneralLinearGroup n R) :
    (matrixAutSubgroup σ : Set (Matrix.GeneralLinearGroup n R)) =
      {P : Matrix.GeneralLinearGroup n R | ∀ g : G, P * σ g = σ g * P} := rfl

/-- Membership characterization for `Representation.matrixAutSubgroup`. -/
@[simp, grind =]
theorem mem_matrixAutSubgroup_iff {σ : G →* Matrix.GeneralLinearGroup n R}
    {P : Matrix.GeneralLinearGroup n R} :
    P ∈ matrixAutSubgroup σ ↔ ∀ g : G, P * σ g = σ g * P := Iff.rfl

/-- The self-intertwiner torsor `matrixIntertwinerTorsor σ σ` coincides with the underlying set of
`matrixAutSubgroup σ`. -/
@[simp]
theorem matrixIntertwinerTorsor_self (σ : G →* Matrix.GeneralLinearGroup n R) :
    matrixIntertwinerTorsor σ σ = (matrixAutSubgroup σ : Set (Matrix.GeneralLinearGroup n R)) := by
  ext P
  exact mem_matrixIntertwinerTorsor_iff_mul_eq

/-- Right multiplication by `Q ∈ matrixAutSubgroup σ₂` preserves `matrixIntertwinerTorsor σ₁ σ₂`. -/
theorem mul_mem_matrixIntertwinerTorsor {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P Q : Matrix.GeneralLinearGroup n R} (hP : P ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (hQ : Q ∈ matrixAutSubgroup σ₂) : P * Q ∈ matrixIntertwinerTorsor σ₁ σ₂ := by
  rw [mem_matrixIntertwinerTorsor_iff] at hP ⊢
  rw [mem_matrixAutSubgroup_iff] at hQ
  intro g
  calc
    (P * Q)⁻¹ * σ₁ g * (P * Q) = Q⁻¹ * (P⁻¹ * σ₁ g * P) * Q := by group
    _ = Q⁻¹ * σ₂ g * Q := by rw [hP g]
    _ = Q⁻¹ * (Q * σ₂ g) := by rw [mul_assoc, ← hQ g]
    _ = σ₂ g := by group

/-- Any two elements `P₀, P ∈ matrixIntertwinerTorsor σ₁ σ₂` differ on the right by
`P₀⁻¹ * P ∈ matrixAutSubgroup σ₂`. -/
theorem mul_inv_mem_matrixAutSubgroup {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ P : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (hP : P ∈ matrixIntertwinerTorsor σ₁ σ₂) : P₀⁻¹ * P ∈ matrixAutSubgroup σ₂ := by
  rw [mem_matrixIntertwinerTorsor_iff] at hP₀ hP
  rw [mem_matrixAutSubgroup_iff]
  intro g
  have hP' : σ₁ g * P = P * σ₂ g := by
    rw [← hP g]
    group
  calc
    P₀⁻¹ * P * σ₂ g = P₀⁻¹ * (P * σ₂ g) := by group
    _ = P₀⁻¹ * (σ₁ g * P) := by rw [hP']
    _ = (P₀⁻¹ * σ₁ g * P₀) * (P₀⁻¹ * P) := by group
    _ = σ₂ g * (P₀⁻¹ * P) := by rw [hP₀ g]

/-- Given a basepoint `P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂`, right multiplication `Q ↦ P₀ * Q`
defines a bijection `matrixAutSubgroup σ₂ ≃ matrixIntertwinerTorsor σ₁ σ₂`. -/
def matrixAutSubgroupEquivTorsor {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂) :
    matrixAutSubgroup σ₂ ≃ matrixIntertwinerTorsor σ₁ σ₂ where
  toFun Q := ⟨P₀ * Q.val, mul_mem_matrixIntertwinerTorsor hP₀ Q.property⟩
  invFun P := ⟨P₀⁻¹ * P.val, mul_inv_mem_matrixAutSubgroup hP₀ P.property⟩
  left_inv Q := Subtype.ext (inv_mul_cancel_left P₀ Q.val)
  right_inv P := Subtype.ext (mul_inv_cancel_left P₀ P.val)

/-- Definitional expansion of `Representation.matrixAutSubgroupEquivTorsor`. -/
theorem matrixAutSubgroupEquivTorsor_def {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (Q : matrixAutSubgroup σ₂) :
    matrixAutSubgroupEquivTorsor hP₀ Q =
      ⟨P₀ * Q.val, mul_mem_matrixIntertwinerTorsor hP₀ Q.property⟩ := rfl

/-- Evaluation formula for `Representation.matrixAutSubgroupEquivTorsor`. -/
@[simp]
theorem matrixAutSubgroupEquivTorsor_apply {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (Q : matrixAutSubgroup σ₂) :
    (matrixAutSubgroupEquivTorsor hP₀ Q : Matrix.GeneralLinearGroup n R) = P₀ * Q.val := rfl

/-- Evaluation formula for `(Representation.matrixAutSubgroupEquivTorsor hP₀).symm`. -/
@[simp]
theorem matrixAutSubgroupEquivTorsor_symm_apply {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (P : matrixIntertwinerTorsor σ₁ σ₂) :
    ((matrixAutSubgroupEquivTorsor hP₀).symm P : Matrix.GeneralLinearGroup n R) = P₀⁻¹ * P.val :=
      rfl

end SemiringTorsor

/-! ### Linear and algebra bridges to `Representation.IntertwiningMap` and `Representation.Equiv` -/

section IntertwinerBridges

variable {R G m n : Type*} [CommSemiring R] [Monoid G] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- An invertible matrix `P` lies in `matrixIntertwinerTorsor σ₁ σ₂` if and only if its underlying
matrix `(P : Matrix n n R)` lies in `matrixIntertwinerSubmodule σ₂ σ₁`. -/
theorem mem_matrixIntertwinerTorsor_iff_val_mem_matrixIntertwinerSubmodule
    {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R} {P : Matrix.GeneralLinearGroup n R} :
    P ∈ matrixIntertwinerTorsor σ₁ σ₂ ↔
      (P : Matrix n n R) ∈ matrixIntertwinerSubmodule σ₂ σ₁ := by
  rw [mem_matrixIntertwinerTorsor_iff_mul_eq, mem_matrixIntertwinerSubmodule_iff]
  exact forall_congr' fun _ ↦ Units.ext_iff

/-- Matrix-vector multiplication `T ↦ Matrix.toLin' T` induces an `R`-linear isomorphism between
`matrixIntertwinerSubmodule σ₁ σ₂` and `(ofMatrixGL σ₁).IntertwiningMap (ofMatrixGL σ₂)`. -/
def matrixIntertwinerLinearEquiv (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R) :
    matrixIntertwinerSubmodule σ₁ σ₂ ≃ₗ[R]
      (ofMatrixGL σ₁).IntertwiningMap (ofMatrixGL σ₂) where
  toFun T :=
    { toLinearMap := Matrix.toLin' T.val
      isIntertwining' g := by
        rw [ofMatrixGL_apply, ofMatrixGL_apply, Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
          ← Matrix.mulVecLin_mul, T.property g] }
  map_add' S T := IntertwiningMap.ext (map_add Matrix.toLin' S.val T.val)
  map_smul' c T := IntertwiningMap.ext (map_smul Matrix.toLin' c T.val)
  invFun f := ⟨LinearMap.toMatrix' f.toLinearMap, fun g ↦ by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
      LinearMap.mulVecLin_toMatrix']
    exact f.isIntertwining' g⟩
  left_inv T := Subtype.ext (Matrix.toMatrix'_mulVecLin T.val)
  right_inv f := IntertwiningMap.ext (LinearMap.mulVecLin_toMatrix' f.toLinearMap)

/-- Underlying `LinearMap` of `Representation.matrixIntertwinerLinearEquiv`. -/
theorem matrixIntertwinerLinearEquiv_def (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R) (T : matrixIntertwinerSubmodule σ₁ σ₂) :
    (matrixIntertwinerLinearEquiv σ₁ σ₂ T).toLinearMap = Matrix.toLin' T.val := rfl

/-- Evaluation formula for `Representation.matrixIntertwinerLinearEquiv`. -/
@[simp]
theorem matrixIntertwinerLinearEquiv_apply (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R) (T : matrixIntertwinerSubmodule σ₁ σ₂)
    (v : n → R) : matrixIntertwinerLinearEquiv σ₁ σ₂ T v = T.val *ᵥ v := rfl

/-- Evaluation formula for `(Representation.matrixIntertwinerLinearEquiv σ₁ σ₂).symm`. -/
@[simp]
theorem matrixIntertwinerLinearEquiv_symm_apply (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R)
    (f : (ofMatrixGL σ₁).IntertwiningMap (ofMatrixGL σ₂)) :
    ((matrixIntertwinerLinearEquiv σ₁ σ₂).symm f : Matrix m n R) =
      LinearMap.toMatrix' f.toLinearMap := rfl

/-- Matrix-vector multiplication induces an `R`-algebra isomorphism between
`matrixIntertwinerSubalgebra σ` and `(ofMatrixGL σ).IntertwiningMap (ofMatrixGL σ)`. -/
def matrixIntertwinerAlgEquiv (σ : G →* Matrix.GeneralLinearGroup n R) :
    matrixIntertwinerSubalgebra σ ≃ₐ[R]
      (ofMatrixGL σ).IntertwiningMap (ofMatrixGL σ) :=
  AlgEquiv.ofLinearEquiv (matrixIntertwinerLinearEquiv σ σ)
    (fun S T ↦ IntertwiningMap.ext (Matrix.mulVecLin_mul S.val T.val))

/-- Underlying `LinearMap` of `Representation.matrixIntertwinerAlgEquiv`. -/
theorem matrixIntertwinerAlgEquiv_def (σ : G →* Matrix.GeneralLinearGroup n R)
    (T : matrixIntertwinerSubalgebra σ) :
    (matrixIntertwinerAlgEquiv σ T).toLinearMap = Matrix.toLin' T.val := rfl

/-- Evaluation formula for `Representation.matrixIntertwinerAlgEquiv`. -/
@[simp]
theorem matrixIntertwinerAlgEquiv_apply (σ : G →* Matrix.GeneralLinearGroup n R)
    (T : matrixIntertwinerSubalgebra σ) (v : n → R) :
    matrixIntertwinerAlgEquiv σ T v = T.val *ᵥ v := rfl

/-- Evaluation formula for `(Representation.matrixIntertwinerAlgEquiv σ).symm`. -/
@[simp]
theorem matrixIntertwinerAlgEquiv_symm_apply (σ : G →* Matrix.GeneralLinearGroup n R)
    (f : (ofMatrixGL σ).IntertwiningMap (ofMatrixGL σ)) :
    ((matrixIntertwinerAlgEquiv σ).symm f : Matrix n n R) =
      LinearMap.toMatrix' f.toLinearMap := rfl

/-- Left multiplication by `P₀⁻¹` for `P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂` induces an `R`-linear
isomorphism `matrixIntertwinerSubmodule τ σ₁ ≃ₗ[R] matrixIntertwinerSubmodule τ σ₂` for any
`τ : G →* Matrix.GeneralLinearGroup m R`. -/
def matrixIntertwinerEquivOfTorsor {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (τ : G →* Matrix.GeneralLinearGroup m R) :
    matrixIntertwinerSubmodule τ σ₁ ≃ₗ[R] matrixIntertwinerSubmodule τ σ₂ where
  toFun T := ⟨(↑P₀⁻¹ : Matrix n n R) * T.val,
    mul_mem_matrixIntertwinerSubmodule
      (mem_matrixIntertwinerTorsor_iff_val_mem_matrixIntertwinerSubmodule.mp
        (inv_mem_matrixIntertwinerTorsor hP₀)) T.property⟩
  map_add' S T := Subtype.ext (Matrix.mul_add (↑P₀⁻¹ : Matrix n n R) S.val T.val)
  map_smul' c T := Subtype.ext (Matrix.mul_smul (↑P₀⁻¹ : Matrix n n R) c T.val)
  invFun T := ⟨(P₀ : Matrix n n R) * T.val,
    mul_mem_matrixIntertwinerSubmodule
      (mem_matrixIntertwinerTorsor_iff_val_mem_matrixIntertwinerSubmodule.mp hP₀) T.property⟩
  left_inv T := Subtype.ext <| by simp [← Matrix.mul_assoc]
  right_inv T := Subtype.ext <| by simp [← Matrix.mul_assoc]

/-- Underlying matrix formula for `Representation.matrixIntertwinerEquivOfTorsor`. -/
@[simp]
theorem matrixIntertwinerEquivOfTorsor_apply {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (τ : G →* Matrix.GeneralLinearGroup m R) (T : matrixIntertwinerSubmodule τ σ₁) :
    (matrixIntertwinerEquivOfTorsor hP₀ τ T : Matrix n m R) = (↑P₀⁻¹ : Matrix n n R) * T.val := rfl

/-- Underlying matrix formula for `(Representation.matrixIntertwinerEquivOfTorsor hP₀ τ).symm`. -/
@[simp]
theorem matrixIntertwinerEquivOfTorsor_symm_apply {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R}
    {P₀ : Matrix.GeneralLinearGroup n R} (hP₀ : P₀ ∈ matrixIntertwinerTorsor σ₁ σ₂)
    (τ : G →* Matrix.GeneralLinearGroup m R) (T : matrixIntertwinerSubmodule τ σ₂) :
    ((matrixIntertwinerEquivOfTorsor hP₀ τ).symm T : Matrix n m R) = (P₀ : Matrix n n R) * T.val :=
  rfl

end IntertwinerBridges

section CommRingTorsorEquiv

variable {R G m n : Type*} [CommRing R] [Monoid G] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- Matrix-vector multiplication `P ↦ (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv` restricts
to a bijection between `matrixIntertwinerTorsor σ₁ σ₂` and `G`-equivariant `R`-linear isomorphisms
`(ofMatrixGL σ₂).Equiv (ofMatrixGL σ₁)`. -/
def matrixIntertwinerTorsorEquiv (σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R) :
    matrixIntertwinerTorsor σ₁ σ₂ ≃ (ofMatrixGL σ₂).Equiv (ofMatrixGL σ₁) where
  toFun P := Equiv.mk (Matrix.GeneralLinearGroup.toLin P.val).toLinearEquiv fun g ↦ by
    have hP := mem_matrixIntertwinerTorsor_iff_val_mem_matrixIntertwinerSubmodule.mp P.property g
    apply LinearMap.ext
    intro v
    simpa [ofMatrixGL_apply, Matrix.mulVec_mulVec] using
      congrArg (fun M : Matrix n n R ↦ M *ᵥ v) hP
  invFun e := ⟨Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv), by
    rw [mem_matrixIntertwinerTorsor_iff_val_mem_matrixIntertwinerSubmodule,
      mem_matrixIntertwinerSubmodule_iff]
    intro g
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hg := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v
    have hlin : (Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv) : Matrix n n R).mulVecLin =
        e.toLinearMap := by
      change (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv)) : (n → R) →ₗ[R] n → R) =
        e.toLinearMap
      rw [MulEquiv.apply_symm_apply]
      rfl
    simpa [Matrix.toLin'_apply', Matrix.mulVecLin_mul, hlin, ofMatrixGL_apply] using hg⟩
  left_inv P := Subtype.ext <| by
    apply Matrix.GeneralLinearGroup.toLin.injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  right_inv e := by
    apply Equiv.toLinearEquiv_injective
    apply LinearEquiv.toLinearMap_injective
    change (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv)) : (n → R) →ₗ[R] n → R) =
      e.toLinearMap
    rw [MulEquiv.apply_symm_apply]
    rfl

/-- Underlying `LinearEquiv` of `Representation.matrixIntertwinerTorsorEquiv`. -/
theorem matrixIntertwinerTorsorEquiv_def (σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R)
    (P : matrixIntertwinerTorsor σ₁ σ₂) :
    (matrixIntertwinerTorsorEquiv σ₁ σ₂ P).toLinearEquiv =
      (Matrix.GeneralLinearGroup.toLin P.val).toLinearEquiv := rfl

/-- Evaluation formula for `Representation.matrixIntertwinerTorsorEquiv`. -/
@[simp]
theorem matrixIntertwinerTorsorEquiv_apply (σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R)
    (P : matrixIntertwinerTorsor σ₁ σ₂) (v : n → R) :
    matrixIntertwinerTorsorEquiv σ₁ σ₂ P v = (P.val : Matrix n n R) *ᵥ v := rfl

/-- Underlying matrix of `(Representation.matrixIntertwinerTorsorEquiv σ₁ σ₂).symm e`. -/
@[simp]
theorem matrixIntertwinerTorsorEquiv_symm_apply (σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n R)
    (e : (ofMatrixGL σ₂).Equiv (ofMatrixGL σ₁)) :
    ((((matrixIntertwinerTorsorEquiv σ₁ σ₂).symm e : matrixIntertwinerTorsor σ₁ σ₂) :
      Matrix.GeneralLinearGroup n R) : Matrix n n R) = LinearMap.toMatrix' e.toLinearMap := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
  have h : (((matrixIntertwinerTorsorEquiv σ₁ σ₂).symm e : matrixIntertwinerTorsor σ₁ σ₂) :
      Matrix.GeneralLinearGroup n R) =
      Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv) := rfl
  rw [h, ← Matrix.GeneralLinearGroup.coe_toLin, MulEquiv.apply_symm_apply]
  rfl

/-! ### Artinian kernel stabilization of matrix intertwiner submodules -/

/-- The `R`-submodule
`{T : Matrix m n R | T * (σ₁ g : Matrix n n R) - (σ₂ g : Matrix m m R) * T = 0}` cut out by the
intertwining relation at a single element `g : G`. -/
def matrixIntertwinerKerSubmodule (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R) (g : G) : Submodule R (Matrix m n R) where
  carrier := {T : Matrix m n R | T * (σ₁ g : Matrix n n R) - (σ₂ g : Matrix m m R) * T = 0}
  add_mem' {S T} hS hT := by
    change (S + T) * (σ₁ g : Matrix n n R) - (σ₂ g : Matrix m m R) * (S + T) = 0
    rw [Matrix.add_mul, Matrix.mul_add, sub_eq_zero.mp hS, sub_eq_zero.mp hT, sub_self]
  zero_mem' := by
    change (0 : Matrix m n R) * (σ₁ g : Matrix n n R) - (σ₂ g : Matrix m m R) * 0 = 0
    rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero]
  smul_mem' c {T} hT := by
    change (c • T) * (σ₁ g : Matrix n n R) - (σ₂ g : Matrix m m R) * (c • T) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_eq_zero.mp hT, sub_self]

/-- Underlying set characterization of `Representation.matrixIntertwinerKerSubmodule`. -/
theorem matrixIntertwinerKerSubmodule_def (σ₁ : G →* Matrix.GeneralLinearGroup n R)
    (σ₂ : G →* Matrix.GeneralLinearGroup m R) (g : G) :
    (matrixIntertwinerKerSubmodule σ₁ σ₂ g : Set (Matrix m n R)) =
      {T : Matrix m n R | T * (σ₁ g : Matrix n n R) - (σ₂ g : Matrix m m R) * T = 0} :=
  rfl

/-- Membership characterization for `Representation.matrixIntertwinerKerSubmodule`. -/
@[simp, grind =]
theorem mem_matrixIntertwinerKerSubmodule_iff {σ₁ : G →* Matrix.GeneralLinearGroup n R}
    {σ₂ : G →* Matrix.GeneralLinearGroup m R} {g : G} {T : Matrix m n R} :
    T ∈ matrixIntertwinerKerSubmodule σ₁ σ₂ g ↔
      T * (σ₁ g : Matrix n n R) - (σ₂ g : Matrix m m R) * T = 0 :=
  Iff.rfl

/-- Over any commutative ring `R` such that `Matrix m n R` is an Artinian `R`-module, the
intertwiner submodule `matrixIntertwinerSubmodule σ₁ σ₂` stabilizes as a finite intersection over a
tuple `g : Fin r → G` of single-element intertwiner kernels. -/
theorem exists_fin_matrixIntertwinerSubmodule_eq_iInf [IsArtinian R (Matrix m n R)]
    (σ₁ : G →* Matrix.GeneralLinearGroup n R) (σ₂ : G →* Matrix.GeneralLinearGroup m R) :
    ∃ (r : ℕ) (g : Fin r → G),
      matrixIntertwinerSubmodule σ₁ σ₂ =
        ⨅ s : Fin r, matrixIntertwinerKerSubmodule σ₁ σ₂ (g s) := by
  classical
  obtain ⟨t, ht⟩ := Finset.exists_inf_eq_iInf (matrixIntertwinerKerSubmodule σ₁ σ₂)
  let e : Fin t.card ≃ ↥t := t.equivFin.symm
  refine ⟨t.card, fun s ↦ (e s).val, ?_⟩
  ext T
  have h1 : T ∈ matrixIntertwinerSubmodule σ₁ σ₂ ↔
      T ∈ ⨅ x : G, matrixIntertwinerKerSubmodule σ₁ σ₂ x := by
    rw [Submodule.mem_iInf, mem_matrixIntertwinerSubmodule_iff]
    exact forall_congr' fun _ ↦ sub_eq_zero.symm
  have h2 : T ∈ ⨅ x ∈ t, matrixIntertwinerKerSubmodule σ₁ σ₂ x ↔
      ∀ x ∈ t, T ∈ matrixIntertwinerKerSubmodule σ₁ σ₂ x := by
    simp [Submodule.mem_iInf]
  rw [h1, ← ht, Finset.inf_eq_iInf, h2, Submodule.mem_iInf]
  exact ⟨fun h s ↦ h (e s).val (e s).property, fun h x hx ↦ by simpa using h (e.symm ⟨x, hx⟩)⟩

/-- Over any Artinian commutative ring `R`, `matrixIntertwinerSubmodule σ₁ σ₂` equals a finite
intersection over a tuple `g : Fin r → G` of single-element intertwiner kernels. -/
theorem exists_fin_matrixIntertwinerSubmodule_eq_iInf_of_isArtinianRing [IsArtinianRing R]
    (σ₁ : G →* Matrix.GeneralLinearGroup n R) (σ₂ : G →* Matrix.GeneralLinearGroup m R) :
    ∃ (r : ℕ) (g : Fin r → G),
      matrixIntertwinerSubmodule σ₁ σ₂ =
        ⨅ s : Fin r, matrixIntertwinerKerSubmodule σ₁ σ₂ (g s) :=
  exists_fin_matrixIntertwinerSubmodule_eq_iInf σ₁ σ₂

end CommRingTorsorEquiv

end Representation

/-! ### Integral general linear subgroups and canonical group isomorphism -/

namespace Matrix.GeneralLinearGroup

section IntegralSubgroup

variable (n : Type*) [Fintype n] [DecidableEq n] {E : Type*} [Ring E] (O : Subring E)

/-- The integral general linear subgroup `Γ_n(O) ≤ GL n E` associated to a subring `O : Subring E`
of a ring `E`, consisting of all units `M : GL n E` such that all matrix entries of both `M` and
`M⁻¹` belong to `O`. -/
def integralSubgroup : Subgroup (Matrix.GeneralLinearGroup n E) where
  carrier :=
    {M : Matrix.GeneralLinearGroup n E |
      (∀ i j : n, (M : Matrix n n E) i j ∈ O) ∧ (∀ i j : n, (↑M⁻¹ : Matrix n n E) i j ∈ O)}
  mul_mem' {M N} hM hN := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact O.sum_mem fun l _ ↦ O.mul_mem (hM.1 i l) (hN.1 l j)
    · have hinv : (↑(M * N)⁻¹ : Matrix n n E) = (↑N⁻¹ : Matrix n n E) * (↑M⁻¹ : Matrix n n E) := by
        rw [_root_.mul_inv_rev, Units.val_mul]
      rw [hinv, Matrix.mul_apply]
      exact O.sum_mem fun l _ ↦ O.mul_mem (hN.2 i l) (hM.2 l j)
  one_mem' := by
    have hone : ∀ i j : n, (1 : Matrix n n E) i j ∈ O := fun i j ↦ by
      rw [Matrix.one_apply]
      split_ifs
      · exact O.one_mem
      · exact O.zero_mem
    exact ⟨hone, by simpa only [inv_one, Units.val_one] using hone⟩
  inv_mem' {M} hM := ⟨hM.2, by simpa only [inv_inv] using hM.1⟩

/-- Underlying set characterization of `Matrix.GeneralLinearGroup.integralSubgroup`. -/
theorem integralSubgroup_def :
    (integralSubgroup n O : Set (Matrix.GeneralLinearGroup n E)) =
      {M : Matrix.GeneralLinearGroup n E |
        (∀ i j : n, (M : Matrix n n E) i j ∈ O) ∧ (∀ i j : n, (↑M⁻¹ : Matrix n n E) i j ∈ O)} :=
  rfl

variable {n O} in
/-- Membership characterization for `Matrix.GeneralLinearGroup.integralSubgroup`. -/
@[simp, grind =]
theorem mem_integralSubgroup_iff {M : Matrix.GeneralLinearGroup n E} :
    M ∈ integralSubgroup n O ↔
      (∀ i j : n, (M : Matrix n n E) i j ∈ O) ∧ (∀ i j : n, (↑M⁻¹ : Matrix n n E) i j ∈ O) :=
  Iff.rfl

/-- Entrywise inclusion `O ↪ E` induces a canonical multiplicative group isomorphism between
`Matrix.GeneralLinearGroup n O` and `Matrix.GeneralLinearGroup.integralSubgroup n O`. -/
def equivIntegralSubgroup :
    Matrix.GeneralLinearGroup n O ≃* integralSubgroup n O where
  toFun N := ⟨Units.map (RingHom.mapMatrix O.subtype).toMonoidHom N,
    ⟨fun i j ↦ by simp [((N : Matrix n n O) i j).property],
      fun i j ↦ by rw [← map_inv]; simp [((↑N⁻¹ : Matrix n n O) i j).property]⟩⟩
  invFun M :=
    let A : Matrix n n O := Matrix.of fun i j ↦ ⟨(M.val : Matrix n n E) i j, M.property.1 i j⟩
    let B : Matrix n n O := Matrix.of fun i j ↦ ⟨(↑M.val⁻¹ : Matrix n n E) i j, M.property.2 i j⟩
    have hA : O.subtype.mapMatrix A = (M.val : Matrix n n E) := Matrix.ext fun _ _ ↦ rfl
    have hB : O.subtype.mapMatrix B = (↑M.val⁻¹ : Matrix n n E) := Matrix.ext fun _ _ ↦ rfl
    have hinj : Function.Injective (O.subtype.mapMatrix : Matrix n n O →+* Matrix n n E) :=
      fun P Q hPQ ↦ Matrix.ext fun i j ↦ Subtype.ext (congrArg (fun X ↦ X i j) hPQ)
    ⟨A, B,
      hinj <| by rw [map_mul, map_one, hA, hB]; exact M.val.val_inv,
      hinj <| by rw [map_mul, map_one, hB, hA]; exact M.val.inv_val⟩
  left_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ Subtype.ext rfl
  right_inv _ := Subtype.ext <| Units.ext <| Matrix.ext fun _ _ ↦ rfl
  map_mul' N₁ N₂ := Subtype.ext <|
    map_mul (Units.map (RingHom.mapMatrix O.subtype).toMonoidHom) N₁ N₂

/-- Ambient `GL n E` coercion of `Matrix.GeneralLinearGroup.equivIntegralSubgroup n O N`. -/
theorem equivIntegralSubgroup_def (N : Matrix.GeneralLinearGroup n O) :
    (equivIntegralSubgroup n O N : Matrix.GeneralLinearGroup n E) =
      Units.map (RingHom.mapMatrix O.subtype).toMonoidHom N :=
  rfl

/-- Entrywise coercion formula for `Matrix.GeneralLinearGroup.equivIntegralSubgroup`. -/
@[simp]
theorem equivIntegralSubgroup_apply_val (N : Matrix.GeneralLinearGroup n O) (i j : n) :
    ((equivIntegralSubgroup n O N : Matrix.GeneralLinearGroup n E) : Matrix n n E) i j =
      ((N : Matrix n n O) i j : E) :=
  rfl

/-- Entrywise coercion formula for `(Matrix.GeneralLinearGroup.equivIntegralSubgroup n O).symm`. -/
@[simp]
theorem equivIntegralSubgroup_symm_apply_val (M : integralSubgroup n O) (i j : n) :
    (((equivIntegralSubgroup n O).symm M : Matrix n n O) i j : E) =
      (M.val : Matrix n n E) i j :=
  rfl

end IntegralSubgroup

end Matrix.GeneralLinearGroup

/-! ### Characters, irreducibility, and characteristic-free Brauer--Nesbitt conjugacy -/

namespace Representation

section Field

variable {k G n : Type*} [Field k] [Monoid G] [Fintype n] [DecidableEq n]

/-- Over a field `k`, the character of `ofMatrixGL σ` at `g : G` equals the matrix trace
`Matrix.trace (σ g : Matrix n n k)`. -/
@[simp, grind =]
theorem char_ofMatrixGL (σ : G →* Matrix.GeneralLinearGroup n k) (g : G) :
    (ofMatrixGL σ).character g = Matrix.trace (σ g : Matrix n n k) := by
  rw [Representation.character, ofMatrixGL_apply]
  exact Matrix.trace_mulVecLin_eq (σ g : Matrix n n k)

/-- A matrix representation `σ : G →* Matrix.GeneralLinearGroup n k` over a field `k` is
irreducible if its associated linear representation `ofMatrixGL σ` on `n → k` is irreducible. -/
def IsIrreducibleMatrixRep (σ : G →* Matrix.GeneralLinearGroup n k) : Prop :=
  (ofMatrixGL σ).IsIrreducible

/-- Characterization of `Representation.IsIrreducibleMatrixRep` via `ofMatrixGL`. -/
@[simp, grind =]
theorem isIrreducibleMatrixRep_iff (σ : G →* Matrix.GeneralLinearGroup n k) :
    IsIrreducibleMatrixRep σ ↔ (ofMatrixGL σ).IsIrreducible :=
  Iff.rfl

/-- Over an algebraically closed field `k`, the monoid-algebra lift `matrixAlgHom σ` of an
irreducible matrix representation `σ : G →* Matrix.GeneralLinearGroup n k` is surjective onto
`Matrix n n k`. -/
theorem matrixAlgHom_surjective_of_isIrreducibleMatrixRep [IsAlgClosed k]
    {σ : G →* Matrix.GeneralLinearGroup n k} (hσ : IsIrreducibleMatrixRep σ) :
    Function.Surjective (matrixAlgHom σ) := by
  have hsurj := Representation.asAlgebraHom_surjective_of_isIrreducible (ofMatrixGL σ) hσ
  intro M
  obtain ⟨a, ha⟩ := hsurj (Matrix.toLinAlgEquiv' M)
  refine ⟨a, (Matrix.toLinAlgEquiv' (R := k) (n := n)).injective ?_⟩
  simpa [asAlgebraHom_ofMatrixGL] using ha

/-- **Characteristic-Free Brauer--Nesbitt Matrix Conjugacy Theorem**: over an algebraically closed
field `k` of arbitrary characteristic, two irreducible matrix representations
`σ₁, σ₂ : G →* Matrix.GeneralLinearGroup n k` of a monoid `G` are `GL n k`-conjugate if and only if
their matrix traces agree at every `g : G`. -/
theorem exists_conj_iff_trace_eq_of_isIrreducibleMatrixRep [IsAlgClosed k]
    {σ₁ σ₂ : G →* Matrix.GeneralLinearGroup n k}
    (h₁ : IsIrreducibleMatrixRep σ₁) (h₂ : IsIrreducibleMatrixRep σ₂) :
    (∃ P : Matrix.GeneralLinearGroup n k, ∀ g : G, P⁻¹ * σ₁ g * P = σ₂ g) ↔
      (∀ g : G, Matrix.trace (σ₁ g : Matrix n n k) = Matrix.trace (σ₂ g : Matrix n n k)) := by
  refine ⟨fun ⟨P, hP⟩ g ↦ ?_, fun htr ↦ ?_⟩
  · rw [← hP g, Units.val_mul, Units.val_mul, Matrix.trace_units_conj']
  · have htr_alg (a : k[G]) :
        Matrix.trace (matrixAlgHom σ₁ a) = Matrix.trace (matrixAlgHom σ₂ a) := by
      induction a using MonoidAlgebra.induction_on with
      | of g => rw [matrixAlgHom_of, matrixAlgHom_of, htr g]
      | add x y hx hy => rw [map_add, map_add, Matrix.trace_add, Matrix.trace_add, hx, hy]
      | smul c x hx => rw [map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, hx]
    have hsurj₁ := matrixAlgHom_surjective_of_isIrreducibleMatrixRep h₁
    have hsurj₂ := matrixAlgHom_surjective_of_isIrreducibleMatrixRep h₂
    have hnt : Nontrivial (n → k) := h₁.nontrivial
    have : Nonempty n := by
      by_contra! hn
      exact not_subsingleton (n → k) inferInstance
    have h_eq (a b : k[G]) (hab : matrixAlgHom σ₁ a = matrixAlgHom σ₁ b) :
        matrixAlgHom σ₂ a = matrixAlgHom σ₂ b := by
      rw [← sub_eq_zero, ← map_sub] at hab ⊢
      rw [Matrix.ext_iff_trace_mul_left]
      intro M
      obtain ⟨x, rfl⟩ := hsurj₂ M
      rw [Matrix.mul_zero, Matrix.trace_zero, ← map_mul, ← htr_alg (x * (a - b)), map_mul, hab,
        Matrix.mul_zero, Matrix.trace_zero]
    choose sec hsec using hsurj₁
    let f : Matrix n n k →ₐ[k] Matrix n n k :=
      { toFun M := matrixAlgHom σ₂ (sec M)
        map_one' := by simpa only [map_one] using h_eq (sec 1) 1 (by rw [hsec, map_one])
        map_mul' M N := by
          simpa only [map_mul] using
            h_eq (sec (M * N)) (sec M * sec N) (by rw [hsec, map_mul, hsec, hsec])
        map_zero' := by simpa only [map_zero] using h_eq (sec 0) 0 (by rw [hsec, map_zero])
        map_add' M N := by
          simpa only [map_add] using
            h_eq (sec (M + N)) (sec M + sec N) (by rw [hsec, map_add, hsec, hsec])
        commutes' c := by
          simpa only [AlgHom.commutes] using
            h_eq (sec (algebraMap k _ c)) (algebraMap k _ c) (by rw [hsec, AlgHom.commutes]) }
    obtain ⟨u, hu⟩ := TauCeti.skolemNoether k (AlgHom.id k (Matrix n n k)) f
    refine ⟨u⁻¹, fun g ↦ Units.ext ?_⟩
    have hg : f (σ₁ g : Matrix n n k) = (σ₂ g : Matrix n n k) := by
      have hsec_g : matrixAlgHom σ₁ (sec (σ₁ g)) = matrixAlgHom σ₁ (MonoidAlgebra.of k G g) := by
        rw [hsec, matrixAlgHom_of]
      simpa [f, matrixAlgHom_of] using h_eq _ _ hsec_g
    simpa [hg] using (hu (σ₁ g : Matrix n n k)).symm

end Field

/-! ### Reducible rank-2 counterexample and nontrivial irreducibility witnesses -/

section RankTwoWitnesses

private lemma unipotentFinTwo_zero {R : Type*} [Semiring R] :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : R) else if i = 0 ∧ j = 1 then (0 : R) else 0) =
      1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma unipotentFinTwo_mul {R : Type*} [Semiring R] (a b : R) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then a else 0) *
      (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then b else 0) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then a + b else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The rank-`2` unipotent matrix representation of `Multiplicative ℤ` over a ring `R` sending
`Multiplicative.ofAdd m` to the upper-unitriangular matrix with `1` on the diagonal and `(m : R)`
in entry `(0, 1)`. -/
def intUnipotentFinTwo (R : Type*) [Ring R] :
    Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun m :=
    let c : R := ((Multiplicative.toAdd m : ℤ) : R)
    ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then c else 0,
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -c else 0,
      by rw [unipotentFinTwo_mul, add_neg_cancel, unipotentFinTwo_zero],
      by rw [unipotentFinTwo_mul, neg_add_cancel, unipotentFinTwo_zero]⟩
  map_one' := Units.ext <| by
    change (Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : R) else if i = 0 ∧ j = 1 then (((0 : ℤ) : R)) else 0) = 1
    rw [Int.cast_zero, unipotentFinTwo_zero]
  map_mul' m₁ m₂ := Units.ext <| by
    change (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : R)
        else if i = 0 ∧ j = 1 then ((Multiplicative.toAdd (m₁ * m₂) : ℤ) : R) else 0) = _
    rw [toAdd_mul, Int.cast_add, ← unipotentFinTwo_mul]
    rfl

/-- Matrix-entry evaluation formula for `Representation.intUnipotentFinTwo`. -/
@[simp, grind =]
theorem intUnipotentFinTwo_apply_val (R : Type*) [Ring R] (m : Multiplicative ℤ) (i j : Fin 2) :
    ((intUnipotentFinTwo R m : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
        i j =
      if i = j then 1 else if i = 0 ∧ j = 1 then ((Multiplicative.toAdd m : ℤ) : R) else 0 :=
  rfl

/-- Every element in the image of `intUnipotentFinTwo R` has matrix trace `2`. -/
@[simp]
theorem trace_intUnipotentFinTwo (R : Type*) [Ring R] (m : Multiplicative ℤ) :
    Matrix.trace (intUnipotentFinTwo R m : Matrix (Fin 2) (Fin 2) R) = 2 := by
  rw [Matrix.trace_fin_two]
  simp [intUnipotentFinTwo_apply_val, one_add_one_eq_two]

/-- Over any ring `R`, `intUnipotentFinTwo R` and the trivial rank-`2` representation `1` have
identical matrix trace `2` at every `m : Multiplicative ℤ`. -/
theorem trace_intUnipotentFinTwo_eq_trace_one (R : Type*) [Ring R] (m : Multiplicative ℤ) :
    Matrix.trace (intUnipotentFinTwo R m : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace ((1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) R) m :
        Matrix (Fin 2) (Fin 2) R) := by
  rw [trace_intUnipotentFinTwo, MonoidHom.one_apply, Units.val_one, Matrix.trace_fin_two]
  simp [one_add_one_eq_two]

/-- Over any nontrivial ring `R` (in particular over any field `k` of arbitrary characteristic),
`intUnipotentFinTwo R` and the trivial representation `1` are not `GL (Fin 2) R`-conjugate. -/
theorem not_exists_conj_intUnipotentFinTwo_one (R : Type*) [Ring R] [Nontrivial R] :
    ¬ ∃ P : Matrix.GeneralLinearGroup (Fin 2) R,
        ∀ m : Multiplicative ℤ,
          P⁻¹ * intUnipotentFinTwo R m * P =
            (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) R) m := by
  rintro ⟨P, hP⟩
  have h1 := hP (Multiplicative.ofAdd 1)
  rw [MonoidHom.one_apply] at h1
  have hu : intUnipotentFinTwo R (Multiplicative.ofAdd 1) = 1 := by
    calc
      intUnipotentFinTwo R (Multiplicative.ofAdd 1) =
          P * (P⁻¹ * intUnipotentFinTwo R (Multiplicative.ofAdd 1) * P) * P⁻¹ := by group
      _ = P * 1 * P⁻¹ := by rw [h1]
      _ = 1 := by group
  have h01 := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 2) R ↦ (M : Matrix (Fin 2) (Fin 2) R) 0 1) hu
  simp [intUnipotentFinTwo_apply_val] at h01

/-- **Sharpness of irreducibility in Brauer--Nesbitt**: over any field `k` (of arbitrary
characteristic), there exist two rank-`2` representations of `Multiplicative ℤ` with identical
matrix traces on all of `Multiplicative ℤ` that are not `GL (Fin 2) k`-conjugate. -/
theorem exists_trace_eq_and_not_exists_conj_fin_two (k : Type*) [Field k] :
    ∃ σ₁ σ₂ : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k,
      (∀ m : Multiplicative ℤ,
        Matrix.trace (σ₁ m : Matrix (Fin 2) (Fin 2) k) =
          Matrix.trace (σ₂ m : Matrix (Fin 2) (Fin 2) k)) ∧
        ¬ ∃ P : Matrix.GeneralLinearGroup (Fin 2) k,
            ∀ m : Multiplicative ℤ, P⁻¹ * σ₁ m * P = σ₂ m :=
  ⟨intUnipotentFinTwo k, 1, trace_intUnipotentFinTwo_eq_trace_one k,
    not_exists_conj_intUnipotentFinTwo_one k⟩

/-- Over any field `k`, the tautological rank-`2` representation
`MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) k)` is irreducible. -/
theorem isIrreducibleMatrixRep_id_fin_two (k : Type*) [Field k] :
    IsIrreducibleMatrixRep (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) k)) := by
  rw [isIrreducibleMatrixRep_iff]
  let G := Matrix.GeneralLinearGroup (Fin 2) k
  let σ : G →* Matrix.GeneralLinearGroup (Fin 2) k := MonoidHom.id G
  let u₀₁ : G := Matrix.GeneralLinearGroup.transvection 0 1 (by decide) 1
  let u₁₀ : G := Matrix.GeneralLinearGroup.transvection 1 0 (by decide) 1
  let e₀₁ : k[G] := MonoidAlgebra.single u₀₁ 1 - MonoidAlgebra.single 1 1
  let e₁₀ : k[G] := MonoidAlgebra.single u₁₀ 1 - MonoidAlgebra.single 1 1
  have h₀₁ : matrixAlgHom σ e₀₁ = Matrix.single 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, e₀₁, u₀₁, Matrix.transvection]
  have h₁₀ : matrixAlgHom σ e₁₀ = Matrix.single 1 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, e₁₀, u₁₀, Matrix.transvection]
  have h₀₀ : matrixAlgHom σ (e₀₁ * e₁₀) = Matrix.single 0 0 1 := by
    rw [map_mul, h₀₁, h₁₀]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have h₁₁ : matrixAlgHom σ (e₁₀ * e₀₁) = Matrix.single 1 1 1 := by
    rw [map_mul, h₁₀, h₀₁]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine Representation.isIrreducible_of_asAlgebraHom_surjective (ofMatrixGL σ) fun f ↦ ?_
  let M : Matrix (Fin 2) (Fin 2) k := LinearMap.toMatrixAlgEquiv' f
  let r : k[G] := M 0 0 • (e₀₁ * e₁₀) + M 0 1 • e₀₁ + M 1 0 • e₁₀ + M 1 1 • (e₁₀ * e₀₁)
  have hr : matrixAlgHom σ r = M := by
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₀₀, h₀₁, h₁₀, h₁₁]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨r, ?_⟩
  rw [asAlgebraHom_ofMatrixGL, AlgHom.comp_apply, hr]
  exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' f

/-- Over any field `k` and monoid `G`, the trivial rank-`2` matrix representation
`1 : G →* Matrix.GeneralLinearGroup (Fin 2) k` is not irreducible. -/
theorem not_isIrreducibleMatrixRep_one_fin_two (k : Type*) [Field k] (G : Type*) [Monoid G] :
    ¬ IsIrreducibleMatrixRep (1 : G →* Matrix.GeneralLinearGroup (Fin 2) k) := by
  rw [isIrreducibleMatrixRep_iff]
  intro h
  let W : Subrepresentation (ofMatrixGL (1 : G →* Matrix.GeneralLinearGroup (Fin 2) k)) :=
    { toSubmodule := LinearMap.ker (LinearMap.proj (1 : Fin 2))
      apply_mem_toSubmodule _ _ hv := by simpa using hv }
  rcases eq_bot_or_eq_top W with hbot | htop
  · have he₀ : (Pi.single (0 : Fin 2) (1 : k)) ∈ W.toSubmodule := by simp [W]
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at he₀
    have h01 := congrFun he₀ 0
    simp at h01
  · have he₁ : (Pi.single (1 : Fin 2) (1 : k)) ∈ W.toSubmodule := by
      rw [htop, Subrepresentation.toSubmodule_top]
      exact Submodule.mem_top
    simp [W] at he₁

/-- Positive non-vacuity witness for `IsIrreducibleMatrixRep` on the nontrivial rank-`2` group
`Matrix.GeneralLinearGroup (Fin 2) k` over any field `k`. -/
theorem exists_isIrreducibleMatrixRep_fin_two (k : Type*) [Field k] :
    ∃ σ : Matrix.GeneralLinearGroup (Fin 2) k →* Matrix.GeneralLinearGroup (Fin 2) k,
      IsIrreducibleMatrixRep σ :=
  ⟨MonoidHom.id _, isIrreducibleMatrixRep_id_fin_two k⟩

/-- Negative non-vacuity witness for `IsIrreducibleMatrixRep` on the nontrivial rank-`2` group
`Matrix.GeneralLinearGroup (Fin 2) k` over any field `k`. -/
theorem exists_not_isIrreducibleMatrixRep_fin_two (k : Type*) [Field k] :
    ∃ σ : Matrix.GeneralLinearGroup (Fin 2) k →* Matrix.GeneralLinearGroup (Fin 2) k,
      ¬ IsIrreducibleMatrixRep σ :=
  ⟨1, not_isIrreducibleMatrixRep_one_fin_two k _⟩

end RankTwoWitnesses

end Representation
