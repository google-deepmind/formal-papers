/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.GainSwitching
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Unitary Matrix Representations of Gain Graphs and `π`-Cospectrality

Representation-theoretic spectral theory for `G`-gain graphs extending
`PaperLib.Combinatorics.SpectralGraph.GainSwitching`:

1. **Block extensions and canonical unitary representations (`MonoidAlgebra.repMatrix`,
   `Matrix.trivialUnitary`, `Matrix.permUnitary`, `Circle.toUnitaryMatrix`,
   `Matrix.rootsOfUnityUnitary`)**:
   - Lifts a matrix unitary representation `π : G →* Matrix.unitaryGroup κ R` via
     `MonoidAlgebra.liftUnitary R π` and extends it entrywise to block matrices
     `MonoidAlgebra.repMatrix R π : Matrix V₁ V₂ (MonoidAlgebra R G) → Matrix (V₁ × κ) (V₂ × κ) R`,
     preserving matrix algebraic operations (`zero`, `one`, `add`, `sub`, `mul`, `pow`,
     conjugate transpose, Hermitianity, and submatrices) as well as conjugacy-class trace
     factoring.
   - Provides the trivial unitary representation (`Matrix.trivialUnitary`), the symmetric-group
     permutation matrix representation (`Matrix.permUnitary`), the one-dimensional `Circle`
     identical representation (`Circle.toUnitaryMatrix`), and its restriction
     `Matrix.rootsOfUnityUnitary n` to `rootsOfUnity n ℂ`.
2. **Represented adjacency matrices and `π`-cospectrality (`GainGraph.repAdjMatrix`,
   `GainGraph.ArePiCospectral`)**:
   - Proves Hermitianity of `Γ.repAdjMatrix R π` ([CDD2021, Proposition 3.4]).
   - Defines `Γ₁.ArePiCospectral Γ₂ π` by equality of characteristic polynomials, develops
     equivalence-relation laws (`refl`, `symm`, `trans`), conjugation invariance
     (`arePiCospectral_of_conj`, `arePiCospectral_of_conj_monoidAlgebra`), and specialization
     to ordinary graph cospectrality via `Matrix.trivialUnitary`
     (`arePiCospectral_trivialUnitary_iff`).
3. **Newton identities and spectral-moment equivalence
   (`Matrix.IsHermitian.charpoly_eq_iff_trace_pow_eq`)**:
   - Proves from `MvPolynomial.mul_esymm_eq_sum` that two Hermitian matrices over `[RCLike 𝕜]`
     have equal characteristic polynomials if and only if they have equal size and equal power
     traces for all `h ≥ 1`, yielding `GainGraph.arePiCospectral_iff_trace_pow_eq`.
4. **Cavaleri–Donno completeness (`GainGraph.areGCospectral_iff_forall_unitary_fin`,
   [CD2022, Theorem 4.14])**:
   - Shows `AreGCospectral.arePiCospectral` for every group `G` (finite or infinite) and every
     unitary matrix representation `π`, as well as `AreSwitchingIso.arePiCospectral`.
   - For finite groups `G`, unitarizes a complete family of irreducible complex representations from
     `TauCeti.exists_irreducible_family_conjClasses` via
     `ContRepresentation.exists_isUnitary_congr_of_finite` and applies character completeness
     (`TauCeti.ClassFunction.eq_of_forall_characterPairing_ofCharacter_eq`) to prove that
     `π`-cospectrality for all finite-dimensional unitary representations implies `G`-cospectrality.
5. **Non-vacuity and separation witnesses**:
   - Concrete witnesses on `K₃` over `Equiv.Perm (Fin 3)` and `rootsOfUnity 4 ℂ` separating
     `trivialUnitary`-cospectrality from `permUnitary`/`rootsOfUnityUnitary`-cospectrality and
     `G`-cospectrality.

## Main declarations

* `Matrix.trivialUnitary`, `Matrix.permUnitary`, `Circle.toUnitaryMatrix`, `Circle.ofRootsOfUnity`,
  `Matrix.rootsOfUnityUnitary`.
* `MonoidAlgebra.unitaryClassChar`, `MonoidAlgebra.repMatrix`, `MonoidAlgebra.repMatrix_mul`,
  `MonoidAlgebra.repMatrix_pow`, `MonoidAlgebra.repMatrix_conjTranspose`,
  `MonoidAlgebra.repMatrix_submatrix`, `MonoidAlgebra.repMatrix_reindex`,
  `MonoidAlgebra.trace_repMatrix`.
* `SimpleGraph.GainGraph.repAdjMatrix`, `SimpleGraph.GainGraph.isHermitian_repAdjMatrix`,
  `SimpleGraph.GainGraph.ArePiCospectral`, `SimpleGraph.GainGraph.arePiCospectral_of_conj`,
  `SimpleGraph.GainGraph.arePiCospectral_of_conj_monoidAlgebra`,
  `SimpleGraph.GainGraph.AreSwitchingIso.arePiCospectral`.
* `Matrix.IsHermitian.charpoly_eq_iff_trace_pow_eq`,
  `SimpleGraph.GainGraph.arePiCospectral_iff_trace_pow_eq`.
* `SimpleGraph.GainGraph.AreGCospectral.arePiCospectral`,
  `SimpleGraph.GainGraph.areGCospectral_of_forall_unitary`,
  `SimpleGraph.GainGraph.areGCospectral_iff_forall_unitary_fin`.
* `SimpleGraph.GainGraph.arePiCospectral_trivial_and_not_perm_fin_three`,
  `SimpleGraph.GainGraph.rootsOfUnity_four_repAdjMatrix_witness`.

## References

* Aida Abiad, Francesco Belardo, Antonina P. Khramova, *A switching method for constructing
  cospectral gain graphs*, arXiv:2304.03555 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix GroupStarAlgebra

universe u v w

/-! ### 1. Canonical Unitary Representations and Block Matrix Extensions -/

namespace Matrix

section CanonicalUnitary

variable {G κ R : Type*}

/-- The trivial unitary matrix representation sending every element of `G` to `1` in
`Matrix.unitaryGroup κ R`. -/
def trivialUnitary (G κ R : Type*) [Group G] [Fintype κ] [DecidableEq κ] [CommRing R]
    [StarRing R] : G →* unitaryGroup κ R :=
  1

/-- Definitional characterization of `Matrix.trivialUnitary`. -/
theorem trivialUnitary_def (G κ R : Type*) [Group G] [Fintype κ] [DecidableEq κ] [CommRing R]
    [StarRing R] : (trivialUnitary G κ R : G →* unitaryGroup κ R) = 1 := rfl

/-- Every group element acts as the identity matrix under `Matrix.trivialUnitary`. -/
@[simp, grind =]
theorem coe_trivialUnitary_apply [Group G] [Fintype κ] [DecidableEq κ] [CommRing R] [StarRing R]
    (g : G) : ((trivialUnitary G κ R g : unitaryGroup κ R) : Matrix κ κ R) = 1 := rfl

/-- The permutation unitary representation sending `σ : Equiv.Perm κ` to the unitary permutation
matrix `Matrix.permMatrixHom σ = (σ⁻¹).permMatrix R`. -/
def permUnitary (κ R : Type*) [Fintype κ] [DecidableEq κ] [CommRing R] [StarRing R] :
    Equiv.Perm κ →* unitaryGroup κ R where
  toFun σ := ⟨permMatrixHom σ, by
    rw [Unitary.mem_iff, star_eq_conjTranspose, permMatrixHom_apply, conjTranspose_permMatrix,
      inv_inv, ← permMatrix_mul, ← permMatrix_mul, mul_inv_cancel, inv_mul_cancel, permMatrix_one]
    exact ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext (permMatrixHom.map_one)
  map_mul' σ τ := Subtype.ext (permMatrixHom.map_mul σ τ)

/-- Definitional matrix value of `Matrix.permUnitary`. -/
theorem permUnitary_def [Fintype κ] [DecidableEq κ] [CommRing R] [StarRing R] (σ : Equiv.Perm κ) :
    ((permUnitary κ R σ : unitaryGroup κ R) : Matrix κ κ R) = permMatrixHom σ := rfl

/-- Underlying matrix of `Matrix.permUnitary κ R σ` equals `(σ⁻¹).permMatrix R`. -/
@[simp, grind =]
theorem coe_permUnitary_apply [Fintype κ] [DecidableEq κ] [CommRing R] [StarRing R]
    (σ : Equiv.Perm κ) :
    ((permUnitary κ R σ : unitaryGroup κ R) : Matrix κ κ R) = (σ⁻¹).permMatrix R := rfl

/-- When a permutation satisfies `σ⁻¹ = σ` (for instance an involution), `Matrix.permUnitary` sends
`σ` directly to `σ.permMatrix R`. -/
theorem coe_permUnitary_of_inv_eq [Fintype κ] [DecidableEq κ] [CommRing R] [StarRing R]
    {σ : Equiv.Perm κ} (hσ : σ⁻¹ = σ) :
    ((permUnitary κ R σ : unitaryGroup κ R) : Matrix κ κ R) = σ.permMatrix R := by
  rw [coe_permUnitary_apply, hσ]

/-- Over any nontrivial commutative `*`-ring `R`, `Matrix.permUnitary κ R` is faithful. -/
theorem permUnitary_injective [Fintype κ] [DecidableEq κ] [CommRing R] [StarRing R] [Nontrivial R] :
    Function.Injective (permUnitary κ R) := by
  intro σ τ hst
  have hmat : (σ⁻¹).permMatrix R = (τ⁻¹).permMatrix R := by
    simpa only [coe_permUnitary_apply] using congrArg Subtype.val hst
  refine inv_injective (Equiv.Perm.ext fun j ↦ ?_)
  have hj := congrArg (fun M : Matrix κ κ R ↦ M j (σ⁻¹ j)) hmat
  by_cases heq : σ⁻¹ j = τ⁻¹ j
  · exact heq
  · exfalso
    have h10 : (1 : R) = 0 := by
      simpa only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, ite_true, Ne.symm heq, ite_false] using hj
    exact one_ne_zero h10

end CanonicalUnitary

end Matrix

namespace Circle

/-- Canonical one-dimensional unitary matrix representation embedding the unit circle `Circle` into
`Matrix.unitaryGroup (Fin 1) ℂ`. -/
noncomputable def toUnitaryMatrix : Circle →* Matrix.unitaryGroup (Fin 1) ℂ where
  toFun z := ⟨Matrix.diagonal fun _ ↦ (z : ℂ), by
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> funext i <;> simp [← coe_inv_eq_conj]⟩
  map_one' := Subtype.ext <| by
    change Matrix.diagonal (fun _ : Fin 1 ↦ ((1 : Circle) : ℂ)) = 1
    simp [Matrix.diagonal_one]
  map_mul' z w := Subtype.ext <| by
    change Matrix.diagonal (fun _ : Fin 1 ↦ ((z * w : Circle) : ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (z : ℂ)) * Matrix.diagonal (fun _ : Fin 1 ↦ (w : ℂ))
    simp [Matrix.diagonal_mul_diagonal]

/-- Underlying matrix of `Circle.toUnitaryMatrix z`. -/
theorem toUnitaryMatrix_def (z : Circle) :
    ((toUnitaryMatrix z : Matrix.unitaryGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.diagonal fun _ ↦ (z : ℂ) := rfl

/-- Entrywise formula for `Circle.toUnitaryMatrix z`. -/
@[simp, grind =]
theorem coe_toUnitaryMatrix_apply (z : Circle) (i j : Fin 1) :
    ((toUnitaryMatrix z : Matrix.unitaryGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) i j =
      (z : ℂ) := by
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp [toUnitaryMatrix_def]

/-- Canonical embedding of the complex `n`-th roots of unity `rootsOfUnity n ℂ` into `Circle`. -/
noncomputable def ofRootsOfUnity (n : ℕ) [NeZero n] : rootsOfUnity n ℂ →* Circle where
  toFun ζ := ⟨((ζ : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property)⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Coercion to `ℂ` of `Circle.ofRootsOfUnity n ζ`. -/
@[simp, grind =]
theorem coe_ofRootsOfUnity_apply (n : ℕ) [NeZero n] (ζ : rootsOfUnity n ℂ) :
    ((ofRootsOfUnity n ζ : Circle) : ℂ) = ((ζ : ℂˣ) : ℂ) := rfl

/-- `Circle.ofRootsOfUnity n` is injective. -/
theorem ofRootsOfUnity_injective (n : ℕ) [NeZero n] :
    Function.Injective (ofRootsOfUnity n) := by
  intro a b hab
  apply rootsOfUnity.coe_injective
  simpa only [coe_ofRootsOfUnity_apply] using congrArg Subtype.val hab

end Circle

namespace Matrix

/-- The canonical 1-dimensional identical unitary representation of `rootsOfUnity n ℂ`. -/
noncomputable def rootsOfUnityUnitary (n : ℕ) [NeZero n] :
    rootsOfUnity n ℂ →* unitaryGroup (Fin 1) ℂ :=
  Circle.toUnitaryMatrix.comp (Circle.ofRootsOfUnity n)

/-- Definitional formula for `Matrix.rootsOfUnityUnitary`. -/
theorem rootsOfUnityUnitary_def (n : ℕ) [NeZero n] :
    rootsOfUnityUnitary n = Circle.toUnitaryMatrix.comp (Circle.ofRootsOfUnity n) := rfl

/-- Entrywise evaluation of `Matrix.rootsOfUnityUnitary n ζ`. -/
@[simp, grind =]
theorem coe_rootsOfUnityUnitary_apply (n : ℕ) [NeZero n] (ζ : rootsOfUnity n ℂ) (i j : Fin 1) :
    ((rootsOfUnityUnitary n ζ : unitaryGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) i j =
      ((ζ : ℂˣ) : ℂ) := by
  simp [rootsOfUnityUnitary_def]

end Matrix

namespace MonoidAlgebra

section RepMatrix

open TauCeti.MonoidAlgebra

variable (R : Type*) [CommRing R] [StarRing R]
variable {G V V₁ V₂ V₃ W₁ W₂ κ : Type*} [Group G] [Fintype κ] [DecidableEq κ]

/-- `MonoidAlgebra.liftUnitary R` evaluated on the trivial unitary representation equals
scalar multiplication of `1 : Matrix κ κ R` by the augmentation
`TauCeti.MonoidAlgebra.augmentation`. -/
theorem liftUnitary_trivialUnitary (x : MonoidAlgebra R G) :
    liftUnitary R (Matrix.trivialUnitary G κ R) x =
      augmentation R G x • (1 : Matrix κ κ R) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, add_smul, hx, hy]
  | single g r =>
    rw [liftUnitary_apply_single, Matrix.coe_trivialUnitary_apply, augmentation_single]

/-- Evaluating `MonoidAlgebra.liftUnitary R (Matrix.trivialUnitary G (Fin 1) R) x` at `(0, 0)`
recovers the augmentation of `x`. -/
@[simp, grind =]
theorem liftUnitary_trivialUnitary_fin_one (x : MonoidAlgebra R G) (i j : Fin 1) :
    liftUnitary R (Matrix.trivialUnitary G (Fin 1) R) x i j = augmentation R G x := by
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp [liftUnitary_trivialUnitary]

/-- Entrywise evaluation of `MonoidAlgebra.liftUnitary ℂ Circle.toUnitaryMatrix x` recovers the
linear extension `x.coeff.sum fun z c ↦ c * (z : ℂ)` of the identical representation. -/
theorem liftUnitary_circleToUnitaryMatrix (x : MonoidAlgebra ℂ Circle) (i j : Fin 1) :
    liftUnitary ℂ Circle.toUnitaryMatrix x i j = x.coeff.sum fun z c ↦ c * (z : ℂ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [Finsupp.sum_zero_index]
  | add x y hx hy =>
    rw [map_add, Matrix.add_apply, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single z c =>
    rw [liftUnitary_apply_single, Matrix.smul_apply, Circle.coe_toUnitaryMatrix_apply,
      smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- Entrywise evaluation of `MonoidAlgebra.liftUnitary ℂ (Matrix.rootsOfUnityUnitary n) x` recovers
`x.coeff.sum fun ζ c ↦ c * ((ζ : ℂˣ) : ℂ)`. -/
theorem liftUnitary_rootsOfUnityUnitary (n : ℕ) [NeZero n]
    (x : MonoidAlgebra ℂ (rootsOfUnity n ℂ)) (i j : Fin 1) :
    liftUnitary ℂ (Matrix.rootsOfUnityUnitary n) x i j =
      x.coeff.sum fun ζ c ↦ c * ((ζ : ℂˣ) : ℂ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [Finsupp.sum_zero_index]
  | add x y hx hy =>
    rw [map_add, Matrix.add_apply, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single ζ c =>
    rw [liftUnitary_apply_single, Matrix.smul_apply, Matrix.coe_rootsOfUnityUnitary_apply,
      smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- Conjugating an element of `MonoidAlgebra R G` preserves the trace of its image under
`MonoidAlgebra.liftUnitary R π`. -/
theorem trace_liftUnitary_conj (π : G →* Matrix.unitaryGroup κ R) (u : G)
    (x : MonoidAlgebra R G) :
    Matrix.trace (liftUnitary R π (single u 1 * x * single u⁻¹ 1)) =
      Matrix.trace (liftUnitary R π x) := by
  rw [map_mul, map_mul, liftUnitary_apply_single, liftUnitary_apply_single, one_smul, one_smul,
    Matrix.trace_mul_comm _ ((π u⁻¹ : Matrix.unitaryGroup κ R) : Matrix κ κ R),
    ← Matrix.mul_assoc, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one,
    OneMemClass.coe_one, Matrix.one_mul]

/-- Character of a unitary matrix representation `π` descended to `ConjClasses G`. -/
noncomputable def unitaryClassChar (π : G →* Matrix.unitaryGroup κ R) : ConjClasses G → R :=
  Quotient.lift (s := IsConj.setoid G)
    (fun g ↦ Matrix.trace ((π g : Matrix.unitaryGroup κ R) : Matrix κ κ R))
    (fun _ b hab ↦ by
      obtain ⟨u, rfl⟩ := isConj_iff.mp hab.symm
      rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        OneMemClass.coe_one, Matrix.one_mul])

/-- Evaluating `MonoidAlgebra.unitaryClassChar R π` on `ConjClasses.mk g`. -/
@[simp, grind =]
theorem unitaryClassChar_mk (π : G →* Matrix.unitaryGroup κ R) (g : G) :
    unitaryClassChar R π (ConjClasses.mk g) =
      Matrix.trace ((π g : Matrix.unitaryGroup κ R) : Matrix κ κ R) := rfl

/-- The trace functional `x ↦ Matrix.trace (liftUnitary R π x)` on `MonoidAlgebra R G` agrees
with evaluation against `unitaryClassChar R π` over `classTraceLinearMap R G x`. -/
theorem trace_liftUnitary_eq_sum_classTrace (π : G →* Matrix.unitaryGroup κ R)
    (x : MonoidAlgebra R G) :
    Matrix.trace (liftUnitary R π x) =
      (classTraceLinearMap R G x).sum fun C c ↦ c * unitaryClassChar R π C := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [Finsupp.sum_zero_index]
  | add x y hx hy =>
    rw [map_add, Matrix.trace_add, hx, hy, map_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single g r =>
    simp only [liftUnitary_apply_single, Matrix.trace_smul, smul_eq_mul,
      classTraceLinearMap_single]
    rw [Finsupp.sum_single_index (zero_mul _), unitaryClassChar_mk]

/-- Natural block-matrix extension `M_{V₁, V₂}(R[G]) → M_{V₁ × κ, V₂ × κ}(R)` induced by a
unitary matrix representation `π : G →* Matrix.unitaryGroup κ R`. -/
noncomputable def repMatrix (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) : Matrix (V₁ × κ) (V₂ × κ) R :=
  Matrix.comp V₁ V₂ κ κ R (A.map (liftUnitary R π))

/-- Definitional unfolding of `MonoidAlgebra.repMatrix`. -/
theorem repMatrix_def (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) :
    repMatrix R π A = Matrix.comp V₁ V₂ κ κ R (A.map (liftUnitary R π)) := rfl

/-- Entrywise evaluation of `MonoidAlgebra.repMatrix`. -/
@[simp, grind =]
theorem repMatrix_apply (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) (v₁ : V₁) (a : κ) (v₂ : V₂) (b : κ) :
    repMatrix R π A (v₁, a) (v₂, b) = liftUnitary R π (A v₁ v₂) a b := rfl

/-- `repMatrix` maps `0` to `0`. -/
@[simp]
theorem repMatrix_zero (π : G →* Matrix.unitaryGroup κ R) :
    repMatrix R π (0 : Matrix V₁ V₂ (MonoidAlgebra R G)) = 0 := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩; simp

/-- `repMatrix` maps `1` to `1`. -/
@[simp]
theorem repMatrix_one [DecidableEq V] (π : G →* Matrix.unitaryGroup κ R) :
    repMatrix R π (1 : Matrix V V (MonoidAlgebra R G)) = 1 := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩
  by_cases hv : v₁ = v₂
  · subst hv; simp [Matrix.one_apply]
  · simp [hv]

/-- `repMatrix` preserves negation. -/
@[simp]
theorem repMatrix_neg (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) :
    repMatrix R π (-A) = -repMatrix R π A := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩; simp

/-- `repMatrix` preserves addition. -/
@[simp]
theorem repMatrix_add (π : G →* Matrix.unitaryGroup κ R)
    (A B : Matrix V₁ V₂ (MonoidAlgebra R G)) :
    repMatrix R π (A + B) = repMatrix R π A + repMatrix R π B := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩; simp

/-- `repMatrix` preserves subtraction. -/
@[simp]
theorem repMatrix_sub (π : G →* Matrix.unitaryGroup κ R)
    (A B : Matrix V₁ V₂ (MonoidAlgebra R G)) :
    repMatrix R π (A - B) = repMatrix R π A - repMatrix R π B := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩; simp

/-- `repMatrix` preserves `R`-scalar multiplication. -/
@[simp]
theorem repMatrix_smul (π : G →* Matrix.unitaryGroup κ R) (r : R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) :
    repMatrix R π (r • A) = r • repMatrix R π A := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩; simp

/-- `repMatrix` is multiplicative for arbitrary conformable rectangular matrices. -/
theorem repMatrix_mul [Fintype V₂] (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) (B : Matrix V₂ V₃ (MonoidAlgebra R G)) :
    repMatrix R π (A * B) = repMatrix R π A * repMatrix R π B := by
  ext ⟨v₁, a⟩ ⟨v₃, c⟩
  simp only [repMatrix_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun v₂ _ ↦ ?_, Fintype.sum_prod_type]
  simp [Matrix.mul_apply]

/-- `repMatrix` preserves matrix powers. -/
@[simp]
theorem repMatrix_pow [Fintype V] [DecidableEq V] (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V V (MonoidAlgebra R G)) (h : ℕ) :
    repMatrix R π (A ^ h) = repMatrix R π A ^ h := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ, pow_succ, repMatrix_mul, ih]

/-- `repMatrix` commutes with conjugate transpose (`star`). -/
@[simp]
theorem repMatrix_conjTranspose (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) :
    (repMatrix R π A)ᴴ = repMatrix R π Aᴴ := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩
  simp only [Matrix.conjTranspose_apply, repMatrix_apply, map_star]
  rfl

/-- `repMatrix` preserves Hermitian matrices. -/
theorem repMatrix_isHermitian (π : G →* Matrix.unitaryGroup κ R)
    {A : Matrix V V (MonoidAlgebra R G)} (hA : A.IsHermitian) :
    (repMatrix R π A).IsHermitian := by
  rw [Matrix.IsHermitian, repMatrix_conjTranspose, hA.eq]

/-- `repMatrix` commutes with `Matrix.submatrix` under `(Prod.map f id, Prod.map g id)`. -/
@[simp]
theorem repMatrix_submatrix (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) (f : W₁ → V₁) (g : W₂ → V₂) :
    repMatrix R π (A.submatrix f g) =
      (repMatrix R π A).submatrix (Prod.map f id) (Prod.map g id) := rfl

/-- `repMatrix` commutes with `Matrix.reindex` along `Equiv.prodCongr e (Equiv.refl κ)`. -/
theorem repMatrix_reindex (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂) :
    repMatrix R π (A.reindex e₁ e₂) =
      (repMatrix R π A).reindex (Equiv.prodCongr e₁ (Equiv.refl κ))
        (Equiv.prodCongr e₂ (Equiv.refl κ)) := rfl

/-- A matrix `M : Matrix V₁ V₂ R` lifted along `singleOneRingHom` acts via `M` tensored with
`1 : Matrix κ κ R`. -/
theorem repMatrix_map_singleOneRingHom (π : G →* Matrix.unitaryGroup κ R)
    (M : Matrix V₁ V₂ R) :
    repMatrix R π (M.map singleOneRingHom) =
      Matrix.comp V₁ V₂ κ κ R (M.map fun c ↦ c • (1 : Matrix κ κ R)) := by
  ext ⟨v₁, a⟩ ⟨v₂, b⟩
  simp [repMatrix_apply, singleOneRingHom_apply]

/-- Trace of `repMatrix R π A` equals the trace of `liftUnitary R π (Matrix.trace A)`. -/
theorem trace_repMatrix [Fintype V] (π : G →* Matrix.unitaryGroup κ R)
    (A : Matrix V V (MonoidAlgebra R G)) :
    Matrix.trace (repMatrix R π A) = Matrix.trace (liftUnitary R π (Matrix.trace A)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, map_sum,
    Matrix.sum_apply, repMatrix_apply]
  exact Finset.sum_comm

/-- For the trivial 1-dimensional representation `Matrix.trivialUnitary G (Fin 1) R`,
`repMatrix` after reindexing along `Equiv.prodPUnit` agrees with `augmentation` entrywise. -/
theorem repMatrix_trivialUnitary_fin_one (A : Matrix V₁ V₂ (MonoidAlgebra R G))
    (v₁ : V₁) (v₂ : V₂) (a b : Fin 1) :
    repMatrix R (Matrix.trivialUnitary G (Fin 1) R) A (v₁, a) (v₂, b) =
      augmentation R G (A v₁ v₂) := by
  simp

end RepMatrix

end MonoidAlgebra

/-! ### 2. Represented Adjacency Matrices and `π`-Cospectrality -/

namespace SimpleGraph

namespace GainGraph

section PiCospectral

variable {V V₁ V₂ V₃ G κ : Type*} [Group G] [Fintype κ] [DecidableEq κ]

/-- The represented adjacency matrix `π(A_{(Γ, ψ)})` of a `G`-gain graph `Γ` with respect to a
unitary matrix representation `π : G →* Matrix.unitaryGroup κ R`. -/
noncomputable def repAdjMatrix (R : Type*) [CommRing R] [StarRing R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (π : G →* Matrix.unitaryGroup κ R) :
    Matrix (V × κ) (V × κ) R :=
  MonoidAlgebra.repMatrix R π (Γ.adjMatrix R)

/-- Definitional unfolding of `SimpleGraph.GainGraph.repAdjMatrix`. -/
theorem repAdjMatrix_def (R : Type*) [CommRing R] [StarRing R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (π : G →* Matrix.unitaryGroup κ R) :
    Γ.repAdjMatrix R π = MonoidAlgebra.repMatrix R π (Γ.adjMatrix R) := rfl

/-- Entrywise evaluation of `SimpleGraph.GainGraph.repAdjMatrix`. -/
@[simp, grind =]
theorem repAdjMatrix_apply (R : Type*) [CommRing R] [StarRing R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (π : G →* Matrix.unitaryGroup κ R)
    (u v : V) (a b : κ) :
    Γ.repAdjMatrix R π (u, a) (v, b) =
      if h : Γ.graph.Adj u v then ((π (Γ.gain ⟨(u, v), h⟩) : Matrix.unitaryGroup κ R) :
        Matrix κ κ R) a b else 0 := by
  by_cases h : Γ.graph.Adj u v
  · simp [repAdjMatrix_def, h]
  · simp [repAdjMatrix_def, h]

/-- The represented adjacency matrix of `Γ` with respect to any unitary matrix representation `π`
is Hermitian ([CDD2021, Proposition 3.4]). -/
theorem isHermitian_repAdjMatrix (R : Type*) [CommRing R] [StarRing R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (π : G →* Matrix.unitaryGroup κ R) :
    (Γ.repAdjMatrix R π).IsHermitian :=
  MonoidAlgebra.repMatrix_isHermitian R π (Γ.isHermitian_adjMatrix R)

/-- For the trivial 1-dimensional representation `Matrix.trivialUnitary G (Fin 1) R`,
`Γ.repAdjMatrix R π` matches `Γ.graph.adjMatrix R` up to the `(Fin 1)` factor. -/
theorem repAdjMatrix_trivialUnitary_fin_one (R : Type*) [CommRing R] [StarRing R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (u v : V) (a b : Fin 1) :
    Γ.repAdjMatrix R (Matrix.trivialUnitary G (Fin 1) R) (u, a) (v, b) =
      Γ.graph.adjMatrix R u v := by
  have hab : a = b := Subsingleton.elim a b
  subst hab
  by_cases h : Γ.graph.Adj u v
  · simp [h]
  · simp [h]

/-- Two finite `G`-gain graphs `Γ₁` and `Γ₂` are **`π`-cospectral** with respect to a unitary
matrix representation `π : G →* Matrix.unitaryGroup κ ℂ` when their complex represented adjacency
matrices have identical characteristic polynomials. -/
def ArePiCospectral [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (π : G →* Matrix.unitaryGroup κ ℂ) : Prop :=
  (Γ₁.repAdjMatrix ℂ π).charpoly = (Γ₂.repAdjMatrix ℂ π).charpoly

/-- Definitional characterization of `SimpleGraph.GainGraph.ArePiCospectral`. -/
theorem arePiCospectral_def [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (π : G →* Matrix.unitaryGroup κ ℂ) :
    Γ₁.ArePiCospectral Γ₂ π ↔
      (Γ₁.repAdjMatrix ℂ π).charpoly = (Γ₂.repAdjMatrix ℂ π).charpoly := Iff.rfl

/-- Reflexivity of `π`-cospectrality. -/
theorem ArePiCospectral.refl [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (π : G →* Matrix.unitaryGroup κ ℂ) :
    Γ.ArePiCospectral Γ π := rfl

/-- Symmetry of `π`-cospectrality. -/
@[symm]
theorem ArePiCospectral.symm [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : Γ₁.ArePiCospectral Γ₂ π) :
    Γ₂.ArePiCospectral Γ₁ π := Eq.symm h

/-- Transitivity of `π`-cospectrality. -/
@[trans]
theorem ArePiCospectral.trans [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G} {Γ₃ : GainGraph V₃ G}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] [DecidableRel Γ₃.graph.Adj]
    {π : G →* Matrix.unitaryGroup κ ℂ}
    (h₁₂ : Γ₁.ArePiCospectral Γ₂ π) (h₂₃ : Γ₂.ArePiCospectral Γ₃ π) :
    Γ₁.ArePiCospectral Γ₃ π := Eq.trans h₁₂ h₂₃

/-- `π`-cospectral gain graphs have equal representation-matrix dimensions. -/
theorem ArePiCospectral.card_prod_eq [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : Γ₁.ArePiCospectral Γ₂ π) :
    Fintype.card (V₁ × κ) = Fintype.card (V₂ × κ) := by
  have hdeg := congrArg Polynomial.natDegree h
  rwa [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at hdeg

/-- When `κ` is nonempty, `π`-cospectral gain graphs have equal vertex counts. -/
theorem ArePiCospectral.card_eq [Nonempty κ] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : Γ₁.ArePiCospectral Γ₂ π) :
    Fintype.card V₁ = Fintype.card V₂ := by
  have hmul : Fintype.card V₁ * Fintype.card κ = Fintype.card V₂ * Fintype.card κ := by
    simpa only [Fintype.card_prod] using h.card_prod_eq
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul

/-- Two `G`-gain graphs are `π`-cospectral for `Matrix.trivialUnitary G (Fin 1) ℂ` if and only if
their underlying simple graphs are cospectral in the sense of `SimpleGraph.AreCospectral`. -/
theorem arePiCospectral_trivialUnitary_iff [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] :
    Γ₁.ArePiCospectral Γ₂ (Matrix.trivialUnitary G (Fin 1) ℂ) ↔
      Γ₁.graph.AreCospectral Γ₂.graph := by
  have hcp (Γ : GainGraph V₁ G) [DecidableRel Γ.graph.Adj] :
      (Γ.repAdjMatrix ℂ (Matrix.trivialUnitary G (Fin 1) ℂ)).charpoly =
        (Γ.graph.adjMatrix ℂ).charpoly := by
    let e : V₁ × Fin 1 ≃ V₁ := Equiv.prodUnique V₁ (Fin 1)
    rw [← Matrix.charpoly_reindex e (Γ.repAdjMatrix ℂ (Matrix.trivialUnitary G (Fin 1) ℂ))]
    congr 1
    ext u v
    exact Γ.repAdjMatrix_trivialUnitary_fin_one ℂ (e.symm u).1 (e.symm v).1
      (e.symm u).2 (e.symm v).2
  have hcp₂ :
      (Γ₂.repAdjMatrix ℂ (Matrix.trivialUnitary G (Fin 1) ℂ)).charpoly =
        (Γ₂.graph.adjMatrix ℂ).charpoly := by
    let e : V₂ × Fin 1 ≃ V₂ := Equiv.prodUnique V₂ (Fin 1)
    rw [← Matrix.charpoly_reindex e (Γ₂.repAdjMatrix ℂ (Matrix.trivialUnitary G (Fin 1) ℂ))]
    congr 1
    ext u v
    exact Γ₂.repAdjMatrix_trivialUnitary_fin_one ℂ (e.symm u).1 (e.symm v).1
      (e.symm u).2 (e.symm v).2
  rw [arePiCospectral_def, hcp, hcp₂, SimpleGraph.areCospectral_def]
  have hmap (H : SimpleGraph V₁) [DecidableRel H.Adj] :
      (H.adjMatrix ℂ).charpoly = (H.adjMatrix ℝ).charpoly.map Complex.ofRealHom := by
    rw [← Matrix.charpoly_map]
    congr 1; ext u v; by_cases huv : H.Adj u v <;> simp [huv]
  have hmap₂ :
      (Γ₂.graph.adjMatrix ℂ).charpoly =
        (Γ₂.graph.adjMatrix ℝ).charpoly.map Complex.ofRealHom := by
    rw [← Matrix.charpoly_map]
    congr 1; ext u v; by_cases huv : Γ₂.graph.Adj u v <;> simp [huv]
  rw [hmap, hmap₂]
  exact (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective).eq_iff

end PiCospectral

end GainGraph

end SimpleGraph

/-! ### 3. Newton's Identities and Spectral-Moment Characterization -/

namespace Matrix

section NewtonMoments

private theorem esymm_eq_of_sum_pow_eq {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (x y : Fin n → K) (hp : ∀ k : ℕ, 1 ≤ k → k ≤ n → (∑ i, x i ^ k) = (∑ i, y i ^ k))
    (j : ℕ) :
    (Multiset.map x Finset.univ.val).esymm j = (Multiset.map y Finset.univ.val).esymm j := by
  by_cases hj : j ≤ n
  · induction j using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · simp
      · have hne : (((k + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hrec (z : Fin n → K) :
            ((k + 1 : ℕ) : K) * (Multiset.map z Finset.univ.val).esymm (k + 1) =
              (-1 : K) ^ (k + 1 + 1) *
                ∑ a ∈ Finset.antidiagonal (k + 1) with a.1 < k + 1,
                  (-1 : K) ^ a.1 * (Multiset.map z Finset.univ.val).esymm a.1 *
                    (∑ i : Fin n, z i ^ a.2) := by
          have hmv := congrArg (MvPolynomial.aeval z)
            (MvPolynomial.mul_esymm_eq_sum (Fin n) K (k + 1))
          simpa [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
            MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
            ← Multiset.map_map] using hmv
        have hsum :
            ∑ a ∈ Finset.antidiagonal (k + 1) with a.1 < k + 1,
              (-1 : K) ^ a.1 * (Multiset.map x Finset.univ.val).esymm a.1 *
                (∑ i : Fin n, x i ^ a.2) =
            ∑ a ∈ Finset.antidiagonal (k + 1) with a.1 < k + 1,
              (-1 : K) ^ a.1 * (Multiset.map y Finset.univ.val).esymm a.1 *
                (∑ i : Fin n, y i ^ a.2) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
          have ha2_pos : 1 ≤ a.2 := by omega
          have ha2_le : a.2 ≤ n := by omega
          rw [ih a.1 ha.2 (le_trans (le_of_lt ha.2) hj), hp a.2 ha2_pos ha2_le]
        have hmul := (hrec x).trans (by rw [hsum, ← hrec y])
        exact mul_left_cancel₀ hne hmul
  · have hlt : n < j := Nat.lt_of_not_ge hj
    have hx0 : (Multiset.map x Finset.univ.val).esymm j = 0 :=
      Multiset.esymm_of_card_lt (by simpa using hlt)
    have hy0 : (Multiset.map y Finset.univ.val).esymm j = 0 :=
      Multiset.esymm_of_card_lt (by simpa using hlt)
    rw [hx0, hy0]

private lemma prod_X_sub_C_eq_of_esymm_eq {K : Type*} [Field K] (s₁ s₂ : Multiset K)
    (hc : Multiset.card s₁ = Multiset.card s₂)
    (he : ∀ j : ℕ, s₁.esymm j = s₂.esymm j) :
    (s₁.map fun t ↦ Polynomial.X - Polynomial.C t).prod =
      (s₂.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [he j]

/-- Two Hermitian matrices over `[RCLike 𝕜]` (in particular over `ℝ` or `ℂ`) have identical
characteristic polynomials if and only if they have the same dimension and the same power traces
`trace (A ^ h) = trace (B ^ h)` for all `h ≥ 1`. -/
theorem IsHermitian.charpoly_eq_iff_trace_pow_eq {α β 𝕜 : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α 𝕜} {B : Matrix β β 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.charpoly = B.charpoly ↔
      Fintype.card α = Fintype.card β ∧ ∀ h : ℕ, 1 ≤ h → trace (A ^ h) = trace (B ^ h) := by
  constructor
  · intro hcp
    refine ⟨?_, fun h _ ↦ ?_⟩
    · have hdeg := congrArg Polynomial.natDegree hcp
      rwa [charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim] at hdeg
    · rw [hA.trace_pow_eq_sum_eigenvalues_pow, hB.trace_pow_eq_sum_eigenvalues_pow]
      have hroots := congrArg Polynomial.roots hcp
      rw [hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues] at hroots
      have hpow := congrArg (fun s : Multiset 𝕜 ↦ (s.map (· ^ h)).sum) hroots
      simpa [Multiset.map_map] using hpow
  · rintro ⟨hcard, htr⟩
    let n : ℕ := Fintype.card α
    let eα : α ≃ Fin n := Fintype.equivFin α
    let eβ : β ≃ Fin n := (Fintype.equivFin β).trans (finCongr hcard.symm)
    let x : Fin n → 𝕜 := fun i ↦ (hA.eigenvalues (eα.symm i) : 𝕜)
    let y : Fin n → 𝕜 := fun i ↦ (hB.eigenvalues (eβ.symm i) : 𝕜)
    have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ n → (∑ i : Fin n, x i ^ k) = (∑ i : Fin n, y i ^ k) := by
      intro k hk _
      calc
        ∑ i : Fin n, x i ^ k
            = ∑ a : α, (hA.eigenvalues a : 𝕜) ^ k :=
              Fintype.sum_equiv eα.symm _ _ fun _ ↦ rfl
        _ = trace (A ^ k) := (hA.trace_pow_eq_sum_eigenvalues_pow k).symm
        _ = trace (B ^ k) := htr k hk
        _ = ∑ b : β, (hB.eigenvalues b : 𝕜) ^ k := hB.trace_pow_eq_sum_eigenvalues_pow k
        _ = ∑ i : Fin n, y i ^ k := (Fintype.sum_equiv eβ.symm _ _ fun _ ↦ rfl).symm
    have he := fun j ↦ esymm_eq_of_sum_pow_eq n x y hpow j
    have hprod := prod_X_sub_C_eq_of_esymm_eq (Multiset.map x Finset.univ.val)
      (Multiset.map y Finset.univ.val) (by simp) he
    have hprodA : (∏ a : α, (Polynomial.X - Polynomial.C (hA.eigenvalues a : 𝕜))) =
        (Multiset.map x Finset.univ.val |>.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.map_map]
      exact (Fintype.prod_equiv eα.symm _ _ fun _ ↦ rfl).symm
    have hprodB : (∏ b : β, (Polynomial.X - Polynomial.C (hB.eigenvalues b : 𝕜))) =
        (Multiset.map y Finset.univ.val |>.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.map_map]
      exact (Fintype.prod_equiv eβ.symm _ _ fun _ ↦ rfl).symm
    rw [hA.charpoly_eq, hB.charpoly_eq, hprodA, hprodB, hprod]

end NewtonMoments

end Matrix

namespace SimpleGraph

namespace GainGraph

section PiCospectralMoments

variable {V₁ V₂ G κ : Type*} [Group G] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  [Fintype κ] [DecidableEq κ]

/-- Moment characterization of `π`-cospectrality: `Γ₁` and `Γ₂` are `π`-cospectral if and only if
`Fintype.card (V₁ × κ) = Fintype.card (V₂ × κ)` and
`Matrix.trace (Γ₁.repAdjMatrix ℂ π ^ h) = Matrix.trace (Γ₂.repAdjMatrix ℂ π ^ h)` for all
`h ≥ 1`. -/
theorem arePiCospectral_iff_trace_pow_eq
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (π : G →* Matrix.unitaryGroup κ ℂ) :
    Γ₁.ArePiCospectral Γ₂ π ↔
      Fintype.card (V₁ × κ) = Fintype.card (V₂ × κ) ∧
        ∀ h : ℕ, 1 ≤ h →
          Matrix.trace (Γ₁.repAdjMatrix ℂ π ^ h) = Matrix.trace (Γ₂.repAdjMatrix ℂ π ^ h) :=
  (Γ₁.isHermitian_repAdjMatrix ℂ π).charpoly_eq_iff_trace_pow_eq (Γ₂.isHermitian_repAdjMatrix ℂ π)

/-- Conjugation criterion for `π`-cospectrality: if `Q * R' = 1`, `R' * Q = 1`, and
`Γ₂.repAdjMatrix ℂ π = Q * Γ₁.repAdjMatrix ℂ π * R'`, then `Γ₁` and `Γ₂` are `π`-cospectral. -/
theorem arePiCospectral_of_conj (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (π : G →* Matrix.unitaryGroup κ ℂ)
    (Q : Matrix (V₂ × κ) (V₁ × κ) ℂ) (R' : Matrix (V₁ × κ) (V₂ × κ) ℂ)
    (hQR : Q * R' = 1) (hRQ : R' * Q = 1)
    (hconj : Γ₂.repAdjMatrix ℂ π = Q * Γ₁.repAdjMatrix ℂ π * R') :
    Γ₁.ArePiCospectral Γ₂ π := by
  rw [arePiCospectral_iff_trace_pow_eq]
  refine ⟨?_, fun h hh ↦ ?_⟩
  · have htr : Matrix.trace (Q * R') = Matrix.trace (R' * Q) := Matrix.trace_mul_comm Q R'
    rw [hQR, hRQ, Matrix.trace_one, Matrix.trace_one] at htr
    exact (Nat.cast_injective htr).symm
  · have hpow : ∀ k : ℕ, 1 ≤ k →
        Γ₂.repAdjMatrix ℂ π ^ k = Q * Γ₁.repAdjMatrix ℂ π ^ k * R' := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      induction m with
      | zero => simp [hconj]
      | succ m ih =>
        rw [Nat.add_right_comm, pow_succ, ih (by omega), hconj]
        calc
          (Q * Γ₁.repAdjMatrix ℂ π ^ (m + 1) * R') * (Q * Γ₁.repAdjMatrix ℂ π * R')
              = (Q * Γ₁.repAdjMatrix ℂ π ^ (m + 1)) * (R' * Q) * (Γ₁.repAdjMatrix ℂ π * R') := by
                simp only [Matrix.mul_assoc]
          _ = (Q * Γ₁.repAdjMatrix ℂ π ^ (m + 1)) *
                (1 : Matrix (V₁ × κ) (V₁ × κ) ℂ) * (Γ₁.repAdjMatrix ℂ π * R') := by
                rw [hRQ]
          _ = Q * (Γ₁.repAdjMatrix ℂ π ^ (m + 1) * Γ₁.repAdjMatrix ℂ π) * R' := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = Q * Γ₁.repAdjMatrix ℂ π ^ (m + 1 + 1) * R' := by rw [← pow_succ]
    rw [hpow h hh, Matrix.mul_assoc, Matrix.trace_mul_comm Q, Matrix.mul_assoc, hRQ,
      Matrix.mul_one]

/-- Conjugation criterion in the group algebra implies `π`-cospectrality for every unitary matrix
representation `π`. -/
theorem arePiCospectral_of_conj_monoidAlgebra (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (Q : Matrix V₂ V₁ (MonoidAlgebra ℂ G)) (R' : Matrix V₁ V₂ (MonoidAlgebra ℂ G))
    (hQR : Q * R' = 1) (hRQ : R' * Q = 1)
    (hconj : Γ₂.adjMatrix ℂ = Q * Γ₁.adjMatrix ℂ * R')
    (π : G →* Matrix.unitaryGroup κ ℂ) :
    Γ₁.ArePiCospectral Γ₂ π := by
  refine arePiCospectral_of_conj Γ₁ Γ₂ π (MonoidAlgebra.repMatrix ℂ π Q)
    (MonoidAlgebra.repMatrix ℂ π R') ?_ ?_ ?_
  · rw [← MonoidAlgebra.repMatrix_mul, hQR, MonoidAlgebra.repMatrix_one]
  · rw [← MonoidAlgebra.repMatrix_mul, hRQ, MonoidAlgebra.repMatrix_one]
  · rw [repAdjMatrix_def, hconj, MonoidAlgebra.repMatrix_mul, MonoidAlgebra.repMatrix_mul,
      repAdjMatrix_def]

end PiCospectralMoments

end GainGraph

end SimpleGraph

/-! ### 4. Equivalence of `G`-Cospectrality and `π`-Cospectrality (`[CD2022, Theorem 4.14]`) -/

namespace SimpleGraph

namespace GainGraph

section Theorem414

variable {V₁ V₂ G : Type*} [Group G] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- If `Γ₁` and `Γ₂` are `G`-cospectral, then they are `π`-cospectral for every unitary matrix
representation `π : G →* Matrix.unitaryGroup κ ℂ` (for any group `G`, finite or infinite). -/
theorem AreGCospectral.arePiCospectral {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (hgc : Γ₁.AreGCospectral Γ₂) (π : G →* Matrix.unitaryGroup κ ℂ) :
    Γ₁.ArePiCospectral Γ₂ π := by
  rw [arePiCospectral_iff_trace_pow_eq]
  refine ⟨by rw [Fintype.card_prod, Fintype.card_prod, hgc.card_eq], fun h hh ↦ ?_⟩
  rw [repAdjMatrix_def, repAdjMatrix_def, ← MonoidAlgebra.repMatrix_pow,
    ← MonoidAlgebra.repMatrix_pow, MonoidAlgebra.trace_repMatrix, MonoidAlgebra.trace_repMatrix,
    MonoidAlgebra.trace_liftUnitary_eq_sum_classTrace,
    MonoidAlgebra.trace_liftUnitary_eq_sum_classTrace, hgc.classTrace_trace_pow_eq hh]

/-- Switching-isomorphic finite `G`-gain graphs are `π`-cospectral for every unitary matrix
representation `π`. -/
theorem AreSwitchingIso.arePiCospectral {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (h : Γ₁.AreSwitchingIso Γ₂) (π : G →* Matrix.unitaryGroup κ ℂ) :
    Γ₁.ArePiCospectral Γ₂ π :=
  h.areGCospectral.arePiCospectral π

private noncomputable def unitaryGroupHomOfRep [Finite G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) :
    {π : G →* Matrix.unitaryGroup (Fin d) ℂ //
      ∀ g : G, Matrix.trace ((π g : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) = ρ.character g} := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let E := EuclideanSpace ℂ (Fin d)
  let eLp : (Fin d → ℂ) ≃ₗ[ℂ] E := (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm
  let πc : ContRepresentation ℂ G E := ContRepresentation.ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (eLp.conj (ρ g) : E →ₗ[ℂ] E)
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp [ContinuousLinearMap.mul_def] }
  let hw := ContRepresentation.exists_isUnitary_congr_of_finite πc
  let u : E ≃L[ℂ] E := Classical.choose hw
  let hu : (u.congr πc).IsUnitary := Classical.choose_spec hw
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let toMat : (E ≃ₗᵢ[ℂ] E) → Matrix (Fin d) (Fin d) ℂ :=
    fun f ↦ LinearMap.toMatrix b.toBasis b.toBasis f.toLinearEquiv.toLinearMap
  let π : G →* Matrix.unitaryGroup (Fin d) ℂ :=
    { toFun := fun g ↦ ⟨toMat (hu.toLinearIsometryEquiv g),
        (hu.toLinearIsometryEquiv g).toMatrix_mem_unitaryGroup b b⟩
      map_one' := Subtype.ext <| by
        change toMat (hu.toLinearIsometryEquiv 1) = 1
        have h1 : (hu.toLinearIsometryEquiv 1).toLinearEquiv.toLinearMap = LinearMap.id := by
          refine LinearMap.ext fun x ↦ ?_
          change hu.toLinearIsometryEquiv 1 x = x
          rw [hu.coe_toLinearIsometryEquiv, map_one, one_apply_eq_self]
        dsimp only [toMat]
        rw [h1, LinearMap.toMatrix_id]
      map_mul' := fun g h ↦ Subtype.ext <| by
        change toMat (hu.toLinearIsometryEquiv (g * h)) =
          toMat (hu.toLinearIsometryEquiv g) * toMat (hu.toLinearIsometryEquiv h)
        have hmul : (hu.toLinearIsometryEquiv (g * h)).toLinearEquiv.toLinearMap =
            (hu.toLinearIsometryEquiv g).toLinearEquiv.toLinearMap.comp
              (hu.toLinearIsometryEquiv h).toLinearEquiv.toLinearMap := by
          refine LinearMap.ext fun x ↦ ?_
          change hu.toLinearIsometryEquiv (g * h) x =
            hu.toLinearIsometryEquiv g (hu.toLinearIsometryEquiv h x)
          rw [hu.coe_toLinearIsometryEquiv, hu.coe_toLinearIsometryEquiv,
            hu.coe_toLinearIsometryEquiv, map_mul, mul_apply_eq_comp]
        dsimp only [toMat]
        rw [hmul, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis] }
  refine ⟨π, fun g ↦ ?_⟩
  have htr : Matrix.trace (toMat (hu.toLinearIsometryEquiv g)) =
      LinearMap.trace ℂ E ((hu.toLinearIsometryEquiv g).toLinearEquiv.toLinearMap) :=
    (LinearMap.trace_eq_matrix_trace ℂ b.toBasis _).symm
  have heq : (hu.toLinearIsometryEquiv g).toLinearEquiv.toLinearMap =
      u.toLinearEquiv.conj ((eLp.conj (ρ g))) := by
    refine LinearMap.ext fun x ↦ ?_
    change hu.toLinearIsometryEquiv g x = u (eLp (ρ g (eLp.symm (u.symm x))))
    rw [hu.coe_toLinearIsometryEquiv, ContinuousLinearEquiv.congr_apply]
    rfl
  change Matrix.trace (toMat (hu.toLinearIsometryEquiv g)) = ρ.character g
  rw [htr, heq, LinearMap.trace_conj', LinearMap.trace_conj']
  rfl

/-- **Cavaleri–Donno completeness (`[CD2022, Theorem 4.14]`, converse)**: for a finite group `G`,
if `Γ₁` and `Γ₂` are `π`-cospectral for every finite-dimensional unitary matrix representation `π`
of `G`, then `Γ₁` and `Γ₂` are `G`-cospectral. -/
theorem areGCospectral_of_forall_unitary [Finite G]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (hpi : ∀ (d : ℕ) (π : G →* Matrix.unitaryGroup (Fin d) ℂ), Γ₁.ArePiCospectral Γ₂ π) :
    Γ₁.AreGCospectral Γ₂ := by
  classical
  let _ := Fintype.ofFinite G
  have hcard : Fintype.card V₁ = Fintype.card V₂ :=
    (hpi 1 (Matrix.trivialUnitary G (Fin 1) ℂ)).card_eq
  rw [areGCospectral_def, Matrix.areGCospectral_def]
  refine ⟨hcard, fun h hh ↦ ?_⟩
  obtain ⟨d, ρ, hirr, hind, hsum⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hcard_conj : Nat.card (ConjClasses G) = Nat.card (ConjClasses G) := rfl
  let mkCF (x : MonoidAlgebra ℂ G) : TauCeti.ClassFunction ℂ G :=
    TauCeti.ClassFunction.invMap (TauCeti.ClassFunction.ofConjClasses fun D ↦
      MonoidAlgebra.classTraceLinearMap ℂ G x D / (Nat.card D.carrier : ℂ))
  have hpair (C : ConjClasses G) (x : MonoidAlgebra ℂ G) :
      TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofCharacter (ρ C)) (mkCF x) =
        (Nat.card G : ℂ)⁻¹ *
          Matrix.trace (MonoidAlgebra.liftUnitary ℂ (unitaryGroupHomOfRep (ρ C)).val x) := by
    let π := (unitaryGroupHomOfRep (ρ C)).val
    let χ : ConjClasses G → ℂ := MonoidAlgebra.unitaryClassChar ℂ π
    let fc : TauCeti.ClassFunction ℂ G :=
      TauCeti.ClassFunction.ofConjClasses fun D ↦
        χ D * (MonoidAlgebra.classTraceLinearMap ℂ G x D / (Nat.card D.carrier : ℂ))
    have hsumG :
        (∑ g : G, (TauCeti.ClassFunction.ofCharacter (ρ C)).val g * (mkCF x).val g⁻¹) =
          ∑ g : G, fc.val g := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [mkCF, fc, χ, π, TauCeti.ClassFunction.invMap_apply, inv_inv,
        TauCeti.ClassFunction.ofConjClasses_apply, TauCeti.ClassFunction.ofCharacter_apply,
        MonoidAlgebra.unitaryClassChar_mk]
      rw [(unitaryGroupHomOfRep (ρ C)).property g]
    rw [TauCeti.ClassFunction.characterPairing_apply,
      MonoidAlgebra.trace_liftUnitary_eq_sum_classTrace]
    congr 1
    change (∑ g : G, (TauCeti.ClassFunction.ofCharacter (ρ C)).val g * (mkCF x).val g⁻¹) = _
    rw [hsumG, TauCeti.ClassFunction.sum_eq_sum_conjClasses fc]
    have hfin : (∑ D : ConjClasses G, (Nat.card D.carrier : ℂ) *
        TauCeti.ClassFunction.toConjClasses fc D) =
        ∑ D : ConjClasses G, MonoidAlgebra.classTraceLinearMap ℂ G x D * χ D := by
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
      have : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, ConjClasses.mem_carrier_mk⟩⟩
      have hc0 : (Nat.card (ConjClasses.mk g).carrier : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Finite.card_pos)
      dsimp only [fc]
      rw [TauCeti.ClassFunction.toConjClasses_ofConjClasses, mul_left_comm,
        mul_div_cancel₀ _ hc0, mul_comm]
    rw [hfin]
    exact (Finsupp.sum_of_support_subset (MonoidAlgebra.classTraceLinearMap ℂ G x)
      (Finset.subset_univ _) (fun D c ↦ c * χ D) (fun _ _ ↦ zero_mul _)).symm
  have heqCF : mkCF (Matrix.trace (Γ₁.adjMatrix ℂ ^ h)) =
      mkCF (Matrix.trace (Γ₂.adjMatrix ℂ ^ h)) := by
    refine TauCeti.ClassFunction.eq_of_forall_characterPairing_ofCharacter_eq
      ρ hind hcard_conj fun C ↦ ?_
    rw [hpair C, hpair C]
    congr 1
    let π := (unitaryGroupHomOfRep (ρ C)).val
    have htr := ((arePiCospectral_iff_trace_pow_eq Γ₁ Γ₂ π).mp (hpi (d C) π)).2 h hh
    rwa [repAdjMatrix_def, repAdjMatrix_def, ← MonoidAlgebra.repMatrix_pow,
      ← MonoidAlgebra.repMatrix_pow, MonoidAlgebra.trace_repMatrix,
      MonoidAlgebra.trace_repMatrix] at htr
  ext D
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
  have hval := congrArg (fun f : TauCeti.ClassFunction ℂ G ↦ f.val g⁻¹) heqCF
  simp only [mkCF, TauCeti.ClassFunction.invMap_apply, inv_inv,
    TauCeti.ClassFunction.ofConjClasses_apply] at hval
  have : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, ConjClasses.mem_carrier_mk⟩⟩
  have hc0 : (Nat.card (ConjClasses.mk g).carrier : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Finite.card_pos)
  exact div_left_inj₀ hc0 |>.mp hval

/-- **Cavaleri–Donno completeness (`[CD2022, Theorem 4.14]`)**: for a finite group `G`, two finite
`G`-gain graphs are `G`-cospectral if and only if they are `π`-cospectral for every
finite-dimensional unitary matrix representation `π : G →* Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem areGCospectral_iff_forall_unitary_fin [Finite G]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] :
    Γ₁.AreGCospectral Γ₂ ↔
      ∀ (d : ℕ) (π : G →* Matrix.unitaryGroup (Fin d) ℂ), Γ₁.ArePiCospectral Γ₂ π :=
  ⟨fun h _ π ↦ h.arePiCospectral π, areGCospectral_of_forall_unitary Γ₁ Γ₂⟩

end Theorem414

end GainGraph

end SimpleGraph

/-! ### 5. Non-Vacuity and Spectral Separation Witnesses -/

namespace SimpleGraph

namespace GainGraph

section Witnesses

/-- Non-vacuity and separation witness on `K₃` over `Equiv.Perm (Fin 3)`: assigning
`Equiv.swap 0 1` to edge `{0, 1}` and `1` elsewhere yields a gain graph `Γ'` that is
`trivialUnitary`-cospectral to `GainGraph.trivial K₃` (equal underlying simple graphs), yet not
`permUnitary`-cospectral and hence not `G`-cospectral. -/
theorem arePiCospectral_trivial_and_not_perm_fin_three :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    let Γ₁ : GainGraph (Fin 3) (Equiv.Perm (Fin 3)) := trivial K₃
    let Γ' : GainGraph (Fin 3) (Equiv.Perm (Fin 3)) :=
      ⟨K₃, fun d ↦ if (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 0)
        then Equiv.swap (0 : Fin 3) 1 else 1, swap01_gain_symm⟩
    Γ₁.ArePiCospectral Γ' (Matrix.trivialUnitary (Equiv.Perm (Fin 3)) (Fin 1) ℂ) ∧
      ¬ Γ₁.ArePiCospectral Γ' (Matrix.permUnitary (Fin 3) ℂ) ∧
      ¬ Γ₁.AreGCospectral Γ' := by
  classical
  intro K₃ Γ₁ Γ'
  have htriv : Γ₁.ArePiCospectral Γ' (Matrix.trivialUnitary (Equiv.Perm (Fin 3)) (Fin 1) ℂ) :=
    (arePiCospectral_trivialUnitary_iff Γ₁ Γ').mpr (SimpleGraph.AreCospectral.refl K₃)
  have hnot_gc : ¬ Γ₁.AreGCospectral Γ' := not_areGCospectral_fin_three.1
  have hnot_perm : ¬ Γ₁.ArePiCospectral Γ' (Matrix.permUnitary (Fin 3) ℂ) := by
    intro hpi
    have htr := ((arePiCospectral_iff_trace_pow_eq Γ₁ Γ'
      (Matrix.permUnitary (Fin 3) ℂ)).mp hpi).2 3 (by decide)
    let π := Matrix.permUnitary (Fin 3) ℂ
    have hlen : ∀ u : Fin 3, (K₃.finsetWalkLength 3 u u).card = 2 := fun u ↦ by
      fin_cases u <;> decide
    have hLHS : Matrix.trace (Γ₁.repAdjMatrix ℂ π ^ 3) = 18 := by
      have hall : Matrix.trace (Γ₁.adjMatrix ℂ ^ 3) =
          MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (6 : ℂ) := by
        rw [trace_adjMatrix_pow]
        calc
          ∑ u : Fin 3, ∑ p ∈ K₃.finsetWalkLength 3 u u,
              MonoidAlgebra.single (Γ₁.walkGain p) (1 : ℂ)
              = ∑ u : Fin 3, ∑ _p ∈ K₃.finsetWalkLength 3 u u,
                  MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℂ) := by
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
                rw [walkGain_trivial]
          _ = ∑ _u : Fin 3,
                ((2 : ℕ) • MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℂ)) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_const, hlen u]
          _ = (6 : ℕ) • MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℂ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]; rfl
          _ = MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (6 : ℂ) := by
                rw [MonoidAlgebra.smul_single, nsmul_one, Nat.cast_ofNat]
      rw [repAdjMatrix_def, ← MonoidAlgebra.repMatrix_pow, MonoidAlgebra.trace_repMatrix,
        hall, MonoidAlgebra.liftUnitary_apply_single, map_one, OneMemClass.coe_one,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num
    have hRHS : Matrix.trace (Γ'.repAdjMatrix ℂ π ^ 3) = 6 := by
      have hwalk : ∀ (u : Fin 3) (p : K₃.Walk u u), p ∈ K₃.finsetWalkLength 3 u u →
          Γ'.walkGain p = Equiv.swap 0 1 := by
        intro u p hp
        have hp3 : p.length = 3 := mem_finsetWalkLength_iff.mp hp
        rcases p with _ | @⟨_, a, _, h₁, p₁⟩
        · simp at hp3
        rcases p₁ with _ | @⟨_, b, _, h₂, p₂⟩
        · simp at hp3
        rcases p₂ with _ | @⟨_, c, _, h₃, p₃⟩
        · simp at hp3
        rcases p₃ with _ | ⟨_, p₄⟩
        · rw [walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil, mul_one]
          have h₁' : u ≠ a := h₁
          have h₂' : a ≠ b := h₂
          have h₃' : b ≠ u := h₃
          fin_cases u <;> fin_cases a <;> fin_cases b <;>
            first
              | exact absurd rfl h₁'
              | exact absurd rfl h₂'
              | exact absurd rfl h₃'
              | simp [Γ']
        · simp only [Walk.length_cons] at hp3; omega
      have hall : Matrix.trace (Γ'.adjMatrix ℂ ^ 3) =
          MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (6 : ℂ) := by
        rw [trace_adjMatrix_pow]
        calc
          ∑ u : Fin 3, ∑ p ∈ K₃.finsetWalkLength 3 u u,
              MonoidAlgebra.single (Γ'.walkGain p) (1 : ℂ)
              = ∑ u : Fin 3, ∑ _p ∈ K₃.finsetWalkLength 3 u u,
                  MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℂ) := by
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
                rw [hwalk u p hp]
          _ = ∑ _u : Fin 3,
                ((2 : ℕ) • MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℂ)) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_const, hlen u]
          _ = (6 : ℕ) • MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℂ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]; rfl
          _ = MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (6 : ℂ) := by
                rw [MonoidAlgebra.smul_single, nsmul_one, Nat.cast_ofNat]
      have hfix : Function.fixedPoints (Equiv.swap (0 : Fin 3) 1) = {2} := by
        ext x
        fin_cases x <;> decide
      rw [repAdjMatrix_def, ← MonoidAlgebra.repMatrix_pow, MonoidAlgebra.trace_repMatrix,
        hall, MonoidAlgebra.liftUnitary_apply_single, Matrix.trace_smul, smul_eq_mul,
        Matrix.coe_permUnitary_apply, Equiv.swap_inv, Matrix.trace_permutation, hfix,
        Set.ncard_singleton]
      norm_num
    rw [hLHS, hRHS] at htr
    norm_num at htr
  exact ⟨htriv, hnot_perm, hnot_gc⟩

/-- Non-vacuity and separation witness on `K₃` over `rootsOfUnity 4 ℂ`: assigning `i` on
oriented dart `(0, 1)`, `-i` on `(1, 0)`, and `1` elsewhere yields a gain graph `Γ'` that is
`trivialUnitary`-cospectral to `GainGraph.trivial K₃` (equal underlying simple graphs), yet not
`Matrix.rootsOfUnityUnitary 4`-cospectral and hence not `G`-cospectral. -/
theorem rootsOfUnity_four_repAdjMatrix_witness :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    let ζI : rootsOfUnity 4 ℂ := rootsOfUnity.mkOfPowEq Complex.I (by norm_num : Complex.I ^ 4 = 1)
    let Γ₁ : GainGraph (Fin 3) (rootsOfUnity 4 ℂ) := trivial K₃
    let Γ' : GainGraph (Fin 3) (rootsOfUnity 4 ℂ) :=
      ⟨K₃, fun d ↦ if d.fst = 0 ∧ d.snd = 1 then ζI
        else if d.fst = 1 ∧ d.snd = 0 then ζI⁻¹ else 1, by
        rintro ⟨⟨u, v⟩, _⟩; fin_cases u <;> fin_cases v <;> simp⟩
    Γ₁.ArePiCospectral Γ' (Matrix.trivialUnitary (rootsOfUnity 4 ℂ) (Fin 1) ℂ) ∧
      ¬ Γ₁.ArePiCospectral Γ' (Matrix.rootsOfUnityUnitary 4) ∧
      ¬ Γ₁.AreGCospectral Γ' := by
  classical
  intro K₃ ζI Γ₁ Γ'
  have htriv : Γ₁.ArePiCospectral Γ' (Matrix.trivialUnitary (rootsOfUnity 4 ℂ) (Fin 1) ℂ) :=
    (arePiCospectral_trivialUnitary_iff Γ₁ Γ').mpr (SimpleGraph.AreCospectral.refl K₃)
  let π := Matrix.rootsOfUnityUnitary 4
  have hnot_id : ¬ Γ₁.ArePiCospectral Γ' π := by
    intro hpi
    have htr := ((arePiCospectral_iff_trace_pow_eq Γ₁ Γ' π).mp hpi).2 3 (by decide)
    have hlen : ∀ u : Fin 3, (K₃.finsetWalkLength 3 u u).card = 2 := fun u ↦ by
      fin_cases u <;> decide
    have hLHS : Matrix.trace (Γ₁.repAdjMatrix ℂ π ^ 3) = 6 := by
      have hall : Matrix.trace (Γ₁.adjMatrix ℂ ^ 3) =
          MonoidAlgebra.single (1 : rootsOfUnity 4 ℂ) (6 : ℂ) := by
        rw [trace_adjMatrix_pow]
        calc
          ∑ u : Fin 3, ∑ p ∈ K₃.finsetWalkLength 3 u u,
              MonoidAlgebra.single (Γ₁.walkGain p) (1 : ℂ)
              = ∑ u : Fin 3, ∑ _p ∈ K₃.finsetWalkLength 3 u u,
                  MonoidAlgebra.single (1 : rootsOfUnity 4 ℂ) (1 : ℂ) := by
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
                rw [walkGain_trivial]
          _ = ∑ _u : Fin 3,
                ((2 : ℕ) • MonoidAlgebra.single (1 : rootsOfUnity 4 ℂ) (1 : ℂ)) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_const, hlen u]
          _ = (6 : ℕ) • MonoidAlgebra.single (1 : rootsOfUnity 4 ℂ) (1 : ℂ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]; rfl
          _ = MonoidAlgebra.single (1 : rootsOfUnity 4 ℂ) (6 : ℂ) := by
                rw [MonoidAlgebra.smul_single, nsmul_one, Nat.cast_ofNat]
      rw [repAdjMatrix_def, ← MonoidAlgebra.repMatrix_pow, MonoidAlgebra.trace_repMatrix,
        hall, MonoidAlgebra.liftUnitary_apply_single, map_one, OneMemClass.coe_one,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num
    have hRHS_re : (Matrix.trace (Γ'.repAdjMatrix ℂ π ^ 3)).re = 0 := by
      have hwalk_re : ∀ (u : Fin 3) (p : K₃.Walk u u), p ∈ K₃.finsetWalkLength 3 u u →
          (Matrix.trace (MonoidAlgebra.liftUnitary ℂ π
            (MonoidAlgebra.single (Γ'.walkGain p) (1 : ℂ)))).re = 0 := by
        intro u p hp
        have hp3 : p.length = 3 := mem_finsetWalkLength_iff.mp hp
        rcases p with _ | @⟨_, a, _, h₁, p₁⟩
        · simp at hp3
        rcases p₁ with _ | @⟨_, b, _, h₂, p₂⟩
        · simp at hp3
        rcases p₂ with _ | @⟨_, c, _, h₃, p₃⟩
        · simp at hp3
        rcases p₃ with _ | ⟨_, p₄⟩
        · have hgain : Γ'.walkGain (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil))) = ζI ∨
              Γ'.walkGain (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil))) = ζI⁻¹ := by
            rw [walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil, mul_one]
            have h₁' : u ≠ a := h₁
            have h₂' : a ≠ b := h₂
            have h₃' : b ≠ u := h₃
            fin_cases u <;> fin_cases a <;> fin_cases b <;>
              first
                | exact absurd rfl h₁'
                | exact absurd rfl h₂'
                | exact absurd rfl h₃'
                | simp [Γ']
          rw [MonoidAlgebra.liftUnitary_apply_single, one_smul, Matrix.trace_fin_one,
            Matrix.coe_rootsOfUnityUnitary_apply]
          rcases hgain with hg | hg <;> rw [hg]
          · simp [ζI]
          · simp [ζI, Units.val_inv_eq_inv_val]
        · simp only [Walk.length_cons] at hp3; omega
      rw [repAdjMatrix_def, ← MonoidAlgebra.repMatrix_pow, MonoidAlgebra.trace_repMatrix,
        trace_adjMatrix_pow, map_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [map_sum, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_eq_zero fun p hp ↦ hwalk_re u p hp
    have hre := congrArg Complex.re htr
    rw [hLHS, hRHS_re] at hre
    norm_num at hre
  exact ⟨htriv, hnot_id, fun hgc ↦ hnot_id (hgc.arePiCospectral π)⟩

end Witnesses

end GainGraph

end SimpleGraph
