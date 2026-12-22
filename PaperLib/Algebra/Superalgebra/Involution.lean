module

public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Exterior
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.DirectSum.Module

/-!
# Superinvolutions, Graded Involutions, and Four-Subspace Decompositions

This module develops the general structure theory of superinvolutions and graded involutions
(unified as `SharpKind`-indexed sharp involutions) on non-unital and unital associative
`ZMod 2`-graded algebras over a commutative ring `R`, together with their canonical four-subspace
eigenspace-parity decomposition when `2` is invertible in `R`, canonical parity superinvolutions on
supercommutative algebras and exterior algebras, and `[Nontrivial]` separating witnesses.

Working over `[CommRing R] [NonUnitalRing A] [Module R A] [IsScalarTower R A A]
[SMulCommClass R A A]` with an internal `R`-superspace decomposition `𝒜 : ZMod 2 → Submodule R A`,
every structure and theorem applies seamlessly both to non-unital graded subalgebras (such as the
augmentation ideal of an exterior algebra) and to unital `R`-superalgebras (`ExteriorAlgebra R M`,
checkerboard matrix superalgebras, and purely even algebras).

## Main declarations

- `Superalgebra.SharpKind`, `Superalgebra.sharpSign`: two-valued selector distinguishing
  superinvolutions (`.super`) from graded involutions (`.graded`) and its sign bicharacter on
  `ZMod 2`.
- `Superalgebra.IsSuperinvolution`, `Superalgebra.IsGradedInvolution`,
  `Superalgebra.IsSharpInvolution`: Koszul-signed superinvolutions, unsigned graded involutions,
  and their unified `SharpKind`-indexed predicate with `isSharpInvolution_iff` characterization.
- `Superalgebra.sharpComponent`, `Superalgebra.sharpPieceIndex`, `Superalgebra.sharpPiece`,
  `Superalgebra.sharpPieceParity`, `Superalgebra.sharpPieceSign`: joint parity and `±1`-eigenspace
  submodules `A_0^+`, `A_0^-`, `A_1^+`, `A_1^-` indexed both by `ZMod 2 × ZMod 2` and by `Fin 4`.
- `Superalgebra.sharpProj`, `Superalgebra.iSupIndep_sharpPiece`,
  `Superalgebra.iSup_sharpPiece_eq_top`, `Superalgebra.decompositionSharpPiece`,
  `Superalgebra.finrank_eq_sum_finrank_sharpPiece`: explicit `R`-linear projections onto the four
  sharp pieces when `IsUnit (2 : R)`, internal `Fin 4`-graded direct-sum decomposition, and finite
  rank additivity.
- `Superalgebra.subalgebraGrading`, `Superalgebra.decompositionSubalgebraGrading`,
  `Superalgebra.IsSharpInvolution.subalgebra_restriction`: induced `ZMod 2`-grading and restriction
  of a sharp involution to a homogeneous `h`-invariant `NonUnitalSubalgebra R A`.
- `Superalgebra.isSuperinvolution_parityInvolution_of_supercomm`,
  `Superalgebra.isSuperinvolution_parityInvolution`,
  `Superalgebra.isSuperinvolution_parityInvolution_exteriorAlgebra`: the canonical parity
  involution on any supercommutative graded ring (and on `ExteriorAlgebra R M`) is a
  superinvolution whose four sharp pieces are `𝒜 0`, `⊥`, `⊥`, `𝒜 1`.
- `Superalgebra.checkerboardGrading`, `Superalgebra.instGradedAlgebraCheckerboardGrading`,
  `Superalgebra.matrixTransposeLinearMap`: canonical checkerboard `ZMod 2`-superalgebra grading on
  `Matrix (Fin 2) (Fin 2) R` and `R`-linear matrix transpose.
- `Superalgebra.isSuperinvolution_and_not_isGradedInvolution_exteriorAlgebra_rat`,
  `Superalgebra.isGradedInvolution_and_not_isSuperinvolution_matrix_rat`,
  `Superalgebra.isSuperinvolution_and_isGradedInvolution_id_rat`: separating `[Nontrivial]`
  witnesses on `ExteriorAlgebra ℚ (Fin 2 → ℚ)`, `Matrix (Fin 2) (Fin 2) ℚ`, and `ℚ`.

## References

* Irina Sviridova, Renata A. Silva, *Hook Theorem for Superalgebras with Superinvolution or
  Graded Involution*, arXiv:2501.01562 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Superalgebra

/-! ### Sharp involution kind and sign bicharacter -/

/-- Selector distinguishing Koszul-signed superinvolutions (`super`) from unsigned graded
involutions (`graded`) on a `ZMod 2`-graded algebra. -/
inductive SharpKind : Type | super | graded deriving DecidableEq

/-- Equivalence between `SharpKind` and `Bool` sending `super ↦ true` and `graded ↦ false`. -/
def sharpKindEquivBool : SharpKind ≃ Bool where
  toFun | .super => true | .graded => false
  invFun | true => .super | false => .graded
  left_inv k := by cases k <;> rfl
  right_inv b := by cases b <;> rfl

/-- Definitional unfolding of `sharpKindEquivBool`. -/
theorem sharpKindEquivBool_def (k : SharpKind) :
    sharpKindEquivBool k = match k with | .super => true | .graded => false := rfl

@[simp, grind =] theorem sharpKindEquivBool_super : sharpKindEquivBool .super = true := rfl

@[simp, grind =] theorem sharpKindEquivBool_graded : sharpKindEquivBool .graded = false := rfl

@[simp, grind =] theorem sharpKindEquivBool_symm_true : sharpKindEquivBool.symm true = .super := rfl

@[simp, grind =]
theorem sharpKindEquivBool_symm_false : sharpKindEquivBool.symm false = .graded := rfl

/-- Finite enumeration of `SharpKind`. -/
instance instFintypeSharpKind : Fintype SharpKind := Fintype.ofEquiv Bool sharpKindEquivBool.symm

/-- Unified sign factor `sharpSign kind i j : ℤˣ` governing reversal of homogeneous products of
parities `i, j : ZMod 2`: equal to `koszulSign i j` for `.super` and `1` for `.graded`. -/
def sharpSign (kind : SharpKind) (i j : ZMod 2) : ℤˣ :=
  match kind with | .super => koszulSign i j | .graded => 1

/-- Definitional unfolding of `sharpSign`. -/
theorem sharpSign_def (kind : SharpKind) (i j : ZMod 2) :
    sharpSign kind i j = match kind with | .super => koszulSign i j | .graded => 1 := rfl

@[simp, grind =]
theorem sharpSign_super (i j : ZMod 2) : sharpSign .super i j = koszulSign i j := rfl

@[simp, grind =] theorem sharpSign_graded (i j : ZMod 2) : sharpSign .graded i j = 1 := rfl

/-- Symmetry of `sharpSign` in its two parity arguments. -/
theorem sharpSign_comm (kind : SharpKind) (i j : ZMod 2) :
    sharpSign kind i j = sharpSign kind j i := by
  cases kind
  · exact koszulSign_comm i j
  · rfl

@[grind =] theorem sharpSign_mul_self (kind : SharpKind) (i j : ZMod 2) :
    sharpSign kind i j * sharpSign kind i j = 1 := Int.units_mul_self _

@[simp, grind =] theorem sharpSign_zero_left (kind : SharpKind) (j : ZMod 2) :
    sharpSign kind 0 j = 1 := by cases kind <;> simp

@[simp, grind =] theorem sharpSign_zero_right (kind : SharpKind) (i : ZMod 2) :
    sharpSign kind i 0 = 1 := by cases kind <;> simp

/-- Left additivity of `sharpSign` in its first parity argument. -/
theorem sharpSign_add_left (kind : SharpKind) (i j k : ZMod 2) :
    sharpSign kind (i + j) k = sharpSign kind i k * sharpSign kind j k := by
  cases kind <;> simp [koszulSign_add_left]

/-- Right additivity of `sharpSign` in its second parity argument. -/
theorem sharpSign_add_right (kind : SharpKind) (i j k : ZMod 2) :
    sharpSign kind i (j + k) = sharpSign kind i j * sharpSign kind i k := by
  cases kind <;> simp [koszulSign_add_right]

/-! ### Superinvolutions, graded involutions, and unified sharp involutions -/

section NonUnitalDefs
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- An `R`-linear endomorphism `h : A →ₗ[R] A` of a non-unital `R`-algebra equipped with submodules
`𝒜 : ZMod 2 → Submodule R A` is a *superinvolution* if it preserves each homogeneous piece `𝒜 i`,
is involutive (`h (h x) = x`), and reverses homogeneous products with the Koszul sign:
`h (x * y) = koszulSign i j • (h y * h x)` for `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
def IsSuperinvolution (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) : Prop :=
  (∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) ∧ (∀ x, h (h x) = x) ∧
    (∀ i j x y, x ∈ 𝒜 i → y ∈ 𝒜 j → h (x * y) = koszulSign i j • (h y * h x))

/-- Definitional unfolding of `IsSuperinvolution 𝒜 h`. -/
theorem isSuperinvolution_def (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    IsSuperinvolution 𝒜 h =
      ((∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) ∧ (∀ x, h (h x) = x) ∧
        (∀ i j x y, x ∈ 𝒜 i → y ∈ 𝒜 j → h (x * y) = koszulSign i j • (h y * h x))) := rfl

@[simp, grind =] theorem isSuperinvolution_iff {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A} :
    IsSuperinvolution 𝒜 h ↔
      (∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) ∧ (∀ x, h (h x) = x) ∧
        (∀ i j x y, x ∈ 𝒜 i → y ∈ 𝒜 j → h (x * y) = koszulSign i j • (h y * h x)) := Iff.rfl

/-- A superinvolution preserves each homogeneous submodule `𝒜 i`. -/
theorem IsSuperinvolution.map_mem {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsSuperinvolution 𝒜 h) {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) : h x ∈ 𝒜 i := hh.1 i x hx

/-- A superinvolution is involutive (`h (h x) = x` for all `x : A`). -/
theorem IsSuperinvolution.involutive {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsSuperinvolution 𝒜 h) : Function.Involutive h := hh.2.1

/-- Koszul-signed anti-multiplicativity of a superinvolution on homogeneous elements. -/
theorem IsSuperinvolution.map_mul {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsSuperinvolution 𝒜 h) {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    h (x * y) = koszulSign i j • (h y * h x) := hh.2.2 i j x y hx hy

/-- Every superinvolution is an even (degree-`0`) homogeneous `R`-linear endomorphism. -/
theorem IsSuperinvolution.isHomogeneous {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsSuperinvolution 𝒜 h) : LinearMap.IsHomogeneous h 𝒜 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by rw [add_zero]; exact hh.map_mem hx

/-- An `R`-linear endomorphism `h : A →ₗ[R] A` of a non-unital `R`-algebra equipped with submodules
`𝒜 : ZMod 2 → Submodule R A` is a *graded involution* if it preserves each homogeneous piece `𝒜 i`,
is involutive (`h (h x) = x`), and reverses all products without signs (`h (x * y) = h y * h x`). -/
def IsGradedInvolution (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) : Prop :=
  (∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) ∧ (∀ x, h (h x) = x) ∧ (∀ x y, h (x * y) = h y * h x)

/-- Definitional unfolding of `IsGradedInvolution 𝒜 h`. -/
theorem isGradedInvolution_def (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    IsGradedInvolution 𝒜 h =
      ((∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) ∧ (∀ x, h (h x) = x) ∧ (∀ x y, h (x * y) = h y * h x)) := rfl

@[simp, grind =] theorem isGradedInvolution_iff {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A} :
    IsGradedInvolution 𝒜 h ↔
      (∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) ∧ (∀ x, h (h x) = x) ∧ (∀ x y, h (x * y) = h y * h x) :=
  Iff.rfl

/-- A graded involution preserves each homogeneous submodule `𝒜 i`. -/
theorem IsGradedInvolution.map_mem {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsGradedInvolution 𝒜 h) {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) : h x ∈ 𝒜 i := hh.1 i x hx

/-- A graded involution is involutive (`h (h x) = x` for all `x : A`). -/
theorem IsGradedInvolution.involutive {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsGradedInvolution 𝒜 h) : Function.Involutive h := hh.2.1

/-- Unsigned anti-multiplicativity of a graded involution on arbitrary elements. -/
theorem IsGradedInvolution.map_mul {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsGradedInvolution 𝒜 h) (x y : A) : h (x * y) = h y * h x := hh.2.2 x y

/-- Every graded involution is an even (degree-`0`) homogeneous `R`-linear endomorphism. -/
theorem IsGradedInvolution.isHomogeneous {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsGradedInvolution 𝒜 h) : LinearMap.IsHomogeneous h 𝒜 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by rw [add_zero]; exact hh.map_mem hx

/-- Unified `SharpKind`-indexed predicate asserting that `h : A →ₗ[R] A` is a superinvolution when
`kind = .super` and a graded involution when `kind = .graded`. -/
def IsSharpInvolution (kind : SharpKind) (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) : Prop :=
  match kind with | .super => IsSuperinvolution 𝒜 h | .graded => IsGradedInvolution 𝒜 h

/-- Definitional unfolding of `IsSharpInvolution`. -/
theorem isSharpInvolution_def (kind : SharpKind) (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    IsSharpInvolution kind 𝒜 h =
      match kind with | .super => IsSuperinvolution 𝒜 h | .graded => IsGradedInvolution 𝒜 h := rfl

@[simp, grind =] theorem isSharpInvolution_super (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    IsSharpInvolution .super 𝒜 h ↔ IsSuperinvolution 𝒜 h := Iff.rfl

@[simp, grind =] theorem isSharpInvolution_graded (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    IsSharpInvolution .graded 𝒜 h ↔ IsGradedInvolution 𝒜 h := Iff.rfl

/-- Every sharp involution preserves each homogeneous submodule `𝒜 i`. -/
theorem IsSharpInvolution.map_mem {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsSharpInvolution kind 𝒜 h) {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) : h x ∈ 𝒜 i :=
  match kind, hh with
  | .super, hh => IsSuperinvolution.map_mem hh hx
  | .graded, hh => IsGradedInvolution.map_mem hh hx

/-- Every sharp involution is involutive (`h (h x) = x` for all `x : A`). -/
theorem IsSharpInvolution.involutive {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A}
    {h : A →ₗ[R] A} (hh : IsSharpInvolution kind 𝒜 h) : Function.Involutive h :=
  match kind, hh with
  | .super, hh => IsSuperinvolution.involutive hh
  | .graded, hh => IsGradedInvolution.involutive hh

/-- Every sharp involution reverses homogeneous products with sign `sharpSign kind i j`. -/
theorem IsSharpInvolution.map_mul {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A}
    {h : A →ₗ[R] A} (hh : IsSharpInvolution kind 𝒜 h) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    h (x * y) = sharpSign kind i j • (h y * h x) := by
  cases kind
  · exact IsSuperinvolution.map_mul hh hx hy
  · rw [sharpSign_graded, one_smul]; exact IsGradedInvolution.map_mul hh x y

/-- Every sharp involution is an even (degree-`0`) homogeneous `R`-linear endomorphism. -/
theorem IsSharpInvolution.isHomogeneous {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A}
    {h : A →ₗ[R] A} (hh : IsSharpInvolution kind 𝒜 h) :
    LinearMap.IsHomogeneous h 𝒜 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by rw [add_zero]; exact hh.map_mem hx

/-- Unified characterization of `IsSharpInvolution kind 𝒜 h` on an internally `ZMod 2`-decomposed
non-unital algebra via homogeneity, involutivity, and `sharpSign`-signed homogeneous product
reversal. -/
theorem isSharpInvolution_iff {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A} :
    IsSharpInvolution kind 𝒜 h ↔
      (∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) ∧ (∀ x, h (h x) = x) ∧
        (∀ i j x y, x ∈ 𝒜 i → y ∈ 𝒜 j → h (x * y) = sharpSign kind i j • (h y * h x)) := by
  cases kind
  · rfl
  · refine ⟨fun hh ↦ ⟨hh.1, hh.2.1, fun _ _ x y _ _ ↦ by
      rw [sharpSign_graded, one_smul]; exact hh.2.2 x y⟩,
      fun ⟨hmem, hinv, hmul⟩ ↦ ⟨hmem, hinv, fun x y ↦ ?_⟩⟩
    have hmul' : ∀ i j u v, u ∈ 𝒜 i → v ∈ 𝒜 j → h (u * v) = h v * h u :=
      fun i j u v hu hv ↦ by simpa using hmul i j u v hu hv
    conv_lhs => rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
    conv_rhs => rw [← proj_zero_add_proj_one 𝒜 y, ← proj_zero_add_proj_one 𝒜 x]
    rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, map_add, map_add,
      hmul' 0 0 _ _ (proj_mem 𝒜 0 x) (proj_mem 𝒜 0 y),
      hmul' 0 1 _ _ (proj_mem 𝒜 0 x) (proj_mem 𝒜 1 y),
      hmul' 1 0 _ _ (proj_mem 𝒜 1 x) (proj_mem 𝒜 0 y),
      hmul' 1 1 _ _ (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 y),
      add_mul, mul_add, mul_add]
    abel

/-- Any `R`-linear endomorphism preserving each piece `𝒜 i` commutes with `proj 𝒜 i`. -/
theorem commute_proj_of_map_mem {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
    {h : A →ₗ[R] A} (hmem : ∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) (i : ZMod 2) (x : A) :
    h (proj 𝒜 i x) = proj 𝒜 i (h x) := by
  conv_rhs => rw [← proj_zero_add_proj_one 𝒜 x, map_add, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒜 (hmem 0 _ (proj_mem 𝒜 0 x)),
      proj_of_mem_ne 𝒜 (hmem 1 _ (proj_mem 𝒜 1 x)) (by decide), add_zero]
  · rw [proj_of_mem_ne 𝒜 (hmem 0 _ (proj_mem 𝒜 0 x)) (by decide),
      proj_of_mem_same 𝒜 (hmem 1 _ (proj_mem 𝒜 1 x)), zero_add]

/-- Every sharp involution commutes with the homogeneous projections `proj 𝒜 i`. -/
theorem IsSharpInvolution.commute_proj {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A} (hh : IsSharpInvolution kind 𝒜 h)
    (i : ZMod 2) (x : A) : h (proj 𝒜 i x) = proj 𝒜 i (h x) :=
  commute_proj_of_map_mem (fun _ _ hy ↦ hh.map_mem hy) i x

end NonUnitalDefs

section UnitalMapOne
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- On a unital `R`-superalgebra, every superinvolution fixes the multiplicative identity `1`. -/
theorem IsSuperinvolution.map_one {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {h : A →ₗ[R] A} (hh : IsSuperinvolution 𝒜 h) : h 1 = 1 := by
  have h1mem : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have key := hh.map_mul h1mem (hh.map_mem h1mem)
  rw [one_mul, hh.involutive 1, koszulSign_zero_left, one_smul, one_mul] at key
  exact key.symm

/-- On a unital `R`-superalgebra, every graded involution fixes the multiplicative identity `1`. -/
theorem IsGradedInvolution.map_one {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    (hh : IsGradedInvolution 𝒜 h) : h 1 = 1 := by
  calc h 1 = h 1 * h (h 1) := by rw [hh.involutive 1, mul_one]
    _ = h (h 1 * 1) := (hh.map_mul (h 1) 1).symm
    _ = 1 := by rw [mul_one, hh.involutive 1]

/-- On a unital `R`-superalgebra, every sharp involution fixes the multiplicative identity `1`. -/
theorem IsSharpInvolution.map_one {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A}
    [GradedAlgebra 𝒜] {h : A →ₗ[R] A} (hh : IsSharpInvolution kind 𝒜 h) : h 1 = 1 :=
  match kind, hh with
  | .super, hh => IsSuperinvolution.map_one hh
  | .graded, hh => IsGradedInvolution.map_one hh

end UnitalMapOne

/-! ### Four-subspace decomposition $A = A_0^+ \oplus A_0^- \oplus A_1^+ \oplus A_1^-$ -/

section FourSubspaceDefs
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Joint parity-`p.1` and `h`-eigenspace-`p.2` submodule `𝒜 p.1 ⊓ involutionGrading h p.2`,
realizing `(0, 0) ↦ A_0^+`, `(0, 1) ↦ A_0^-`, `(1, 0) ↦ A_1^+`, and `(1, 1) ↦ A_1^-`. -/
def sharpComponent (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) (p : ZMod 2 × ZMod 2) :
    Submodule R A := 𝒜 p.1 ⊓ involutionGrading h p.2

/-- Definitional unfolding of `sharpComponent`. -/
theorem sharpComponent_def (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) (p : ZMod 2 × ZMod 2) :
    sharpComponent 𝒜 h p = 𝒜 p.1 ⊓ involutionGrading h p.2 := rfl

@[simp, grind =] theorem mem_sharpComponent_iff {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A}
    {p : ZMod 2 × ZMod 2} {x : A} :
    x ∈ sharpComponent 𝒜 h p ↔ x ∈ 𝒜 p.1 ∧ x ∈ involutionGrading h p.2 := Iff.rfl

/-- Canonical bijection `Fin 4 ≃ ZMod 2 × ZMod 2` enumerating the four parity-sign pairs in the
standard order `0 ↦ (0, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 0)`, `3 ↦ (1, 1)`. -/
def sharpPieceIndex : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  invFun p := if p.1 = 0 then (if p.2 = 0 then 0 else 1) else (if p.2 = 0 then 2 else 3)
  left_inv k := by fin_cases k <;> decide
  right_inv p := by
    rcases p with ⟨i, j⟩
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      decide

@[simp, grind =] theorem sharpPieceIndex_zero : sharpPieceIndex 0 = (0, 0) := rfl

@[simp, grind =] theorem sharpPieceIndex_one : sharpPieceIndex 1 = (0, 1) := rfl

@[simp, grind =] theorem sharpPieceIndex_two : sharpPieceIndex 2 = (1, 0) := rfl

@[simp, grind =] theorem sharpPieceIndex_three : sharpPieceIndex 3 = (1, 1) := rfl

/-- Parity component `(sharpPieceIndex k).1 : ZMod 2` of the `k`-th sharp piece (`0, 0, 1, 1`). -/
def sharpPieceParity (k : Fin 4) : ZMod 2 := (sharpPieceIndex k).1

/-- Definitional unfolding of `sharpPieceParity`. -/
theorem sharpPieceParity_def (k : Fin 4) : sharpPieceParity k = (sharpPieceIndex k).1 := rfl

@[simp, grind =] theorem sharpPieceParity_zero : sharpPieceParity 0 = 0 := rfl

@[simp, grind =] theorem sharpPieceParity_one : sharpPieceParity 1 = 0 := rfl

@[simp, grind =] theorem sharpPieceParity_two : sharpPieceParity 2 = 1 := rfl

@[simp, grind =] theorem sharpPieceParity_three : sharpPieceParity 3 = 1 := rfl

/-- Eigenvalue sign `(-1) ^ (1 * (sharpPieceIndex k).2) : ℤˣ` of `h` on the `k`-th sharp piece
(`1, -1, 1, -1`). -/
def sharpPieceSign (k : Fin 4) : ℤˣ := koszulSign 1 (sharpPieceIndex k).2

/-- Definitional unfolding of `sharpPieceSign`. -/
theorem sharpPieceSign_def (k : Fin 4) : sharpPieceSign k = koszulSign 1 (sharpPieceIndex k).2 :=
  rfl

@[simp, grind =] theorem sharpPieceSign_zero : sharpPieceSign 0 = 1 := by simp [sharpPieceSign]

@[simp, grind =] theorem sharpPieceSign_one : sharpPieceSign 1 = -1 := by simp [sharpPieceSign]

@[simp, grind =] theorem sharpPieceSign_two : sharpPieceSign 2 = 1 := by simp [sharpPieceSign]

@[simp, grind =] theorem sharpPieceSign_three : sharpPieceSign 3 = -1 := by simp [sharpPieceSign]

@[grind =] theorem sharpPieceSign_mul_self (k : Fin 4) :
    sharpPieceSign k * sharpPieceSign k = 1 := Int.units_mul_self _

/-- The `Fin 4`-indexed family of sharp pieces `0 ↦ A_0^+`, `1 ↦ A_0^-`, `2 ↦ A_1^+`,
`3 ↦ A_1^-` associated to `𝒜` and `h`. -/
def sharpPiece (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) (k : Fin 4) : Submodule R A :=
  sharpComponent 𝒜 h (sharpPieceIndex k)

/-- Definitional unfolding of `sharpPiece`. -/
theorem sharpPiece_def (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) (k : Fin 4) :
    sharpPiece 𝒜 h k = sharpComponent 𝒜 h (sharpPieceIndex k) := rfl

@[grind =] theorem sharpPiece_zero (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    sharpPiece 𝒜 h 0 = 𝒜 0 ⊓ involutionGrading h 0 := rfl

@[grind =] theorem sharpPiece_one (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    sharpPiece 𝒜 h 1 = 𝒜 0 ⊓ involutionGrading h 1 := rfl

@[grind =] theorem sharpPiece_two (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    sharpPiece 𝒜 h 2 = 𝒜 1 ⊓ involutionGrading h 0 := rfl

@[grind =] theorem sharpPiece_three (𝒜 : ZMod 2 → Submodule R A) (h : A →ₗ[R] A) :
    sharpPiece 𝒜 h 3 = 𝒜 1 ⊓ involutionGrading h 1 := rfl

/-- Membership in `sharpPiece 𝒜 h k` is equivalent to parity `sharpPieceParity k` and eigenvalue
`sharpPieceSign k` under `h`. -/
@[simp, grind =]
theorem mem_sharpPiece_iff {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A} {k : Fin 4} {x : A} :
    x ∈ sharpPiece 𝒜 h k ↔ x ∈ 𝒜 (sharpPieceParity k) ∧ h x = sharpPieceSign k • x := by
  fin_cases k <;> simp [sharpPiece_zero, sharpPiece_one, sharpPiece_two, sharpPiece_three]

/-- Every element of `sharpPiece 𝒜 h k` belongs to `𝒜 (sharpPieceParity k)`. -/
theorem sharpPiece_parity {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A} {k : Fin 4} {x : A}
    (hx : x ∈ sharpPiece 𝒜 h k) : x ∈ 𝒜 (sharpPieceParity k) := (mem_sharpPiece_iff.mp hx).1

/-- On `sharpPiece 𝒜 h k`, the map `h` acts as scalar multiplication by `sharpPieceSign k`. -/
theorem sharpPiece_sign {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A} {k : Fin 4} {x : A}
    (hx : x ∈ sharpPiece 𝒜 h k) : h x = sharpPieceSign k • x := (mem_sharpPiece_iff.mp hx).2

/-- Multiplication law for sharp pieces under any sharp involution: if `x ∈ sharpPiece 𝒜 h k` and
`y ∈ sharpPiece 𝒜 h l`, then `x * y` has parity `sharpPieceParity k + sharpPieceParity l` and `h`
acts on `x * y` by `sharpSign kind (sharpPieceParity k) (sharpPieceParity l) *
sharpPieceSign k * sharpPieceSign l`. -/
theorem IsSharpInvolution.mul_sharpPiece_sign {kind : SharpKind} {𝒜 : ZMod 2 → Submodule R A}
    [SetLike.GradedMul 𝒜] {h : A →ₗ[R] A} (hh : IsSharpInvolution kind 𝒜 h)
    {k l : Fin 4} {x y : A} (hx : x ∈ sharpPiece 𝒜 h k) (hy : y ∈ sharpPiece 𝒜 h l) :
    x * y ∈ 𝒜 (sharpPieceParity k + sharpPieceParity l) ∧
      h (x * y) = (sharpSign kind (sharpPieceParity k) (sharpPieceParity l) *
        sharpPieceSign k * sharpPieceSign l) • (y * x) := by
  refine ⟨SetLike.GradedMul.mul_mem (sharpPiece_parity hx) (sharpPiece_parity hy), ?_⟩
  rw [hh.map_mul (sharpPiece_parity hx) (sharpPiece_parity hy),
    sharpPiece_sign hy, sharpPiece_sign hx]
  rcases Int.units_eq_one_or (sharpSign kind (sharpPieceParity k) (sharpPieceParity l)) with
    hs | hs <;>
    rcases Int.units_eq_one_or (sharpPieceSign k) with hk | hk <;>
    rcases Int.units_eq_one_or (sharpPieceSign l) with hl | hl <;> simp [hs, hk, hl]

end FourSubspaceDefs

section FourSubspaceDecomposition
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Explicit `R`-linear projection `(h2.unit⁻¹ : R) • (proj 𝒜 i + ε • (h ∘ proj 𝒜 i))` onto the
`k`-th sharp piece `sharpPiece 𝒜 h k` when `2` is a unit in `R`. -/
noncomputable def sharpProj (h2 : IsUnit (2 : R)) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (h : A →ₗ[R] A) (k : Fin 4) : A →ₗ[R] A :=
  ((h2.unit⁻¹ : Rˣ) : R) •
    (proj 𝒜 (sharpPieceParity k) + sharpPieceSign k • h.comp (proj 𝒜 (sharpPieceParity k)))

/-- Definitional unfolding of `sharpProj`. -/
theorem sharpProj_def (h2 : IsUnit (2 : R)) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (h : A →ₗ[R] A) (k : Fin 4) :
    sharpProj h2 𝒜 h k = ((h2.unit⁻¹ : Rˣ) : R) •
      (proj 𝒜 (sharpPieceParity k) + sharpPieceSign k • h.comp (proj 𝒜 (sharpPieceParity k))) :=
  rfl

private lemma units_int_smul_linearMap_apply (u : ℤˣ) (f : A →ₗ[R] A) (x : A) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_int_smul (f : A →ₗ[R] A) (u : ℤˣ) (x : A) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Pointwise evaluation formula for `sharpProj h2 𝒜 h k x`. -/
@[grind =]
theorem sharpProj_apply (h2 : IsUnit (2 : R)) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (h : A →ₗ[R] A) (k : Fin 4) (x : A) :
    sharpProj h2 𝒜 h k x = ((h2.unit⁻¹ : Rˣ) : R) •
      (proj 𝒜 (sharpPieceParity k) x + sharpPieceSign k • h (proj 𝒜 (sharpPieceParity k) x)) := by
  rw [sharpProj_def, LinearMap.smul_apply, LinearMap.add_apply, units_int_smul_linearMap_apply,
    LinearMap.comp_apply]

/-- When `h` is a homogeneous `R`-linear involution (`h (𝒜 i) ⊆ 𝒜 i` and `h (h x) = x`),
`sharpProj h2 𝒜 h k` maps every element of `A` into `sharpPiece 𝒜 h k`. -/
theorem sharpProj_mem (h2 : IsUnit (2 : R)) {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A}
    (hmem : ∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) (hinv : Function.Involutive h) (k : Fin 4) (x : A) :
    sharpProj h2 𝒜 h k x ∈ sharpPiece 𝒜 h k := by
  rw [mem_sharpPiece_iff, sharpProj_apply]
  set p := proj 𝒜 (sharpPieceParity k) x
  have hp : p ∈ 𝒜 (sharpPieceParity k) := proj_mem 𝒜 (sharpPieceParity k) x
  have hhp : h p ∈ 𝒜 (sharpPieceParity k) := hmem _ _ hp
  have hsign_mem : sharpPieceSign k • h p ∈ 𝒜 (sharpPieceParity k) := by
    rcases Int.units_eq_one_or (sharpPieceSign k) with hs | hs
    · rw [hs, one_smul]; exact hhp
    · rw [hs, Units.neg_smul, one_smul]; exact neg_mem hhp
  refine ⟨Submodule.smul_mem _ _ (add_mem hp hsign_mem), ?_⟩
  rw [map_smul, map_add, map_units_int_smul, hinv p]
  rcases Int.units_eq_one_or (sharpPieceSign k) with hs | hs
  · rw [hs, one_smul, one_smul, one_smul, add_comm]
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
      ← smul_neg, neg_add_rev, neg_neg, add_comm]

/-- `sharpProj h2 𝒜 h k` acts as the identity on `sharpPiece 𝒜 h k`. -/
@[simp, grind =]
theorem sharpProj_of_mem (h2 : IsUnit (2 : R)) {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A} {k : Fin 4} {x : A}
    (hx : x ∈ sharpPiece 𝒜 h k) : sharpProj h2 𝒜 h k x = x := by
  rw [sharpProj_apply, proj_of_mem_same 𝒜 (sharpPiece_parity hx), sharpPiece_sign hx, smul_smul,
    sharpPieceSign_mul_self, one_smul, ← two_smul R x, smul_smul, IsUnit.val_inv_mul, one_smul]

private lemma sharpPieceSign_eq_neg_of_ne_of_parity_eq {k l : Fin 4} (hne : k ≠ l)
    (hpar : sharpPieceParity k = sharpPieceParity l) : sharpPieceSign l = -sharpPieceSign k := by
  revert k l; decide

/-- `sharpProj h2 𝒜 h l` vanishes on `sharpPiece 𝒜 h k` whenever `k ≠ l`. -/
theorem sharpProj_of_mem_ne (h2 : IsUnit (2 : R)) {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A} {k l : Fin 4}
    (hne : k ≠ l) {x : A} (hx : x ∈ sharpPiece 𝒜 h k) : sharpProj h2 𝒜 h l x = 0 := by
  rw [sharpProj_apply]
  by_cases hpar : sharpPieceParity k = sharpPieceParity l
  · rw [← hpar, proj_of_mem_same 𝒜 (sharpPiece_parity hx), sharpPiece_sign hx,
      sharpPieceSign_eq_neg_of_ne_of_parity_eq hne hpar,
      Units.neg_smul, smul_smul, sharpPieceSign_mul_self, one_smul, add_neg_cancel, smul_zero]
  · rw [proj_of_mem_ne 𝒜 (sharpPiece_parity hx) hpar, map_zero, smul_zero, add_zero, smul_zero]

/-- The four sharp projections sum to the identity on `A`. -/
theorem sum_sharpProj (h2 : IsUnit (2 : R)) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (h : A →ₗ[R] A) (x : A) :
    ∑ k : Fin 4, sharpProj h2 𝒜 h k x = x := by
  rw [Fin.sum_univ_four]
  simp only [sharpProj_apply, sharpPieceParity_zero, sharpPieceParity_one, sharpPieceParity_two,
    sharpPieceParity_three, sharpPieceSign_zero, sharpPieceSign_one, sharpPieceSign_two,
    sharpPieceSign_three, one_smul, Units.neg_smul]
  have hpair (i : ZMod 2) :
      ((h2.unit⁻¹ : Rˣ) : R) • (proj 𝒜 i x + h (proj 𝒜 i x)) +
        ((h2.unit⁻¹ : Rˣ) : R) • (proj 𝒜 i x + -h (proj 𝒜 i x)) = proj 𝒜 i x := by
    rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul R (proj 𝒜 i x),
      smul_smul, IsUnit.val_inv_mul, one_smul]
  rw [add_assoc _ _ (_ • (proj 𝒜 1 x + -_)), hpair 0, hpair 1, proj_zero_add_proj_one]

/-- Internal `Fin 4`-graded `R`-module decomposition
`A = A_0^+ ⊕ A_0^- ⊕ A_1^+ ⊕ A_1^-` induced by a homogeneous `R`-linear involution `h` when `2`
is a unit in `R`. -/
@[instance_reducible]
noncomputable def decompositionSharpPiece (h2 : IsUnit (2 : R)) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A}
    (hmem : ∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) (hinv : Function.Involutive h) :
    DirectSum.Decomposition (sharpPiece 𝒜 h) :=
  let mkProj (k : Fin 4) : A →ₗ[R] ↥(sharpPiece 𝒜 h k) :=
    (sharpProj h2 𝒜 h k).codRestrict (sharpPiece 𝒜 h k) (sharpProj_mem h2 hmem hinv k)
  DirectSum.Decomposition.ofLinearMap (sharpPiece 𝒜 h)
    (∑ k : Fin 4, (DirectSum.lof R (Fin 4) (fun j ↦ ↥(sharpPiece 𝒜 h j)) k).comp (mkProj k))
    (LinearMap.ext fun x ↦ by
      simp only [mkProj, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
      exact sum_sharpProj h2 𝒜 h x)
    (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.sum_apply,
        LinearMap.id_apply]
      rw [Finset.sum_eq_single k]
      · rw [(Subtype.ext (sharpProj_of_mem h2 y.property) : mkProj k (y : A) = y)]
      · intro l _ hlk
        rw [(Subtype.ext (sharpProj_of_mem_ne h2 hlk.symm y.property) : mkProj l (y : A) =
            0), map_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk)

/-- When `2` is a unit in `R`, the four sharp pieces `sharpPiece 𝒜 h` are independent
(`iSupIndep`). -/
theorem iSupIndep_sharpPiece (h2 : IsUnit (2 : R)) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A}
    (hmem : ∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) (hinv : Function.Involutive h) :
    iSupIndep (sharpPiece 𝒜 h) := by
  let _ := decompositionSharpPiece h2 𝒜 hmem hinv
  exact (DirectSum.Decomposition.isInternal (sharpPiece 𝒜 h)).submodule_iSupIndep

/-- When `2` is a unit in `R` and `h` is a homogeneous `R`-linear involution, the four sharp
pieces `sharpPiece 𝒜 h` span the entire algebra (`⨆ k, sharpPiece 𝒜 h k = ⊤`). -/
theorem iSup_sharpPiece_eq_top (h2 : IsUnit (2 : R)) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A}
    (hmem : ∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) (hinv : Function.Involutive h) :
    ⨆ k : Fin 4, sharpPiece 𝒜 h k = ⊤ := by
  let _ := decompositionSharpPiece h2 𝒜 hmem hinv
  exact (DirectSum.Decomposition.isInternal (sharpPiece 𝒜 h)).submodule_iSup_eq_top

/-- When `2` is a unit in `R`, `h` is a homogeneous `R`-linear involution, and each sharp piece is
finite and free over `R` (under `StrongRankCondition R`), the `R`-module rank `finrank R A` equals
the sum of the `finrank`s of the four sharp pieces. -/
theorem finrank_eq_sum_finrank_sharpPiece [StrongRankCondition R] (h2 : IsUnit (2 : R))
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] {h : A →ₗ[R] A}
    (hmem : ∀ i x, x ∈ 𝒜 i → h x ∈ 𝒜 i) (hinv : Function.Involutive h)
    [∀ k : Fin 4, Module.Free R ↥(sharpPiece 𝒜 h k)]
    [∀ k : Fin 4, Module.Finite R ↥(sharpPiece 𝒜 h k)] :
    Module.finrank R A = ∑ k : Fin 4, Module.finrank R ↥(sharpPiece 𝒜 h k) := by
  let _ := decompositionSharpPiece h2 𝒜 hmem hinv
  rw [LinearEquiv.finrank_eq (DirectSum.decomposeLinearEquiv (sharpPiece 𝒜 h)),
    Module.finrank_directSum]

end FourSubspaceDecomposition

/-! ### Restriction of sharp involutions to homogeneous invariant non-unital subalgebras -/

section SubalgebraRestrictionDefs
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Induced `ZMod 2`-indexed submodule family on `↥S.toSubmodule` for a `NonUnitalSubalgebra R A`,
obtained by pulling back `𝒜 i` along `S.toSubmodule.subtype`. -/
def subalgebraGrading (𝒜 : ZMod 2 → Submodule R A) (S : NonUnitalSubalgebra R A) (i : ZMod 2) :
    Submodule R ↥S.toSubmodule := (𝒜 i).comap S.toSubmodule.subtype

/-- Definitional unfolding of `subalgebraGrading`. -/
theorem subalgebraGrading_def (𝒜 : ZMod 2 → Submodule R A) (S : NonUnitalSubalgebra R A)
    (i : ZMod 2) : subalgebraGrading 𝒜 S i = (𝒜 i).comap S.toSubmodule.subtype := rfl

@[simp, grind =]
theorem mem_subalgebraGrading_iff {𝒜 : ZMod 2 → Submodule R A} {S : NonUnitalSubalgebra R A}
    {i : ZMod 2} {x : ↥S.toSubmodule} :
    x ∈ subalgebraGrading 𝒜 S i ↔ (x : A) ∈ 𝒜 i := Iff.rfl

/-- Computable internal `ZMod 2`-graded `R`-superspace decomposition on `↥S.toSubmodule` for any
`NonUnitalSubalgebra R A` closed under the homogeneous projections `proj 𝒜 i`. -/
@[instance_reducible]
def decompositionSubalgebraGrading (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (S : NonUnitalSubalgebra R A)
    (hS_proj : ∀ i, ∀ x ∈ S.toSubmodule, proj 𝒜 i x ∈ S.toSubmodule) :
    DirectSum.Decomposition (subalgebraGrading 𝒜 S) :=
  let pS (i : ZMod 2) : ↥S.toSubmodule →ₗ[R] ↥(subalgebraGrading 𝒜 S i) :=
    ((proj 𝒜 i).restrict (hS_proj i)).codRestrict (subalgebraGrading 𝒜 S i) fun x ↦
      proj_mem 𝒜 i (x : A)
  DirectSum.Decomposition.ofLinearMap (subalgebraGrading 𝒜 S)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(subalgebraGrading 𝒜 S i)) 0).comp (pS 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(subalgebraGrading 𝒜 S i)) 1).comp (pS 1))
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simp only [pS, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact proj_zero_add_proj_one 𝒜 (x : A))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [(Subtype.ext (Subtype.ext (proj_of_mem_same 𝒜 y.property)) : pS 0
          (y : ↥S.toSubmodule) = y),
          (Subtype.ext (Subtype.ext (proj_of_mem_ne 𝒜 y.property (by decide))) :
            pS 1 (y : ↥S.toSubmodule) = 0), map_zero, add_zero]
      · rw [(Subtype.ext (Subtype.ext (proj_of_mem_ne 𝒜 y.property (by decide))) :
            pS 0 (y : ↥S.toSubmodule) = 0),
          (Subtype.ext (Subtype.ext (proj_of_mem_same 𝒜 y.property)) : pS 1
              (y : ↥S.toSubmodule) = y),
          map_zero, zero_add])

end SubalgebraRestrictionDefs

section SubalgebraRestrictionMul
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Non-unital ring instance on `↥S.toSubmodule` transported from `S : NonUnitalSubalgebra R A`. -/
instance instNonUnitalRingSubalgebraToSubmodule (S : NonUnitalSubalgebra R A) :
    NonUnitalRing ↥S.toSubmodule := inferInstanceAs (NonUnitalRing S)

@[simp, grind =]
theorem coe_subalgebraToSubmodule_mul (S : NonUnitalSubalgebra R A) (x y : ↥S.toSubmodule) :
    ((x * y : ↥S.toSubmodule) : A) = (x : A) * (y : A) := rfl

/-- Scalar-tower instance on `↥S.toSubmodule` inherited from `A`. -/
instance instIsScalarTowerSubalgebraToSubmodule [IsScalarTower R A A]
    (S : NonUnitalSubalgebra R A) : IsScalarTower R ↥S.toSubmodule ↥S.toSubmodule where
  smul_assoc r x y := Subtype.ext (smul_assoc r (x : A) (y : A))

/-- Scalar-commutativity instance on `↥S.toSubmodule` inherited from `A`. -/
instance instSMulCommClassSubalgebraToSubmodule [SMulCommClass R A A]
    (S : NonUnitalSubalgebra R A) : SMulCommClass R ↥S.toSubmodule ↥S.toSubmodule where
  smul_comm r x y := Subtype.ext (smul_comm r (x : A) (y : A))

/-- `subalgebraGrading 𝒜 S` inherits `SetLike.GradedMul` from `𝒜`. -/
instance instGradedMulSubalgebraGrading (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜]
    (S : NonUnitalSubalgebra R A) : SetLike.GradedMul (subalgebraGrading 𝒜 S) where
  mul_mem {_ _ x y} hx hy := SetLike.GradedMul.mul_mem (gi := (x : A)) (gj := (y : A)) hx hy

/-- Restricting a sharp involution `h : A →ₗ[R] A` to an `h`-invariant `NonUnitalSubalgebra R A`
yields a sharp involution of the same `SharpKind` on `↥S.toSubmodule` with respect to
`subalgebraGrading 𝒜 S`. -/
theorem IsSharpInvolution.subalgebra_restriction {kind : SharpKind}
    {𝒜 : ZMod 2 → Submodule R A} {h : A →ₗ[R] A} (hh : IsSharpInvolution kind 𝒜 h)
    (S : NonUnitalSubalgebra R A) (hS_inv : ∀ x ∈ S.toSubmodule, h x ∈ S.toSubmodule) :
    IsSharpInvolution kind (subalgebraGrading 𝒜 S) (h.restrict hS_inv) := by
  cases kind
  · refine ⟨fun _ _ hx ↦ hh.map_mem hx, fun x ↦ Subtype.ext (hh.involutive (x : A)),
      fun i j _ _ hx hy ↦ Subtype.ext ?_⟩
    have hm := hh.map_mul hx hy
    rcases Int.units_eq_one_or (koszulSign i j) with hs | hs
    · rw [sharpSign_super, hs, one_smul] at hm; simpa [hs] using hm
    · rw [sharpSign_super, hs, Units.neg_smul, one_smul] at hm; simpa [hs] using hm
  · exact ⟨fun _ _ hx ↦ hh.map_mem hx, fun x ↦ Subtype.ext (hh.involutive (x : A)),
      fun x y ↦ Subtype.ext (IsGradedInvolution.map_mul hh (x : A) (y : A))⟩

end SubalgebraRestrictionMul

/-! ### Canonical parity superinvolution on supercommutative superalgebras and exterior algebras -/

section ParitySuperinvolution

/-- On any non-unital `R`-superspace ring `A = 𝒜 0 ⊕ 𝒜 1` whose homogeneous elements Koszul-commute
(`x * y = koszulSign i j • (y * x)` for `x ∈ 𝒜 i`, `y ∈ 𝒜 j`), the parity involution
`parityInvolution 𝒜` is a superinvolution. -/
theorem isSuperinvolution_parityInvolution_of_supercomm {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜]
    (hcomm : ∀ ⦃i j : ZMod 2⦄ ⦃a b : A⦄, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = koszulSign i j • (b * a)) :
    IsSuperinvolution 𝒜 (parityInvolution 𝒜) := by
  refine ⟨fun i x hx ↦ parityTwist_one 𝒜 ▸ parityTwist_mem 𝒜 1 hx,
    parityInvolution_involutive 𝒜, fun i j x y hx hy ↦ ?_⟩
  rw [← parityTwist_one 𝒜, parityTwist_apply_of_mem 𝒜 1 (SetLike.GradedMul.mul_mem hx hy),
    parityTwist_apply_of_mem 𝒜 1 hy, parityTwist_apply_of_mem 𝒜 1 hx, hcomm hx hy,
    koszulSign_add_left]
  rcases Int.units_eq_one_or (koszulSign i 1) with hi | hi <;>
    rcases Int.units_eq_one_or (koszulSign j 1) with hj | hj <;>
    rcases Int.units_eq_one_or (koszulSign i j) with hij | hij <;> simp [hi, hj, hij]

/-- On any supercommutative graded `R`-algebra `A = 𝒜 0 ⊕ 𝒜 1`, the canonical parity involution
`parityInvolution 𝒜` is a superinvolution. -/
theorem isSuperinvolution_parityInvolution {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [IsSuperCommutative 𝒜] : IsSuperinvolution 𝒜 (parityInvolution 𝒜) :=
  isSuperinvolution_parityInvolution_of_supercomm 𝒜 IsSuperCommutative.mul_comm_koszul

section ParitySharpPieces
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
variable (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- For `parityInvolution 𝒜`, the `0`-th sharp piece `A_0^+` equals `𝒜 0`. -/
@[simp, grind =] theorem sharpPiece_parityInvolution_zero :
    sharpPiece 𝒜 (parityInvolution 𝒜) 0 = 𝒜 0 := by
  ext x; simp only [mem_sharpPiece_iff, sharpPieceParity_zero, sharpPieceSign_zero, one_smul,
    and_iff_left_iff_imp]; exact parityInvolution_of_mem_zero 𝒜

/-- When `2` is a unit in `R`, the `1`-st sharp piece `A_0^-` of `parityInvolution 𝒜` is `⊥`. -/
theorem sharpPiece_parityInvolution_one (h2 : IsUnit (2 : R)) :
    sharpPiece 𝒜 (parityInvolution 𝒜) 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [mem_sharpPiece_iff, sharpPieceParity_one, sharpPieceSign_one, Units.neg_smul, one_smul] at hx
  have h2x : (2 : R) • x = 0 :=
    two_smul R x ▸ eq_neg_iff_add_eq_zero.mp ((parityInvolution_of_mem_zero 𝒜 hx.1).symm.trans hx.2)
  rw [← one_smul R x, ← IsUnit.val_inv_mul h2, mul_smul, h2x, smul_zero]

/-- When `2` is a unit in `R`, the `2`-nd sharp piece `A_1^+` of `parityInvolution 𝒜` is `⊥`. -/
theorem sharpPiece_parityInvolution_two (h2 : IsUnit (2 : R)) :
    sharpPiece 𝒜 (parityInvolution 𝒜) 2 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [mem_sharpPiece_iff, sharpPieceParity_two, sharpPieceSign_two, one_smul] at hx
  have h2x : (2 : R) • x = 0 :=
    two_smul R x ▸ eq_neg_iff_add_eq_zero.mp (hx.2.symm.trans (parityInvolution_of_mem_one 𝒜 hx.1))
  rw [← one_smul R x, ← IsUnit.val_inv_mul h2, mul_smul, h2x, smul_zero]

/-- For `parityInvolution 𝒜`, the `3`-rd sharp piece `A_1^-` equals `𝒜 1`. -/
@[simp, grind =] theorem sharpPiece_parityInvolution_three :
    sharpPiece 𝒜 (parityInvolution 𝒜) 3 = 𝒜 1 := by
  ext x; simp only [mem_sharpPiece_iff, sharpPieceParity_three, sharpPieceSign_three,
    Units.neg_smul, one_smul, and_iff_left_iff_imp]; exact parityInvolution_of_mem_one 𝒜

end ParitySharpPieces

/-- On the exterior superalgebra `ExteriorAlgebra R M` of any `R`-module `M`, the parity involution
`parityInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))` is a superinvolution. -/
theorem isSuperinvolution_parityInvolution_exteriorAlgebra (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] :
    IsSuperinvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
      (parityInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))) :=
  isSuperinvolution_parityInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))

/-- The augmentation ideal
`NonUnitalAlgHom.equalizer (exteriorAugmentation R M).toNonUnitalAlgHom 0` as a
`NonUnitalSubalgebra R (ExteriorAlgebra R M)` is invariant under `parityInvolution`, inheriting a
restricted superinvolution via `IsSharpInvolution.subalgebra_restriction`. -/
theorem isSuperinvolution_augmentationIdeal_exteriorAlgebra (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] :
    let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm R M)
    let I : NonUnitalSubalgebra R (ExteriorAlgebra R M) :=
      NonUnitalAlgHom.equalizer (exteriorAugmentation R M).toNonUnitalAlgHom 0
    ∃ hI_inv : ∀ x ∈ I.toSubmodule, parityInvolution 𝒜 x ∈ I.toSubmodule,
      IsSuperinvolution (subalgebraGrading 𝒜 I) ((parityInvolution 𝒜).restrict hI_inv) := by
  intro 𝒜 I
  have hI_eq (x : ExteriorAlgebra R M) : x ∈ I.toSubmodule ↔ x ∈ bodyIdeal 𝒜 := by
    rw [NonUnitalSubalgebra.mem_toSubmodule, NonUnitalAlgHom.mem_equalizer,
      NonUnitalAlgHom.zero_apply, bodyIdeal_exteriorAlgebra_eq_ker, RingHom.mem_ker]; rfl
  have hI_inv : ∀ x ∈ I.toSubmodule, parityInvolution 𝒜 x ∈ I.toSubmodule := fun x hx ↦ by
    rw [hI_eq] at hx ⊢; rw [parityInvolution_apply]
    exact sub_mem (proj_mem_bodyIdeal 0 hx) (proj_mem_bodyIdeal 1 hx)
  exact ⟨hI_inv, IsSharpInvolution.subalgebra_restriction (kind := .super)
    (isSuperinvolution_parityInvolution_exteriorAlgebra R M) I hI_inv⟩

end ParitySuperinvolution

/-! ### Checkerboard matrix superalgebra and separating `[Nontrivial]` witnesses -/

section CheckerboardMatrix
open Matrix
variable (R : Type*) [CommRing R]

/-- Parity map `Fin 2 → ZMod 2` sending `0 ↦ 0` and `1 ↦ 1`. -/
def finTwoParity (i : Fin 2) : ZMod 2 := if i = 0 then 0 else 1

/-- Definitional unfolding of `finTwoParity`. -/
theorem finTwoParity_def (i : Fin 2) : finTwoParity i = if i = 0 then 0 else 1 := rfl

@[simp, grind =] theorem finTwoParity_zero : finTwoParity 0 = 0 := rfl

@[simp, grind =] theorem finTwoParity_one : finTwoParity 1 = 1 := rfl

/-- Checkerboard `ZMod 2`-grading on `Matrix (Fin 2) (Fin 2) R`: `M ∈ checkerboardGrading R d` iff
every entry `M i j` with `finTwoParity i + finTwoParity j ≠ d` vanishes (diagonal matrices for
`d = 0`, off-diagonal matrices for `d = 1`). -/
def checkerboardGrading (d : ZMod 2) : Submodule R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M | ∀ i j : Fin 2, finTwoParity i + finTwoParity j ≠ d → M i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]

@[simp, grind =] theorem mem_checkerboardGrading_iff {d : ZMod 2} {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ checkerboardGrading R d ↔
      ∀ i j : Fin 2, finTwoParity i + finTwoParity j ≠ d → M i j = 0 := Iff.rfl

/-- Homogeneous projection onto `checkerboardGrading R d` masking entries of parity `d`. -/
def checkerboardProj (d : ZMod 2) : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun M := Matrix.of fun i j ↦ if finTwoParity i + finTwoParity j = d then M i j else 0
  map_add' A B := by ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' r A := by
    ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]; split_ifs <;> simp

@[simp, grind =] theorem checkerboardProj_apply (d : ZMod 2) (M : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) :
    checkerboardProj R d M i j = if finTwoParity i + finTwoParity j = d then M i j else 0 := rfl

/-- `checkerboardProj R d` maps every matrix into `checkerboardGrading R d`. -/
theorem checkerboardProj_mem (d : ZMod 2) (M : Matrix (Fin 2) (Fin 2) R) :
    checkerboardProj R d M ∈ checkerboardGrading R d := fun _ _ hij ↦ by simp [hij]

/-- `checkerboardProj R d` fixes elements of `checkerboardGrading R d`. -/
theorem checkerboardProj_eq_self_of_mem {d : ZMod 2} {M : Matrix (Fin 2) (Fin 2) R}
    (hM : M ∈ checkerboardGrading R d) : checkerboardProj R d M = M :=
  Matrix.ext fun i j ↦ by
    by_cases hij : finTwoParity i + finTwoParity j = d <;> simp [hij, hM i j]

/-- `checkerboardProj R d₂` vanishes on `checkerboardGrading R d₁` when `d₁ ≠ d₂`. -/
theorem checkerboardProj_eq_zero_of_mem_ne {d₁ d₂ : ZMod 2} (hne : d₁ ≠ d₂)
    {M : Matrix (Fin 2) (Fin 2) R} (hM : M ∈ checkerboardGrading R d₁) :
    checkerboardProj R d₂ M = 0 :=
  Matrix.ext fun i j ↦ by
    by_cases hij : finTwoParity i + finTwoParity j = d₂
    · simp [hij, hM i j (hij ▸ hne.symm)]
    · simp [hij]

/-- Computable `DirectSum.Decomposition` for `checkerboardGrading R`. -/
instance instDecompositionCheckerboardGrading : DirectSum.Decomposition (checkerboardGrading R) :=
  let mkP (d : ZMod 2) : Matrix (Fin 2) (Fin 2) R →ₗ[R] ↥(checkerboardGrading R d) :=
    (checkerboardProj R d).codRestrict (checkerboardGrading R d) (checkerboardProj_mem R d)
  DirectSum.Decomposition.ofLinearMap (checkerboardGrading R)
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(checkerboardGrading R d)) 0).comp (mkP 0) +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(checkerboardGrading R d)) 1).comp (mkP 1))
    (LinearMap.ext fun M ↦ Matrix.ext fun i j ↦ by
      simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, checkerboardProj_apply,
        LinearMap.id_apply, Matrix.add_apply]
      rcases eq_zero_or_eq_one (finTwoParity i + finTwoParity j) with h | h <;> simp [h])
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun M ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [(Subtype.ext (checkerboardProj_eq_self_of_mem R M.property) : mkP 0 ↑M = M),
          (Subtype.ext (checkerboardProj_eq_zero_of_mem_ne R
              (by decide) M.property) : mkP 1 ↑M = 0),
          map_zero, add_zero]
      · rw [(Subtype.ext (checkerboardProj_eq_zero_of_mem_ne R
          (by decide) M.property) : mkP 0 ↑M = 0),
          (Subtype.ext (checkerboardProj_eq_self_of_mem R M.property) : mkP 1 ↑M =
              M), map_zero, zero_add])

/-- Computable `R`-superalgebra structure on `Matrix (Fin 2) (Fin 2) R` equipped with the
checkerboard `ZMod 2`-grading. -/
instance instGradedAlgebraCheckerboardGrading : GradedAlgebra (checkerboardGrading R) :=
  { instDecompositionCheckerboardGrading R with
    one_mem := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (by decide) hij
    mul_mem := fun {d₁ d₂ A B} hA hB i j hij ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hterm (k : Fin 2) : A i k * B k j = 0 := by
        by_cases hik : finTwoParity i + finTwoParity k = d₁
        · have hkj : finTwoParity k + finTwoParity j ≠ d₂ := fun hkj ↦ hij <| by
            rw [← hik, ← hkj]; fin_cases i <;> fin_cases k <;> fin_cases j <;> decide
          rw [hB k j hkj, mul_zero]
        · rw [hA i k hik, zero_mul]
      rw [hterm 0, hterm 1, add_zero] }

/-- `R`-linear matrix transpose map `(Matrix.transposeLinearEquiv n n R R).toLinearMap`. -/
def matrixTransposeLinearMap (n : Type*) : Matrix n n R →ₗ[R] Matrix n n R :=
  (Matrix.transposeLinearEquiv n n R R).toLinearMap

/-- Definitional unfolding of `matrixTransposeLinearMap R n`. -/
theorem matrixTransposeLinearMap_def (n : Type*) :
    matrixTransposeLinearMap R n = (Matrix.transposeLinearEquiv n n R R).toLinearMap := rfl

@[simp, grind =] theorem matrixTransposeLinearMap_apply {n : Type*} (M : Matrix n n R) :
    matrixTransposeLinearMap R n M = Mᵀ := rfl

/-- Over any commutative ring `R`, matrix transpose is a graded involution of
`Matrix (Fin 2) (Fin 2) R` equipped with `checkerboardGrading R`. -/
theorem isGradedInvolution_matrixTransposeLinearMap :
    IsGradedInvolution (checkerboardGrading R) (matrixTransposeLinearMap R (Fin 2)) := by
  refine ⟨fun _ M hM ↦ ?_, fun M ↦ Matrix.transpose_transpose M, fun A B ↦ Matrix.transpose_mul A B⟩
  rw [mem_checkerboardGrading_iff]; intro i j hij
  rw [matrixTransposeLinearMap_apply, Matrix.transpose_apply]; exact hM j i (by rwa [add_comm])

/-- Over any commutative ring `R` in which `(2 : R) ≠ 0`, matrix transpose on
`Matrix (Fin 2) (Fin 2) R` with `checkerboardGrading R` is *not* a superinvolution. -/
theorem not_isSuperinvolution_matrixTransposeLinearMap_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    ¬ IsSuperinvolution (checkerboardGrading R) (matrixTransposeLinearMap R (Fin 2)) := by
  intro hsup
  let E01 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hE01 : E01 ∈ checkerboardGrading R 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E01] at hij ⊢
  have hE10 : E10 ∈ checkerboardGrading R 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E10] at hij ⊢
  have hentry := congr_fun (congr_fun (hsup.map_mul hE01 hE10) 0) 0
  have hlhs : (matrixTransposeLinearMap R (Fin 2) (E01 * E10)) 0 0 = 1 := by
    simp [E01, E10, Matrix.mul_apply]
  have hrhs : (koszulSign 1 1 • (matrixTransposeLinearMap R (Fin 2) E10 *
      matrixTransposeLinearMap R (Fin 2) E01)) 0 0 = -1 := by simp [E01, E10, Matrix.mul_apply]
  rw [hlhs, hrhs] at hentry
  exact h2 (by rw [← one_add_one_eq_two, ← sub_neg_eq_add, sub_eq_zero.mpr hentry])

end CheckerboardMatrix

section SeparatingWitnesses

/-- Over any commutative ring `R` in which `(2 : R) ≠ 0`, the canonical parity superinvolution on
`ExteriorAlgebra R (Fin 2 → R)` is *not* a graded involution. -/
theorem not_isGradedInvolution_parityInvolution_exteriorAlgebra_of_two_ne_zero
    {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsGradedInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin 2 → R)))
        (parityInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin 2 → R)))) := by
  intro hgrad
  set 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin 2 → R))
  let e0 : Fin 2 → R := ![1, 0]; let e1 : Fin 2 → R := ![0, 1]
  let x : ExteriorAlgebra R (Fin 2 → R) := ExteriorAlgebra.ι R e0
  let y : ExteriorAlgebra R (Fin 2 → R) := ExteriorAlgebra.ι R e1
  have hx : x ∈ 𝒜 1 := CliffordAlgebra.ι_mem_evenOdd_one _ e0
  have hy : y ∈ 𝒜 1 := CliffordAlgebra.ι_mem_evenOdd_one _ e1
  have h1 : parityInvolution 𝒜 (x * y) = x * y :=
    parityInvolution_of_mem_zero 𝒜 (odd_mul_odd_mem_zero hx hy)
  have h2_eq : parityInvolution 𝒜 (x * y) = -(x * y) := by
    rw [hgrad.map_mul x y, parityInvolution_of_mem_one 𝒜 hy, parityInvolution_of_mem_one 𝒜 hx,
      neg_mul_neg, odd_mul_odd_comm hy hx]
  have hsum : (2 : R) • (x * y) = 0 :=
    two_smul R (x * y) ▸ eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2_eq)
  let φ0 : Module.Dual R (Fin 2 → R) := LinearMap.proj 0
  let φ1 : Module.Dual R (Fin 2 → R) := LinearMap.proj 1
  have h00 : φ0 e0 = 1 := rfl; have h01 : φ0 e1 = 0 := rfl; have h11 : φ1 e1 = 1 := rfl
  have hcontract : exteriorAugmentation R (Fin 2 → R)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 2 → R))) φ1
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 2 → R))) φ0 (x * y))) =
      1 := by
    simp only [x, y, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (Fin 2 → R)), h00, h01, h11,
      one_smul, map_zero, mul_zero, sub_zero, map_one]
  have hzero : exteriorAugmentation R (Fin 2 → R)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 2 → R))) φ1
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 2 → R))) φ0
          ((2 : R) • (x * y)))) = 0 := by rw [hsum, map_zero, map_zero, map_zero]
  rw [map_smul, map_smul, AlgHom.map_smul_of_tower, hcontract, smul_eq_mul, mul_one] at hzero
  exact h2 hzero

/-- Separating witness 1: on `ExteriorAlgebra ℚ (Fin 2 → ℚ)`, `parityInvolution` is a
superinvolution and is *not* a graded involution. -/
theorem isSuperinvolution_and_not_isGradedInvolution_exteriorAlgebra_rat :
    IsSuperinvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 2 → ℚ)))
      (parityInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 2 → ℚ)))) ∧
    ¬ IsGradedInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 2 → ℚ)))
      (parityInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 2 → ℚ)))) :=
  ⟨isSuperinvolution_parityInvolution_exteriorAlgebra ℚ (Fin 2 → ℚ),
    not_isGradedInvolution_parityInvolution_exteriorAlgebra_of_two_ne_zero (by norm_num)⟩

/-- Separating witness 2: on `Matrix (Fin 2) (Fin 2) ℚ` with the checkerboard `ZMod 2`-grading,
`matrixTransposeLinearMap ℚ (Fin 2)` is a graded involution and is *not* a superinvolution. -/
theorem isGradedInvolution_and_not_isSuperinvolution_matrix_rat :
    IsGradedInvolution (checkerboardGrading ℚ) (matrixTransposeLinearMap ℚ (Fin 2)) ∧
    ¬ IsSuperinvolution (checkerboardGrading ℚ) (matrixTransposeLinearMap ℚ (Fin 2)) :=
  ⟨isGradedInvolution_matrixTransposeLinearMap ℚ,
    not_isSuperinvolution_matrixTransposeLinearMap_of_two_ne_zero ℚ (by norm_num)⟩

/-- On any commutative ring `R` equipped with `purelyEvenGrading R R`, `LinearMap.id` is both a
superinvolution and a graded involution. -/
theorem isSuperinvolution_and_isGradedInvolution_id_purelyEvenGrading (R : Type*) [CommRing R] :
    IsSuperinvolution (purelyEvenGrading R R) (LinearMap.id : R →ₗ[R] R) ∧
    IsGradedInvolution (purelyEvenGrading R R) (LinearMap.id : R →ₗ[R] R) := by
  refine ⟨⟨fun _ _ hx ↦ hx, fun _ ↦ rfl, fun i _ x y hx _ ↦ ?_⟩,
    ⟨fun _ _ hx ↦ hx, fun _ ↦ rfl, fun x y ↦ mul_comm x y⟩⟩
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simp [mul_comm x y]
  · rw [(mem_purelyEvenGrading_one_iff R R).mp hx]; simp

/-- Separating witness 3: on `ℚ` with `purelyEvenGrading ℚ ℚ`, `LinearMap.id` satisfies both
`IsSuperinvolution` and `IsGradedInvolution`. -/
theorem isSuperinvolution_and_isGradedInvolution_id_rat :
    IsSuperinvolution (purelyEvenGrading ℚ ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∧
    IsGradedInvolution (purelyEvenGrading ℚ ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) :=
  isSuperinvolution_and_isGradedInvolution_id_purelyEvenGrading ℚ

end SeparatingWitnesses

end Superalgebra
