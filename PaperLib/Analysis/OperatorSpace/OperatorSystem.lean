module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Concrete Operator Subsystems, Arveson Extension, C⋆-Envelopes, and Propagation Numbers

This module develops the concrete theory of unital operator subsystems inside unital complex
C⋆-algebras:
1. Concrete operator subsystems `OperatorSubsystem A` (`carrier : Submodule ℂ A` containing `1` and
   closed under `star`, bridged via `OperatorSubsystem.isOperatorSystem` to
   `PaperLib.Submodule.IsOperatorSystem`), inheriting normed, operator-space, and spectral-order
   structures from `A`, together with generated C⋆-subalgebras `cstarClosure` and matrix
   amplifications `matrixSubsystem`.
2. Positive, completely positive, unital, complete order embedding, and complete order isomorphism
   predicates on `ℂ`-linear maps between operator subsystems, adjoint preservation, exact norm
   formula for positive functionals, and weak-* compactness and nonemptiness of `stateSpace`.
3. **Krein's positive functional extension lemma** and **finite-dimensional Arveson extension** into
   `CStarMatrix n n ℂ`, delegated to
   `PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem` and
   `PaperLib.Submodule.exists_cp_extension_cstarMatrix`.
4. **C⋆-extensions, Hamana's C⋆-envelope universal property, Choi–Effros lemmas, and the
   finite-dimensional simple C⋆-envelope theorem** for generating operator subsystems of
   `CStarMatrix n n ℂ` and `H →L[ℂ] H`.
5. **Multiplication spans `spanMul` and Connes–van Suijlekom propagation numbers
   `propagationNumber`**, together with concrete $2 \times 2$ Toeplitz and full-matrix witnesses.

## Main declarations

- `OperatorSubsystem`, `OperatorSubsystem.isOperatorSystem`, `OperatorSubsystem.top`,
  `OperatorSubsystem.ofStarSubalgebra`, `OperatorSubsystem.cstarClosure`,
  `OperatorSubsystem.instIsClosedCStarClosure`, `OperatorSubsystem.instStarOrderedRingCStarClosure`,
  `OperatorSubsystem.matrixSubsystem`: concrete unital operator subsystems and canonical
  constructions.
- `OperatorSubsystem.IsUnital`, `OperatorSubsystem.IsPositive`,
  `OperatorSubsystem.IsCompletelyPositive`, `OperatorSubsystem.IsCompleteOrderEmbedding`,
  `OperatorSubsystem.IsCompleteOrderIso`: order-theoretic morphism predicates.
- `OperatorSubsystem.stateSpace`, `OperatorSubsystem.convex_stateSpace`,
  `OperatorSubsystem.isCompact_stateSpace`, `OperatorSubsystem.stateSpace_nonempty`: state space
  convexity, Banach–Alaoglu weak-* compactness, and existence.
- `OperatorSubsystem.exists_positive_extension`: Krein's positive functional extension lemma.
- `OperatorSubsystem.exists_completelyPositive_extension_cstarMatrix`: finite-dimensional Arveson
  extension theorem into `CStarMatrix n n ℂ`.
- `OperatorSubsystem.IsCStarExtension`, `OperatorSubsystem.IsCStarEnvelope`,
  `CompletelyPositiveMap.map_mul_eq_zero_of_nonneg_of_map_eq_zero`,
  `CompletelyPositiveMap.map_mul_eq_zero_of_idempotent`,
  `OperatorSubsystem.isCStarEnvelope_subtype_cstarMatrix`,
  `OperatorSubsystem.isCStarEnvelope_subtype_continuousLinearMap`: C⋆-envelopes, Choi–Effros
  lemmas, and the finite-dimensional simple C⋆-envelope theorem.
- `OperatorSubsystem.spanMul`, `OperatorSubsystem.propagationNumber`,
  `OperatorSubsystem.propagationNumber_eq_one_iff`,
  `OperatorSubsystem.propagationNumber_le_two_of_spanMul_two_eq_top`: multiplication spans and
  propagation numbers.
- `OperatorSubsystem.toeplitzFinTwo`: concrete $2 \times 2$ Toeplitz witness with
  `propagationNumber = 2` and C⋆-envelope `CStarMatrix (Fin 2) (Fin 2) ℂ`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix Pointwise Topology

/-! ### Concrete Operator Subsystems -/

/-- A concrete unital operator subsystem inside a unital complex C⋆-algebra `A`: a `ℂ`-linear
subspace containing `1` and closed under `star`. -/
structure OperatorSubsystem (A : Type*) [CStarAlgebra A] where
  /-- The underlying `ℂ`-linear subspace of `A`. -/
  carrier : Submodule ℂ A
  /-- An operator subsystem contains the multiplicative identity `1`. -/
  one_mem' : (1 : A) ∈ carrier
  /-- An operator subsystem is closed under the adjoint `star`. -/
  star_mem' : ∀ {x : A}, x ∈ carrier → star x ∈ carrier

namespace OperatorSubsystem

section Basic
variable {A : Type*} [CStarAlgebra A]

/-- `SetLike` instance viewing `E : OperatorSubsystem A` as its underlying subset of `A`. -/
instance instSetLike : SetLike (OperatorSubsystem A) A where
  coe E := (E.carrier : Set A)
  coe_injective E F h := by cases E; cases F; congr; exact SetLike.coe_injective h

/-- `AddSubgroupClass` instance on `OperatorSubsystem A`. -/
instance instAddSubgroupClass : AddSubgroupClass (OperatorSubsystem A) A where
  add_mem {E _ _} hx hy := E.carrier.add_mem hx hy
  zero_mem E := E.carrier.zero_mem
  neg_mem {E _} hx := E.carrier.neg_mem hx

/-- `SMulMemClass` instance for complex scalars on `OperatorSubsystem A`. -/
instance instSMulMemClass : SMulMemClass (OperatorSubsystem A) ℂ A where
  smul_mem {E} c _ hx := E.carrier.smul_mem c hx

/-- `OneMemClass` instance on `OperatorSubsystem A`. -/
instance instOneMemClass : OneMemClass (OperatorSubsystem A) A where
  one_mem E := E.one_mem'

/-- `StarMemClass` instance on `OperatorSubsystem A`. -/
instance instStarMemClass : StarMemClass (OperatorSubsystem A) A where
  star_mem {E _} hx := E.star_mem' hx

@[simp, grind =] theorem mem_carrier {E : OperatorSubsystem A} {x : A} :
    x ∈ E.carrier ↔ x ∈ E := Iff.rfl

/-- Every `OperatorSubsystem A` has underlying submodule satisfying
`PaperLib.Submodule.IsOperatorSystem`. -/
theorem isOperatorSystem (E : OperatorSubsystem A) :
    PaperLib.Submodule.IsOperatorSystem E.carrier :=
  ⟨E.one_mem', fun _ hx ↦ E.star_mem' hx⟩

/-- Extensionality for operator subsystems in terms of element membership. -/
@[ext] theorem ext {E F : OperatorSubsystem A} (h : ∀ x : A, x ∈ E ↔ x ∈ F) : E = F :=
  SetLike.ext h

/-- Real scalar multiplication preserves membership in `E : OperatorSubsystem A`. -/
theorem real_smul_mem (E : OperatorSubsystem A) (r : ℝ) {x : A} (hx : x ∈ E) : r • x ∈ E := by
  rw [← Complex.coe_smul]; exact E.carrier.smul_mem (r : ℂ) hx

/-- The underlying `ℂ`-linear inclusion `E →ₗ[ℂ] A`. -/
def subtype (E : OperatorSubsystem A) : E →ₗ[ℂ] A :=
  { toFun := fun x ↦ x.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem subtype_def (E : OperatorSubsystem A) : (E.subtype : E → A) = Subtype.val := rfl

@[simp, grind =] theorem subtype_apply (E : OperatorSubsystem A) (x : E) :
    E.subtype x = (x : A) := rfl

/-- `E.subtype` is injective. -/
theorem subtype_injective (E : OperatorSubsystem A) : Function.Injective E.subtype :=
  Subtype.coe_injective

@[simp] theorem coe_one (E : OperatorSubsystem A) : ((1 : E) : A) = 1 := rfl

@[simp] theorem coe_star (E : OperatorSubsystem A) (x : E) : ((star x : E) : A) = star (x : A) :=
  rfl

@[simp] theorem subtype_one (E : OperatorSubsystem A) : E.subtype 1 = 1 := rfl

@[simp] theorem subtype_star (E : OperatorSubsystem A) (x : E) :
    E.subtype (star x) = star (E.subtype x) := rfl

/-- Real part `ℜ (x : A)` of an element `x ∈ E` belongs to `E`. -/
theorem realPart_mem (E : OperatorSubsystem A) {x : A} (hx : x ∈ E) : (ℜ x : A) ∈ E := by
  rw [realPart_apply_coe]; exact E.real_smul_mem (2 : ℝ)⁻¹ (add_mem hx (star_mem hx))

/-- Imaginary part `ℑ (x : A)` of an element `x ∈ E` belongs to `E`. -/
theorem imaginaryPart_mem (E : OperatorSubsystem A) {x : A} (hx : x ∈ E) : (ℑ x : A) ∈ E := by
  rw [imaginaryPart_apply_coe]
  exact E.carrier.smul_mem (-Complex.I) (E.real_smul_mem (2 : ℝ)⁻¹ (sub_mem hx (star_mem hx)))

/-- `NormedAddCommGroup` structure on `E : OperatorSubsystem A` induced from `A`. -/
instance instNormedAddCommGroup (E : OperatorSubsystem A) : NormedAddCommGroup E :=
  inferInstanceAs (NormedAddCommGroup E.carrier)

/-- `NormedSpace ℂ` structure on `E : OperatorSubsystem A` induced from `A`. -/
instance instNormedSpace (E : OperatorSubsystem A) : NormedSpace ℂ E :=
  inferInstanceAs (NormedSpace ℂ E.carrier)

/-- `OperatorSpace ℂ` structure on `E : OperatorSubsystem A`, inheriting
`Submodule.instOperatorSpace` on `E.carrier`. -/
instance instOperatorSpace [OperatorSpace ℂ A] (E : OperatorSubsystem A) : OperatorSpace ℂ E :=
  inferInstanceAs (OperatorSpace ℂ E.carrier)

@[simp] theorem matrixNorm_apply [OperatorSpace ℂ A] (E : OperatorSubsystem A) (m n : ℕ)
    (x : Matrix (Fin m) (Fin n) E) :
    OperatorSpace.matrixNorm ℂ m n x = OperatorSpace.matrixNorm ℂ m n (x.map E.subtype) := rfl

theorem norm_coe (E : OperatorSubsystem A) (x : E) : ‖(x : A)‖ = ‖x‖ := rfl

/-- Continuous linear inclusion `E →L[ℂ] A`. -/
def subtypeCLM (E : OperatorSubsystem A) : E →L[ℂ] A :=
  E.subtype.mkContinuous 1 fun x ↦ by rw [one_mul, subtype_apply, norm_coe]

theorem subtypeCLM_def (E : OperatorSubsystem A) : (E.subtypeCLM : E →ₗ[ℂ] A) = E.subtype := rfl

@[simp, grind =] theorem subtypeCLM_apply (E : OperatorSubsystem A) (x : E) :
    E.subtypeCLM x = (x : A) := rfl

/-- The entire ambient C⋆-algebra `A` viewed as an `OperatorSubsystem A`. -/
def top : OperatorSubsystem A := { carrier := ⊤, one_mem' := trivial, star_mem' := fun _ ↦ trivial }

/-- `Top` instance on `OperatorSubsystem A`. -/
instance instTop : Top (OperatorSubsystem A) := ⟨top⟩

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : OperatorSubsystem A) := trivial

@[simp] theorem carrier_top : (⊤ : OperatorSubsystem A).carrier = ⊤ := rfl

variable (A) in
/-- Canonical `ℂ`-linear equivalence between `A` and `(⊤ : OperatorSubsystem A)`. -/
def topEquiv : A ≃ₗ[ℂ] (⊤ : OperatorSubsystem A) :=
  { toFun := fun a ↦ ⟨a, trivial⟩, invFun := fun x ↦ x.val
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem coe_topEquiv (a : A) :
    ((topEquiv A a : (⊤ : OperatorSubsystem A)) : A) = a := rfl

@[simp, grind =] theorem topEquiv_symm_apply (x : (⊤ : OperatorSubsystem A)) :
    (topEquiv A).symm x = (x : A) := rfl

/-- The inclusion `E ↪ ⊤` into the ambient C⋆-algebra. -/
def subtypeToTop (E : OperatorSubsystem A) : E →ₗ[ℂ] (⊤ : OperatorSubsystem A) :=
  (topEquiv A).toLinearMap.comp E.subtype

@[simp, grind =] theorem coe_subtypeToTop (E : OperatorSubsystem A) (x : E) :
    (E.subtypeToTop x : A) = (x : A) := rfl

/-- Lift a linear map `φ : A →ₗ[ℂ] B` to a linear map `(⊤ : OperatorSubsystem A) →ₗ[ℂ]
(⊤ : OperatorSubsystem B)`. -/
def mapTop {B : Type*} [CStarAlgebra B] (φ : A →ₗ[ℂ] B) :
    (⊤ : OperatorSubsystem A) →ₗ[ℂ] (⊤ : OperatorSubsystem B) :=
  ((topEquiv B).toLinearMap.comp φ).comp (topEquiv A).symm.toLinearMap

@[simp, grind =] theorem coe_mapTop {B : Type*} [CStarAlgebra B] (φ : A →ₗ[ℂ] B)
    (x : (⊤ : OperatorSubsystem A)) : (mapTop φ x : B) = φ (x : A) := rfl

/-- View any unital `StarSubalgebra ℂ A` as an `OperatorSubsystem A`. -/
def ofStarSubalgebra (S : StarSubalgebra ℂ A) : OperatorSubsystem A :=
  { carrier := S.toSubmodule, one_mem' := S.one_mem
    star_mem' := fun hx ↦ StarMemClass.star_mem (s := S) hx }

@[simp, grind =] theorem mem_ofStarSubalgebra (S : StarSubalgebra ℂ A) (x : A) :
    x ∈ ofStarSubalgebra S ↔ x ∈ S := Iff.rfl

/-- The C⋆-subalgebra of `A` generated by `E : OperatorSubsystem A`: the norm closure of
`StarAlgebra.adjoin ℂ (E : Set A)`. -/
def cstarClosure (E : OperatorSubsystem A) : StarSubalgebra ℂ A :=
  (StarAlgebra.adjoin ℂ (E : Set A)).topologicalClosure

theorem cstarClosure_def (E : OperatorSubsystem A) :
    E.cstarClosure = (StarAlgebra.adjoin ℂ (E : Set A)).topologicalClosure := rfl

/-- Every element of `E` belongs to `E.cstarClosure`. -/
theorem subset_cstarClosure (E : OperatorSubsystem A) : (E : Set A) ⊆ E.cstarClosure :=
  Set.Subset.trans (StarAlgebra.subset_adjoin ℂ (E : Set A))
    (StarSubalgebra.le_topologicalClosure _)

/-- The underlying set of `E.cstarClosure` is closed in `A`. -/
theorem isClosed_cstarClosure (E : OperatorSubsystem A) : IsClosed (E.cstarClosure : Set A) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- The generated C⋆-subalgebra `E.cstarClosure` is norm-closed in `A`. -/
instance instIsClosedCStarClosure (E : OperatorSubsystem A) :
    IsClosed (E.cstarClosure : Set A) :=
  E.isClosed_cstarClosure

/-- The subspace partial order on `E.cstarClosure` makes it a `StarOrderedRing` coinciding with
its intrinsic C⋆-algebra spectral order. -/
instance instStarOrderedRingCStarClosure [PartialOrder A] [StarOrderedRing A]
    (E : OperatorSubsystem A) : StarOrderedRing E.cstarClosure :=
  Subtype.starOrderedRing (𝕜 := ℂ) E.cstarClosure

/-- `E.cstarClosure` is the smallest closed `StarSubalgebra ℂ A` containing `E`. -/
theorem cstarClosure_minimal {E : OperatorSubsystem A} {S : StarSubalgebra ℂ A}
    (hES : (E : Set A) ⊆ S) (hS : IsClosed (S : Set A)) : E.cstarClosure ≤ S :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hES) hS

/-- If `StarAlgebra.adjoin ℂ (E : Set A) = ⊤`, then `E.cstarClosure = ⊤`. -/
theorem cstarClosure_eq_top_of_adjoin_eq_top {E : OperatorSubsystem A}
    (h : StarAlgebra.adjoin ℂ (E : Set A) = ⊤) : E.cstarClosure = ⊤ :=
  top_unique fun _ _ ↦ StarSubalgebra.le_topologicalClosure _ (h.symm ▸ trivial)

@[simp] theorem cstarClosure_top : (⊤ : OperatorSubsystem A).cstarClosure = ⊤ :=
  cstarClosure_eq_top_of_adjoin_eq_top
    (top_unique fun _ _ ↦ StarAlgebra.subset_adjoin ℂ ((⊤ : OperatorSubsystem A) : Set A) trivial)

/-- Matrix amplification `M_n(E)` of an operator subsystem `E : OperatorSubsystem A` inside
`CStarMatrix n n A`. -/
def matrixSubsystem (n : Type*) [Fintype n] [DecidableEq n]
    [PartialOrder A] [StarOrderedRing A] (E : OperatorSubsystem A) :
    OperatorSubsystem (CStarMatrix n n A) where
  carrier :=
    { carrier := { M : CStarMatrix n n A | ∀ i j, M i j ∈ E }
      add_mem' := fun hM hN i j ↦ add_mem (hM i j) (hN i j)
      zero_mem' := fun _ _ ↦ zero_mem E
      smul_mem' := fun c _ hM i j ↦ E.carrier.smul_mem c (hM i j) }
  one_mem' := fun i j ↦ by
    change (if i = j then (1 : A) else 0) ∈ E; split_ifs <;> simp [one_mem, zero_mem]
  star_mem' := fun hM i j ↦ by simpa [CStarMatrix.star_apply] using star_mem (hM j i)

@[simp, grind =] theorem mem_matrixSubsystem {n : Type*} [Fintype n] [DecidableEq n]
    [PartialOrder A] [StarOrderedRing A] {E : OperatorSubsystem A} {M : CStarMatrix n n A} :
    M ∈ E.matrixSubsystem n ↔ ∀ i j, M i j ∈ E := Iff.rfl

/-- A `ℂ`-linear map between concrete operator subsystems is *unital* if it maps `1` to `1`. -/
def IsUnital {B : Type*} [CStarAlgebra B] {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) : Prop := φ 1 = 1

theorem isUnital_def {B : Type*} [CStarAlgebra B] {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} (φ : E →ₗ[ℂ] F) : IsUnital φ = (φ 1 = 1) := rfl

@[simp, grind =] theorem isUnital_iff {B : Type*} [CStarAlgebra B] {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} : IsUnital φ ↔ φ 1 = 1 := Iff.rfl

/-- `E.subtypeToTop` is unital. -/
theorem isUnital_subtypeToTop (E : OperatorSubsystem A) : IsUnital E.subtypeToTop := rfl

end Basic

/-! ### Order Structure and Morphism Predicates -/

section PartialOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- Partial order on `E : OperatorSubsystem A` inherited from `A` via `Subtype.partialOrder`. -/
instance instPartialOrder (E : OperatorSubsystem A) : PartialOrder E := Subtype.partialOrder _

@[grind =] theorem le_iff_coe_le {E : OperatorSubsystem A} {x y : E} :
    x ≤ y ↔ (x : A) ≤ (y : A) := Iff.rfl

@[grind =] theorem nonneg_iff_coe_nonneg {E : OperatorSubsystem A} {x : E} :
    0 ≤ x ↔ 0 ≤ (x : A) := Iff.rfl

/-- A `ℂ`-linear map between concrete operator subsystems is *positive* if it maps positive
elements to positive elements. -/
def IsPositive {B : Type*} [CStarAlgebra B] [PartialOrder B] {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} (φ : E →ₗ[ℂ] F) : Prop :=
  ∀ x : E, 0 ≤ (x : A) → 0 ≤ (φ x : B)

theorem isPositive_def {B : Type*} [CStarAlgebra B] [PartialOrder B] {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} (φ : E →ₗ[ℂ] F) :
    IsPositive φ = ∀ x : E, 0 ≤ (x : A) → 0 ≤ (φ x : B) := rfl

@[simp, grind =] theorem isPositive_iff {B : Type*} [CStarAlgebra B] [PartialOrder B]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} :
    IsPositive φ ↔ ∀ x : E, 0 ≤ (x : A) → 0 ≤ (φ x : B) := Iff.rfl

end PartialOrder

section Order
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A `ℂ`-linear map between concrete operator subsystems is *completely positive* if every
`k × k` matrix amplification preserves positivity inside `CStarMatrix (Fin k) (Fin k)`. -/
def IsCompletelyPositive {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
    0 ≤ M.map E.subtype → 0 ≤ (M.map φ).map F.subtype

theorem isCompletelyPositive_def {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) :
    IsCompletelyPositive φ = ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
      0 ≤ M.map E.subtype → 0 ≤ (M.map φ).map F.subtype := rfl

@[simp, grind =] theorem isCompletelyPositive_iff {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} :
    IsCompletelyPositive φ ↔ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
      0 ≤ M.map E.subtype → 0 ≤ (M.map φ).map F.subtype := Iff.rfl

/-- A `ℂ`-linear map between concrete operator subsystems is a *complete order embedding* if every
`k × k` matrix amplification both preserves and reflects positivity. -/
def IsCompleteOrderEmbedding {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
    0 ≤ M.map E.subtype ↔ 0 ≤ (M.map φ).map F.subtype

theorem isCompleteOrderEmbedding_def {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) :
    IsCompleteOrderEmbedding φ = ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
      0 ≤ M.map E.subtype ↔ 0 ≤ (M.map φ).map F.subtype := rfl

@[simp, grind =] theorem isCompleteOrderEmbedding_iff {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} :
    IsCompleteOrderEmbedding φ ↔ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
      0 ≤ M.map E.subtype ↔ 0 ≤ (M.map φ).map F.subtype := Iff.rfl

/-- A `ℂ`-linear map between concrete operator subsystems is a *complete order isomorphism* if it
is a surjective complete order embedding. -/
def IsCompleteOrderIso {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) : Prop :=
  IsCompleteOrderEmbedding φ ∧ Function.Surjective φ

theorem isCompleteOrderIso_def {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) :
    IsCompleteOrderIso φ = (IsCompleteOrderEmbedding φ ∧ Function.Surjective φ) := rfl

@[simp, grind =] theorem isCompleteOrderIso_iff {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} :
    IsCompleteOrderIso φ ↔ IsCompleteOrderEmbedding φ ∧ Function.Surjective φ := Iff.rfl

/-- Every positive `ℂ`-linear map on an operator subsystem preserves `star`. -/
theorem IsPositive.map_star {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {φ : E →ₗ[ℂ] F} (hφ : IsPositive φ) (x : E) : φ (star x) = star (φ x) := by
  have hsa : ∀ u : E, IsSelfAdjoint (u : A) → IsSelfAdjoint (φ u : B) := by
    intro u hu
    have hnonneg : 0 ≤ ((‖(u : A)‖ : ℝ) : ℂ) • (1 : A) + (u : A) := by
      have h := hu.neg_algebraMap_norm_le_self
      rw [Algebra.algebraMap_eq_smul_one] at h
      have hsub := sub_nonneg.mpr h
      rwa [sub_neg_eq_add, add_comm, ← Complex.coe_smul] at hsub
    let c : ℂ := (‖(u : A)‖ : ℝ)
    let v : E := c • (1 : E) + u
    have hφv : IsSelfAdjoint (φ v : B) := .of_nonneg (hφ v hnonneg)
    have hφ1 : IsSelfAdjoint (φ 1 : B) := .of_nonneg (hφ 1 zero_le_one)
    have hsmul : IsSelfAdjoint (c • (φ 1 : B)) := by
      rw [IsSelfAdjoint, star_smul, hφ1.star_eq, Complex.star_def, Complex.conj_ofReal]
    have hsub : (φ u : B) = (φ v : B) - c • (φ 1 : B) := by
      have hmap : φ v = c • φ 1 + φ u := by rw [map_add, map_smul]
      have hcoe : (φ v : B) = c • (φ 1 : B) + (φ u : B) := congrArg F.subtype hmap
      rw [hcoe, add_sub_cancel_left]
    rw [hsub]; exact hφv.sub hsmul
  let r : E := ⟨(ℜ (x : A) : A), E.realPart_mem x.property⟩
  let im : E := ⟨(ℑ (x : A) : A), E.imaginaryPart_mem x.property⟩
  have hx : x = r + Complex.I • im :=
    Subtype.ext (by simpa [r, im] using (realPart_add_I_smul_imaginaryPart (x : A)).symm)
  have hstarx : star x = r - Complex.I • im := by
    apply Subtype.ext
    have h1 := congrArg (star : A → A) (realPart_add_I_smul_imaginaryPart (x : A))
    simp only [star_add, star_smul, Complex.star_def, Complex.conj_I,
      (ℜ (x : A)).property.star_eq, (ℑ (x : A)).property.star_eq, neg_smul, ← sub_eq_add_neg] at h1
    simpa [r, im] using h1.symm
  have hr : IsSelfAdjoint (φ r : B) := hsa r (ℜ (x : A)).property
  have him : IsSelfAdjoint (φ im : B) := hsa im (ℑ (x : A)).property
  apply Subtype.ext
  rw [hstarx, hx, map_sub, map_add, map_smul]
  change (φ r : B) - Complex.I • (φ im : B) = star ((φ r : B) + Complex.I • (φ im : B))
  rw [star_add, star_smul, Complex.star_def, Complex.conj_I, hr.star_eq, him.star_eq, neg_smul,
    sub_eq_add_neg]

/-- Every positive `ℂ`-linear map on an operator subsystem is monotone. -/
theorem IsPositive.monotone {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {φ : E →ₗ[ℂ] F} (hφ : IsPositive φ) {x y : E} (hxy : (x : A) ≤ (y : A)) :
    (φ x : B) ≤ (φ y : B) := by
  have h1 := hφ (y - x) (sub_nonneg.mpr hxy)
  rw [map_sub] at h1; exact sub_nonneg.mp h1

/-- Every completely positive map on an operator subsystem is positive. -/
theorem IsCompletelyPositive.isPositive {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {φ : E →ₗ[ℂ] F} (hφ : IsCompletelyPositive φ) : IsPositive φ := by
  intro x hx
  let M : CStarMatrix (Fin 1) (Fin 1) E := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ x)
  have hM : 0 ≤ M.map E.subtype := by
    have heq : M.map E.subtype =
        (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (x : A) := by ext i j; rfl
    rw [heq]; exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom hx
  have hpos := hφ 1 M hM
  have heq' : (M.map φ).map F.subtype =
      (CStarMatrix.toOneByOne (Fin 1) ℂ B).toNonUnitalStarAlgHom (φ x : B) := by ext i j; rfl
  rw [heq'] at hpos
  exact (CStarMatrix.toOneByOne (Fin 1) ℂ B).symm_apply_apply (φ x : B) ▸
    map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ B).symm.toNonUnitalStarAlgHom hpos

/-- Complete positivity lifts from `Fin k` matrices to matrices indexed by any finite type `n`. -/
theorem IsCompletelyPositive.map_cstarMatrix_nonneg {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} (hφ : IsCompletelyPositive φ)
    {n : Type*} [Fintype n] (M : CStarMatrix n n E) (hM : 0 ≤ M.map E.subtype) :
    0 ≤ (M.map φ).map F.subtype := by
  let k := Fintype.card n
  let e : n ≃ Fin k := Fintype.equivFinOfCardEq rfl
  let M' : CStarMatrix (Fin k) (Fin k) E :=
    CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm M) e.symm e.symm)
  have hM' : M'.map E.subtype = CStarMatrix.reindexₐ ℂ A e (M.map E.subtype) := by ext i j; rfl
  have hpos' : 0 ≤ (M'.map φ).map F.subtype :=
    hφ k M' (hM'.symm ▸ map_nonneg (CStarMatrix.reindexₐ ℂ A e).toNonUnitalStarAlgHom hM)
  have hback : (M.map φ).map F.subtype =
      (CStarMatrix.reindexₐ ℂ B e).symm.toNonUnitalStarAlgHom ((M'.map φ).map F.subtype) := by
    ext i j; change (φ (M i j) : B) = (φ (M (e.symm (e i)) (e.symm (e j))) : B); simp
  rw [hback]
  exact map_nonneg (CStarMatrix.reindexₐ ℂ B e).symm.toNonUnitalStarAlgHom hpos'

/-- Every complete order embedding is completely positive. -/
theorem IsCompleteOrderEmbedding.isCompletelyPositive {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} (hφ : IsCompleteOrderEmbedding φ) :
    IsCompletelyPositive φ := fun k M hM ↦ (hφ k M).mp hM

/-- Every complete order embedding is injective. -/
theorem IsCompleteOrderEmbedding.injective {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {φ : E →ₗ[ℂ] F} (hφ : IsCompleteOrderEmbedding φ) : Function.Injective φ := by
  have hpos := hφ.isCompletelyPositive.isPositive
  have hreflect : ∀ u : E, 0 ≤ (φ u : B) → 0 ≤ (u : A) := by
    intro u hu
    let M : CStarMatrix (Fin 1) (Fin 1) E := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ u)
    have hMφ : 0 ≤ (M.map φ).map F.subtype := by
      have heq : (M.map φ).map F.subtype =
          (CStarMatrix.toOneByOne (Fin 1) ℂ B).toNonUnitalStarAlgHom (φ u : B) := by ext i j; rfl
      rw [heq]; exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ B).toNonUnitalStarAlgHom hu
    have hM := (hφ 1 M).mpr hMφ
    have heq : M.map E.subtype =
        (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (u : A) := by ext i j; rfl
    rw [heq] at hM
    exact (CStarMatrix.toOneByOne (Fin 1) ℂ A).symm_apply_apply (u : A) ▸
      map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).symm.toNonUnitalStarAlgHom hM
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxstar : φ (star x) = 0 := by rw [hpos.map_star, hx, star_zero]
  let r : E := ⟨(ℜ (x : A) : A), E.realPart_mem x.property⟩
  let im : E := ⟨(ℑ (x : A) : A), E.imaginaryPart_mem x.property⟩
  have hrx : φ r = 0 := by
    have hr : r = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (x + star x) := Subtype.ext <| by
      change (ℜ (x : A) : A) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((x : A) + star (x : A))
      rw [realPart_apply_coe, Complex.coe_smul]
    rw [hr, map_smul, map_add, hx, hxstar, add_zero, smul_zero]
  have himx : φ im = 0 := by
    have him : im = (-Complex.I) • (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (x - star x) := Subtype.ext <| by
      change (ℑ (x : A) : A) = (-Complex.I) • (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((x : A) - star (x : A))
      rw [imaginaryPart_apply_coe, Complex.coe_smul]
    rw [him, map_smul, map_smul, map_sub, hx, hxstar, sub_zero, smul_zero, smul_zero]
  have heq0 : ∀ u : E, φ u = 0 → u = 0 := fun u hu ↦
    Subtype.ext <| le_antisymm (neg_nonneg.mp (hreflect (-u) (by simp [hu])))
      (hreflect u (by simp [hu]))
  apply Subtype.ext
  have h1 : (ℜ (x : A) : A) = 0 := congrArg E.subtype (heq0 r hrx)
  have h2 : (ℑ (x : A) : A) = 0 := congrArg E.subtype (heq0 im himx)
  rw [← realPart_add_I_smul_imaginaryPart (x : A), h1, h2, smul_zero, add_zero]; rfl

/-- Composition of completely positive maps is completely positive. -/
theorem IsCompletelyPositive.comp {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} {G : OperatorSubsystem C}
    {ψ : F →ₗ[ℂ] G} {φ : E →ₗ[ℂ] F}
    (hψ : IsCompletelyPositive ψ) (hφ : IsCompletelyPositive φ) :
    IsCompletelyPositive (LinearMap.comp ψ φ) := fun k M hM ↦
      by
  have h1 : (M.map (LinearMap.comp ψ φ)).map G.subtype =
    ((M.map φ).map ψ).map G.subtype := by ext i j; rfl
  rw [h1]; exact hψ k (M.map φ) (hφ k M hM)

/-- Composition of complete order embeddings is a complete order embedding. -/
theorem IsCompleteOrderEmbedding.comp {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {G : OperatorSubsystem C} {ψ : F →ₗ[ℂ] G} {φ : E →ₗ[ℂ] F}
    (hψ : IsCompleteOrderEmbedding ψ) (hφ : IsCompleteOrderEmbedding φ) :
    IsCompleteOrderEmbedding (LinearMap.comp ψ φ) := fun k M ↦
      by
  have h1 : (M.map (LinearMap.comp ψ φ)).map G.subtype =
    ((M.map φ).map ψ).map G.subtype := by ext i j; rfl
  rw [h1, ← hψ k (M.map φ), ← hφ k M]

/-- `E.subtypeToTop` is a complete order embedding. -/
theorem isCompleteOrderEmbedding_subtypeToTop (E : OperatorSubsystem A) :
    IsCompleteOrderEmbedding E.subtypeToTop := fun _ _ ↦ Iff.rfl

/-- Any `CompletelyPositiveMap A B` induces a completely positive map between `⊤` subsystems. -/
theorem isCompletelyPositive_mapTop (φ : A →CP B) :
    IsCompletelyPositive (mapTop (φ : A →ₗ[ℂ] B)) := fun k M hM ↦ by
  have heq : (M.map (mapTop (φ : A →ₗ[ℂ] B))).map (⊤ : OperatorSubsystem B).subtype =
      (M.map (⊤ : OperatorSubsystem A).subtype).map φ := by ext i j; rfl
  rw [heq]; exact φ.map_cstarMatrix_nonneg (M.map (⊤ : OperatorSubsystem A).subtype) hM

end Order

/-! ### Norm Bounds for Positive Functionals and State Space -/

section StateSpaceBasic
variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- The **state space** of a concrete operator subsystem `E : OperatorSubsystem A`:
weak-* continuous functionals `φ : WeakDual ℂ E` with `φ 1 = 1` and `0 ≤ φ x` for `0 ≤ (x : A)`. -/
def stateSpace (E : OperatorSubsystem A) : Set (WeakDual ℂ E) :=
  { φ | φ 1 = 1 ∧ ∀ x : E, 0 ≤ (x : A) → 0 ≤ φ x }

theorem stateSpace_def (E : OperatorSubsystem A) :
    E.stateSpace = { φ : WeakDual ℂ E | φ 1 = 1 ∧ ∀ x : E, 0 ≤ (x : A) → 0 ≤ φ x } := rfl

@[simp, grind =] theorem mem_stateSpace_iff {E : OperatorSubsystem A} {φ : WeakDual ℂ E} :
    φ ∈ E.stateSpace ↔ φ 1 = 1 ∧ ∀ x : E, 0 ≤ (x : A) → 0 ≤ φ x := Iff.rfl

/-- **Convexity of the state space** of a concrete operator subsystem. -/
theorem convex_stateSpace (E : OperatorSubsystem A) : Convex ℝ E.stateSpace := by
  intro φ hφ ψ hψ s t hs ht hst
  refine ⟨?_, fun x hx ↦ add_nonneg (smul_nonneg hs (hφ.2 x hx)) (smul_nonneg ht (hψ.2 x hx))⟩
  change s • φ 1 + t • ψ 1 = 1
  rw [hφ.1, hψ.1, Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add,
    hst, Complex.ofReal_one]

/-- The state space of `E` is weak-* closed. -/
theorem isClosed_stateSpace (E : OperatorSubsystem A) : IsClosed E.stateSpace := by
  have heq : E.stateSpace =
      { φ : WeakDual ℂ E | φ 1 = 1 } ∩ { φ : WeakDual ℂ E | ∀ x : E, 0 ≤ x → 0 ≤ φ x } := by
    ext φ; rfl
  rw [heq]
  exact (isClosed_eq (WeakDual.continuous_eval continuous_id (1 : E)) continuous_const).inter
    WeakDual.isClosed_setOf_map_nonneg

end StateSpaceBasic

section StateSpace
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every positive `ℂ`-linear functional `φ : E →ₗ[ℂ] ℂ` satisfies the sharp operator-norm bound
`‖φ x‖ ≤ (φ 1).re * ‖x‖`. -/
theorem norm_apply_le_re_map_one_mul_norm {E : OperatorSubsystem A} {φ : E →ₗ[ℂ] ℂ}
    (hφ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ φ x) (x : E) : ‖φ x‖ ≤ (φ 1).re * ‖x‖ := by
  by_cases hx : φ x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (Complex.nonneg_iff.mp (hφ 1 zero_le_one)).1 (norm_nonneg x)
  · have hpos : 0 < ‖φ x‖ := norm_pos_iff.mpr hx
    let ζ : ℂ := star (φ x) / (‖φ x‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, Complex.norm_real, div_self hpos.ne']
    have hζ_mul : ζ * φ x = (‖φ x‖ : ℂ) := by
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    have hpos_top : IsPositive ((topEquiv ℂ).toLinearMap.comp φ) := fun y hy ↦ hφ y hy
    have hstar : ∀ y : E, φ (star y) = star (φ y) := fun y ↦ by
      simpa using congrArg (⊤ : OperatorSubsystem ℂ).subtype (hpos_top.map_star y)
    let u : E := ((2 : ℂ)⁻¹) • (ζ • x + star (ζ • x))
    have hu_coe : (u : A) = ((2 : ℂ)⁻¹) • (ζ • (x : A) + star (ζ • (x : A))) := rfl
    have hu_sa : IsSelfAdjoint (u : A) := by
      rw [IsSelfAdjoint, hu_coe, star_smul, star_add, star_star, add_comm]; simp
    have hu_norm : ‖(u : A)‖ ≤ ‖x‖ := by
      calc ‖(u : A)‖ = ‖(2 : ℂ)⁻¹‖ * ‖ζ • (x : A) + star (ζ • (x : A))‖ := by
            rw [hu_coe, norm_smul]
        _ ≤ (2 : ℝ)⁻¹ * (‖ζ • (x : A)‖ + ‖star (ζ • (x : A))‖) := by
            rw [norm_inv, Complex.norm_ofNat]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = ‖x‖ := by rw [norm_star, norm_smul, hζ_norm, one_mul, norm_coe]; ring
    have hu_le : (u : A) ≤ (‖x‖ : ℂ) • (1 : A) := by
      have h1 := hu_sa.le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one] at h1
      have h2 : 0 ≤ (‖x‖ - ‖(u : A)‖) • (1 : A) :=
        smul_nonneg (sub_nonneg.mpr hu_norm) zero_le_one
      rw [sub_smul] at h2
      have h3 := h1.trans (sub_nonneg.mp h2); rwa [← Complex.coe_smul] at h3
    have hφu : φ u = (‖φ x‖ : ℂ) := by
      simp only [u, map_smul, map_add, hstar, smul_eq_mul, hζ_mul, Complex.star_def,
        Complex.conj_ofReal]; ring
    have hdiff := hφ ((‖x‖ : ℂ) • 1 - u) (sub_nonneg.mpr hu_le)
    rw [map_sub, map_smul, smul_eq_mul, hφu] at hdiff
    have hre := (Complex.nonneg_iff.mp hdiff).1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    linarith

/-- Every state of `E` has strong-dual operator norm at most `1`. -/
theorem norm_toStrongDual_le_one_of_mem_stateSpace {E : OperatorSubsystem A} {φ : WeakDual ℂ E}
    (hφ : φ ∈ E.stateSpace) : ‖WeakDual.toStrongDual φ‖ ≤ 1 := by
  refine (WeakDual.toStrongDual φ).opNorm_le_bound zero_le_one fun x ↦ ?_
  have hb := norm_apply_le_re_map_one_mul_norm
    (φ := (WeakDual.toStrongDual φ : E →ₗ[ℂ] ℂ)) hφ.2 x
  have h1 : ((WeakDual.toStrongDual φ : E →ₗ[ℂ] ℂ) 1).re = 1 := by
    change (φ 1).re = 1; rw [hφ.1, Complex.one_re]
  rw [h1] at hb; exact hb

/-- **Weak-* compactness of the state space** of a concrete operator subsystem (Banach–Alaoglu). -/
theorem isCompact_stateSpace (E : OperatorSubsystem A) : IsCompact E.stateSpace :=
  (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := E) 0 1).of_isClosed_subset
    E.isClosed_stateSpace fun _ hφ ↦ by simpa using norm_toStrongDual_le_one_of_mem_stateSpace hφ

/-- **Existence of states**: every operator subsystem of a nontrivial unital C⋆-algebra has a
state (by restricting a state of `A`). -/
theorem stateSpace_nonempty [Nontrivial A] (E : OperatorSubsystem A) :
    E.stateSpace.Nonempty := by
  obtain ⟨φ, hφ⟩ := TauCeti.stateSpace_nonempty (A := A)
  exact ⟨StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp E.subtypeCLM),
    TauCeti.map_one_of_mem_stateSpace hφ, fun _ hx ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ hx⟩

end StateSpace

/-! ### Krein's Positive Functional Extension and Finite-Dimensional Arveson Extension -/

section Extension
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Krein's positive functional extension lemma**: every positive `ℂ`-linear functional `φ` on a
concrete operator subsystem `E : OperatorSubsystem A` extends to a positive continuous `ℂ`-linear
functional `ψ : A →P[ℂ] ℂ` on `A` whose operator norm satisfies `(‖(ψ : A →L[ℂ] ℂ)‖ : ℂ) = φ 1`. -/
theorem exists_positive_extension (E : OperatorSubsystem A) (φ : E →ₗ[ℂ] ℂ)
    (hφ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ φ x) :
    ∃ ψ : A →P[ℂ] ℂ, (∀ x : E, ψ (x : A) = φ x) ∧ (‖(ψ : A →L[ℂ] ℂ)‖ : ℂ) = φ 1 := by
  let f : E.carrier →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ φ ⟨x.val, x.property⟩
      map_add' := fun x y ↦ φ.map_add ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
      map_smul' := fun c x ↦ φ.map_smul c ⟨x.val, x.property⟩ }
  obtain ⟨g, hg_nonneg, hg_ext⟩ :=
    PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem E.carrier E.isOperatorSystem f
      fun x hx ↦ hφ ⟨x.val, x.property⟩ hx
  let ψ : A →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass
    (PositiveLinearMap.mk₀ g.toLinearMap hg_nonneg)
  have hψ_ext : ∀ x : E, ψ (x : A) = φ x := fun x ↦ hg_ext ⟨x.val, x.property⟩
  refine ⟨ψ, hψ_ext, ?_⟩
  rw [PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one ψ]
  simpa using hψ_ext 1

/-- **Finite-dimensional Arveson extension theorem**: every completely positive `ℂ`-linear map
`Φ : E →ₗ[ℂ] CStarMatrix n n ℂ` (with `[Fintype n]`) from an operator subsystem `E` of a unital
C⋆-algebra `A` extends to a completely positive map `Ψ : A →CP CStarMatrix n n ℂ`. -/
theorem exists_completelyPositive_extension_cstarMatrix {n : Type*} [Fintype n]
    (E : OperatorSubsystem A) (Φ : E →ₗ[ℂ] CStarMatrix n n ℂ)
    (hΦ : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map E.subtype → 0 ≤ M.map Φ) :
    ∃ Ψ : A →CP CStarMatrix n n ℂ, ∀ x : E, Ψ (x : A) = Φ x := by
  classical
  let k := Fintype.card n
  let e : n ≃ Fin k := Fintype.equivFinOfCardEq rfl
  let r : CStarMatrix n n ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ := CStarMatrix.reindexₐ ℂ ℂ e
  let Φ' : E.carrier →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
    { toFun := fun x ↦ r (Φ ⟨x.val, x.property⟩)
      map_add' := fun x y ↦ by
        rw [show (⟨(x + y).val, (x + y).property⟩ : E) =
          ⟨x.val, x.property⟩ + ⟨y.val, y.property⟩ from rfl,
          map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [show (⟨(c • x).val, (c • x).property⟩ : E) = c • ⟨x.val, x.property⟩ from rfl,
          map_smul, map_smul, RingHom.id_apply] }
  have hΦ' : PaperLib.Submodule.IsCompletelyPositiveOn E.carrier Φ' := fun m M hM ↦ by
    let ME : CStarMatrix (Fin m) (Fin m) E :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟨(M i j : A), (M i j).property⟩)
    have hME : ME.map E.subtype = M.map E.carrier.subtype := by ext i j; rfl
    have hpos := hΦ m ME (hME.symm ▸ hM)
    have heq : M.map Φ' = (ME.map Φ).map r.toNonUnitalStarAlgHom := by ext i j; rfl
    rw [heq]
    exact map_nonneg (CStarMatrix.mapₙₐ r.toNonUnitalStarAlgHom) hpos
  obtain ⟨Ψ', hΨ'_ext⟩ :=
    PaperLib.Submodule.exists_cp_extension_cstarMatrix E.carrier E.isOperatorSystem k Φ' hΦ'
  let Ψ : A →CP CStarMatrix n n ℂ :=
    { toLinearMap := r.symm.toAlgEquiv.toLinearMap.comp
        (Ψ' : A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
      map_cstarMatrix_nonneg' := fun m M hM ↦ by
        have heq : M.map (r.symm.toAlgEquiv.toLinearMap.comp
            (Ψ' : A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)) =
            CStarMatrix.mapₙₐ r.symm.toNonUnitalStarAlgHom (M.map Ψ') := by ext i j; rfl
        rw [LinearMap.toFun_eq_coe, heq]
        exact map_nonneg (CStarMatrix.mapₙₐ r.symm.toNonUnitalStarAlgHom)
          (Ψ'.map_cstarMatrix_nonneg M hM) }
  refine ⟨Ψ, fun x ↦ ?_⟩
  change r.symm (Ψ' (x : A)) = Φ x
  have h1 : Ψ' (⟨(x : A), x.property⟩ : E.carrier) = Φ' ⟨(x : A), x.property⟩ :=
    hΨ'_ext ⟨(x : A), x.property⟩
  change Ψ' (x : A) = r (Φ x) at h1
  rw [h1, r.symm_apply_apply]

end Extension

end OperatorSubsystem

/-! ### Choi–Effros Lemmas and Finite-Dimensional Cesàro Idempotents -/

namespace CompletelyPositiveMap

section ChoiEffros
variable {C B : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma map_star_eq (Ψ : C →CP B) (a : C) : Ψ (star a) = star (Ψ a) :=
  LinearMap.map_star_of_cstarMatrix_fin_two (Ψ : C →ₗ[ℂ] B)
    (fun M hM ↦ Ψ.map_cstarMatrix_nonneg M hM) a

/-- **Choi–Effros null-product lemma**: if `Ψ : C →CP B` is a unital completely positive map and
`0 ≤ d` satisfies `Ψ d = 0`, then `Ψ (d * y) = 0` and `Ψ (y * d) = 0` for every `y : C`. -/
theorem map_mul_eq_zero_of_nonneg_of_map_eq_zero (Ψ : C →CP B) (hΨ1 : Ψ 1 = 1) {d : C}
    (hd : 0 ≤ d) (hΨd : Ψ d = 0) (y : C) : Ψ (d * y) = 0 ∧ Ψ (y * d) = 0 := by
  have hright : ∀ z : C, Ψ (z * d) = 0 := fun z ↦ by
    have hdsa : IsSelfAdjoint d := .of_nonneg hd
    have h2 : d * (star z * z) * d ≤ ‖z‖ ^ 2 • (d * d) := by
      have hc := star_left_conjugate_le_conjugate (CStarAlgebra.star_mul_le_algebraMap_norm_sq z) d
      rwa [hdsa.star_eq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
        at hc
    have h3 : d * d ≤ ‖d‖ • d := by
      have hsq : CFC.sqrt d * CFC.sqrt d = d := CFC.sqrt_mul_sqrt_self d hd
      have hsqsa : IsSelfAdjoint (CFC.sqrt d) := .of_nonneg (CFC.sqrt_nonneg d)
      have hc := star_left_conjugate_le_conjugate hdsa.le_algebraMap_norm_self (CFC.sqrt d)
      rw [hsqsa.star_eq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
        hsq] at hc
      have hdd : CFC.sqrt d * d * CFC.sqrt d = d * d := by
        calc CFC.sqrt d * d * CFC.sqrt d
            = CFC.sqrt d * (CFC.sqrt d * CFC.sqrt d) * CFC.sqrt d := by rw [hsq]
          _ = (CFC.sqrt d * CFC.sqrt d) * (CFC.sqrt d * CFC.sqrt d) := by simp [mul_assoc]
          _ = d * d := by rw [hsq]
      rwa [hdd] at hc
    have h4 : star (z * d) * (z * d) ≤ (‖z‖ ^ 2 * ‖d‖) • d := by
      have heq : star (z * d) * (z * d) = d * (star z * z) * d := by
        rw [star_mul, hdsa.star_eq]; simp [mul_assoc]
      rw [heq, mul_smul]; exact h2.trans (smul_le_smul_of_nonneg_left h3 (sq_nonneg _))
    have hmono : Ψ (star (z * d) * (z * d)) ≤ 0 := by
      have h5 := OrderHomClass.mono Ψ h4
      rwa [← Complex.coe_smul, map_smul, hΨd, smul_zero] at h5
    exact star_mul_self_eq_zero.mp <|
      le_antisymm ((Ψ.star_map_mul_map_le hΨ1 (z * d)).trans hmono) (star_mul_self_nonneg _)
  refine ⟨?_, hright y⟩
  have h := congrArg star (hright (star y))
  rwa [← Ψ.map_star_eq, star_mul, star_star, (IsSelfAdjoint.of_nonneg hd).star_eq, star_zero] at h

private lemma nonneg_of_forall_pos_add_smul_nonneg {a b : C}
    (h : ∀ n : ℕ, 0 ≤ a + ((n : ℝ) + 1)⁻¹ • b) : 0 ≤ a := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Filter.Tendsto (fun n : ℕ ↦ a + ((n : ℝ) + 1)⁻¹ • b) Filter.atTop (nhds a) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := a)).add (hinv.smul (tendsto_const_nhds (x := b)))
  exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend (Filter.Eventually.of_forall h)

/-- **Choi–Effros idempotent kernel lemma**: if `Ψ : C →CP C` is a unital completely positive
idempotent (`Ψ (Ψ c) = Ψ c`), `Ψ a = a`, and `Ψ x = 0`, then `Ψ (a * x) = 0` and `Ψ (x * a) = 0`. -/
theorem map_mul_eq_zero_of_idempotent (Ψ : C →CP C) (hΨ1 : Ψ 1 = 1)
    (hidem : ∀ c : C, Ψ (Ψ c) = Ψ c) {a x : C} (ha : Ψ a = a) (hx : Ψ x = 0) :
    Ψ (a * x) = 0 ∧ Ψ (x * a) = 0 := by
  have hsum_zero : ∀ u v : C, Ψ u = u → Ψ v = 0 →
      Ψ (star u * v) + Ψ (star v * u) = 0 := fun u v hu hv ↦ by
    set H : C := Ψ (star u * v) + Ψ (star v * u)
    set P : C := Ψ (star v * v)
    have hquad : ∀ t : ℝ, 0 ≤ t • H + (t ^ 2) • P := fun t ↦ by
      let w : C := u + (t : ℂ) • v
      have hΨw : Ψ w = u := by rw [map_add, map_smul, hu, hv, smul_zero, add_zero]
      have hmono := OrderHomClass.mono Ψ (hΨw ▸ Ψ.star_map_mul_map_le hΨ1 w)
      rw [hidem] at hmono
      have hexp : star w * w = star u * u + (t : ℂ) • (star u * v + star v * u) +
          ((t ^ 2 : ℝ) : ℂ) • (star v * v) := by
        simp only [w, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, mul_add, add_mul,
          mul_smul_comm, smul_mul_assoc, smul_smul, smul_add]
        push_cast; rw [sq]; abel
      rw [hexp, map_add, map_add, map_smul, map_smul, map_add, Complex.coe_smul, Complex.coe_smul]
        at hmono
      simpa [H, P, add_assoc] using sub_nonneg.mpr hmono
    have hH_nonneg : 0 ≤ H := nonneg_of_forall_pos_add_smul_nonneg fun n ↦ by
      have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hq := smul_nonneg (inv_nonneg.mpr ht.le) (hquad ((n : ℝ) + 1)⁻¹)
      rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sq, ← mul_assoc,
        inv_mul_cancel₀ ht.ne', one_mul] at hq
    have hH_nonpos : 0 ≤ -H := nonneg_of_forall_pos_add_smul_nonneg fun n ↦ by
      have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hq := smul_nonneg (inv_nonneg.mpr ht.le) (hquad (-((n : ℝ) + 1)⁻¹))
      rwa [smul_add, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_sq,
        smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hq
    exact le_antisymm (neg_nonneg.mp hH_nonpos) hH_nonneg
  have hstar_mul : ∀ u v : C, Ψ u = u → Ψ v = 0 → Ψ (star u * v) = 0 := fun u v hu hv ↦ by
    have h1 := hsum_zero u v hu hv
    have h2 := hsum_zero u (Complex.I • v) hu (by rw [map_smul, hv, smul_zero])
    simp only [mul_smul_comm, star_smul, Complex.star_def, Complex.conj_I, neg_smul, smul_mul_assoc,
      neg_mul, map_smul, map_neg] at h2
    have h3 : Ψ (star u * v) - Ψ (star v * u) = 0 := by
      have hmul := congrArg (fun z : C ↦ (-Complex.I) • z) h2
      simp only [smul_add, smul_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        smul_zero] at hmul
      rwa [← sub_eq_add_neg] at hmul
    have h2eq : (2 : ℂ) • Ψ (star u * v) = 0 := by
      rw [two_smul]
      calc Ψ (star u * v) + Ψ (star u * v)
          = (Ψ (star u * v) + Ψ (star v * u)) + (Ψ (star u * v) - Ψ (star v * u)) := by abel
        _ = 0 := by rw [h1, h3, add_zero]
    exact (smul_eq_zero.mp h2eq).resolve_left (by norm_num)
  refine ⟨by simpa [star_star] using hstar_mul (star a) x (by rw [Ψ.map_star_eq, ha]) hx, ?_⟩
  have h := congrArg star (hstar_mul a (star x) ha (by rw [Ψ.map_star_eq, hx, star_zero]))
  rwa [← Ψ.map_star_eq, star_mul, star_star, star_star, star_zero] at h

/-- If `C` is a simple unital C⋆-algebra and `E : OperatorSubsystem C` generates `C`
(`E.cstarClosure = ⊤`), then any unital completely positive idempotent `Ψ : C →CP C` fixing `E`
pointwise equals the identity. -/
theorem idempotent_eq_id_of_isSimpleRing [IsSimpleRing C] {E : OperatorSubsystem C}
    (hgen : E.cstarClosure = ⊤) (Ψ : C →CP C) (hΨ1 : Ψ 1 = 1)
    (hidem : ∀ c : C, Ψ (Ψ c) = Ψ c) (hfix : ∀ x : E, Ψ (x : C) = x) (c : C) :
    Ψ c = c := by
  let S : StarSubalgebra ℂ C :=
    { carrier := { a : C | ∀ x : C, Ψ x = 0 → Ψ (a * x) = 0 ∧ Ψ (x * a) = 0 }
      mul_mem' := fun ha hb x hx ↦
        ⟨by rw [mul_assoc]; exact (ha _ (hb x hx).1).1,
         by rw [← mul_assoc]; exact (hb _ (ha x hx).2).2⟩
      one_mem' := fun x hx ↦ by simp [hx]
      add_mem' := fun ha hb x hx ↦
        ⟨by rw [add_mul, map_add, (ha x hx).1, (hb x hx).1, add_zero],
         by rw [mul_add, map_add, (ha x hx).2, (hb x hx).2, add_zero]⟩
      zero_mem' := fun x _ ↦ by simp
      algebraMap_mem' := fun r x hx ↦
        ⟨by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, hx, smul_zero],
         by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, hx, smul_zero]⟩
      star_mem' := fun {a} ha x hx ↦ by
        have hxstar : Ψ (star x) = 0 := by rw [Ψ.map_star_eq, hx, star_zero]
        refine ⟨?_, ?_⟩
        · have h := congrArg star (ha (star x) hxstar).2
          rwa [← Ψ.map_star_eq, star_mul, star_star, star_zero] at h
        · have h := congrArg star (ha (star x) hxstar).1
          rwa [← Ψ.map_star_eq, star_mul, star_star, star_zero] at h }
  have hES : (E : Set C) ⊆ S := fun a ha x hx ↦
    Ψ.map_mul_eq_zero_of_idempotent hΨ1 hidem (hfix ⟨a, ha⟩) hx
  have hS_closed : IsClosed (S : Set C) := by
    have heq : (S : Set C) = ⋂ x : { x : C // Ψ x = 0 },
        ({ a : C | Ψ (a * x.val) = 0 } ∩ { a : C | Ψ (x.val * a) = 0 }) := by ext a; simp [S]
    rw [heq]
    refine isClosed_iInter fun x ↦ (isClosed_eq (Ψ.continuous.comp (continuous_mul_const x.val))
      continuous_const).inter (isClosed_eq (Ψ.continuous.comp (continuous_const_mul x.val))
      continuous_const)
  have hS_top : S = ⊤ := top_unique (hgen ▸ E.cstarClosure_minimal hES hS_closed)
  let I : TwoSidedIdeal C := TwoSidedIdeal.mk' { x : C | Ψ x = 0 } (by simp)
    (fun {x y} hx hy ↦ show Ψ (x + y) = 0 by
      rw [map_add, show Ψ x = 0 from hx, show Ψ y = 0 from hy, add_zero])
    (fun {x} hx ↦ show Ψ (-x) = 0 by rw [map_neg, show Ψ x = 0 from hx, neg_zero])
    (fun {a x} hx ↦ ((hS_top.symm ▸ trivial : a ∈ S) x hx).1)
    (fun {x a} hx ↦ ((hS_top.symm ▸ trivial : a ∈ S) x hx).2)
  have hinj : ∀ x : C, Ψ x = 0 → x = 0 := fun x hx ↦ by
    by_contra hne
    have hxI : x ∈ I := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr hx
    have h10 : Ψ 1 = 0 :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (IsSimpleRing.one_mem_of_ne_zero_mem I hne hxI)
    rw [hΨ1] at h10; exact one_ne_zero h10
  exact (sub_eq_zero.mp (hinj (c - Ψ c) (by rw [map_sub, hidem, sub_self]))).symm

/-- **Finite-dimensional Cesàro cluster-point idempotent**: every unital completely positive
endomorphism `Φ : C →CP C` on a finite-dimensional unital C⋆-algebra admits a unital completely
positive idempotent `Ψ : C →CP C` with `Φ (Ψ c) = Ψ c` and fixing every fixed point of `Φ`. -/
theorem exists_idempotent_cesaro_cluster [FiniteDimensional ℂ C] (Φ : C →CP C) (hΦ1 : Φ 1 = 1) :
    ∃ Ψ : C →CP C, Ψ 1 = 1 ∧ (∀ c : C, Ψ (Ψ c) = Ψ c) ∧ (∀ c : C, Φ (Ψ c) = Ψ c) ∧
      (∀ c : C, Φ c = c → Ψ c = c) := by
  let T : C →L[ℂ] C := (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Φ)
  have h1_le : ‖(1 : C)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial C with _ | _
    · rw [Subsingleton.elim (1 : C) 0, norm_zero]; exact zero_le_one
    · simp
  have hId_le : ‖(1 : C →L[ℂ] C)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hT_norm : ‖T‖ ≤ 1 := by
    rw [PaperLib.Analysis.OperatorSpace.norm_toContinuousLinearMap Φ, hΦ1]; exact h1_le
  have hTpow_cp : ∀ (m k : ℕ) (M : CStarMatrix (Fin k) (Fin k) C), 0 ≤ M → 0 ≤ M.map (T ^ m) := by
    intro m; induction m with
    | zero =>
      intro k M hM
      exact (show M.map ((T ^ 0 : C →L[ℂ] C) : C → C) = M by ext i j; rfl) ▸ hM
    | succ m ih =>
      intro k M hM
      have heq : M.map ((T ^ (m + 1) : C →L[ℂ] C) : C → C) =
          (M.map ((T ^ m : C →L[ℂ] C) : C → C)).map Φ := by ext i j; rw [pow_succ']; rfl
      rw [heq]; exact Φ.map_cstarMatrix_nonneg _ (ih k M hM)
  have hTpow_fix : ∀ (m : ℕ) (c : C), Φ c = c → (T ^ m) c = c := fun m c hc ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ']; change Φ ((T ^ m) c) = c; rw [ih, hc]
  have hTpow_norm : ∀ m : ℕ, ‖T ^ m‖ ≤ 1 := fun m ↦ by
    cases m with
    | zero => simpa using hId_le
    | succ m => exact (norm_pow_le' T (Nat.succ_pos m)).trans (pow_le_one₀ (norm_nonneg T) hT_norm)
  let S : ℕ → (C →L[ℂ] C) := fun n ↦
    ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • ∑ m ∈ Finset.range (n + 1), T ^ m
  have hS_ball : ∀ n : ℕ, S n ∈ Metric.closedBall (0 : C →L[ℂ] C) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖S n‖ = ((n : ℝ) + 1)⁻¹ * ‖∑ m ∈ Finset.range (n + 1), T ^ m‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ m ∈ Finset.range (n + 1), ‖T ^ m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _m ∈ Finset.range (n + 1), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hTpow_norm m) (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hpos.ne']
  have _ : ProperSpace (C →L[ℂ] C) := FiniteDimensional.proper ℂ (C →L[ℂ] C)
  obtain ⟨L, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : C →L[ℂ] C) 1).tendsto_subseq hS_ball
  have hS_cp : ∀ (n k : ℕ) (M : CStarMatrix (Fin k) (Fin k) C), 0 ≤ M → 0 ≤ M.map (S n) := by
    intro n k M hM
    have heq : M.map (S n) = (((n : ℝ) + 1)⁻¹ : ℝ) • ∑ m ∈ Finset.range (n + 1), M.map (T ^ m) := by
      ext i j
      simp only [S, CStarMatrix.map_apply, CStarMatrix.smul_apply, CStarMatrix.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, Complex.coe_smul]
    rw [heq]; exact smul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ hTpow_cp m k M hM)
  have hL_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) C), 0 ≤ M → 0 ≤ M.map L := fun k M hM ↦ by
    have hcont : Continuous (fun U : C →L[ℂ] C ↦ M.map U) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (ContinuousLinearMap.apply ℂ C (M i j)).continuous
    exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto (hcont.continuousAt.tendsto.comp hφ_lim)
      (Filter.Eventually.of_forall fun j ↦ hS_cp (φ j) k M hM)
  have hinv_cancel : ∀ n : ℕ, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) = 1 := fun n ↦ by
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; exact_mod_cast inv_mul_cancel₀ hne
  have hS_fix : ∀ (n : ℕ) (c : C), Φ c = c → S n c = c := fun n c hc ↦ by
    simp only [S, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, hTpow_fix _ c hc, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hinv_cancel n, one_smul]
  have hL_fix : ∀ c : C, Φ c = c → L c = c := fun c hc ↦ by
    have hconst : Filter.Tendsto (fun j : ℕ ↦ S (φ j) c) Filter.atTop (nhds c) := by
      simp_rw [hS_fix _ c hc]; exact tendsto_const_nhds
    exact tendsto_nhds_unique
      ((ContinuousLinearMap.apply ℂ C c).continuous.continuousAt.tendsto.comp hφ_lim) hconst
  have hTL : T * L = L := by
    have hdiff_eq : ∀ n : ℕ, T * S n - S n =
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (T ^ (n + 1) - 1) := fun n ↦ by
      have htel : T * (∑ m ∈ Finset.range (n + 1), T ^ m) - ∑ m ∈ Finset.range (n + 1), T ^ m =
          T ^ (n + 1) - 1 := by
        rw [Finset.mul_sum]
        have hshift : ∑ m ∈ Finset.range (n + 1), T * T ^ m =
            ∑ m ∈ Finset.range (n + 1), T ^ (m + 1) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
        rw [hshift, Finset.sum_range_succ, Finset.sum_range_succ']; simp only [pow_zero]; abel
      ext x
      have h := congrArg (fun U : C →L[ℂ] C ↦ U x) htel
      simp only [S, sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, map_smul, ← smul_sub] at h ⊢
      rw [h]
    have hdiff_zero : Filter.Tendsto (fun n : ℕ ↦ T * S n - S n) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (show Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * 2) Filter.atTop (nhds 0) by
          simpa using (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).mul_const 2)
      rw [hdiff_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖T ^ (n + 1) - 1‖ ≤ ‖T ^ (n + 1)‖ + ‖(1 : C →L[ℂ] C)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hTpow_norm (n + 1)) hId_le
        _ = 2 := by norm_num
    have hsub_lim := ((continuous_const_mul T).continuousAt.tendsto.comp hφ_lim).sub hφ_lim
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub_lim (hdiff_zero.comp hφ_mono.tendsto_atTop))
  have hSL : ∀ n : ℕ, S n * L = L := fun n ↦ by
    have hpowL : ∀ m : ℕ, T ^ m * L = L := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [pow_succ', mul_assoc, ih, hTL]
    ext x
    simp only [S, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply]
    rw [show (∑ m ∈ Finset.range (n + 1), (T ^ m) (L x)) =
        ∑ _m ∈ Finset.range (n + 1), L x from
      Finset.sum_congr rfl fun m _ ↦ congrArg (fun U : C →L[ℂ] C ↦ U x) (hpowL m),
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      hinv_cancel n, one_smul]
  have hLL : L * L = L := by
    have hconst : Filter.Tendsto (fun j : ℕ ↦ S (φ j) * L) Filter.atTop (nhds L) := by
      simp_rw [hSL]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ((continuous_mul_const L).continuousAt.tendsto.comp hφ_lim) hconst
  exact ⟨⟨L.toLinearMap, hL_cp⟩, hL_fix 1 hΦ1, fun c ↦ congrArg (fun U : C →L[ℂ] C ↦ U c) hLL,
    fun c ↦ congrArg (fun U : C →L[ℂ] C ↦ U c) hTL, hL_fix⟩

end ChoiEffros

end CompletelyPositiveMap

/-! ### C⋆-Extensions, Hamana's C⋆-Envelope, and Finite-Dimensional Simple C⋆-Envelopes -/

namespace OperatorSubsystem

section CStarEnvelope
universe u v w
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {C : Type v} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- A **C⋆-extension** of `E : OperatorSubsystem A` is a unital complete order embedding
`ι : E →ₗ[ℂ] (⊤ : OperatorSubsystem C)` whose image generates `C` as a C⋆-algebra. -/
def IsCStarExtension (E : OperatorSubsystem A) (ι : E →ₗ[ℂ] (⊤ : OperatorSubsystem C)) : Prop :=
  IsUnital ι ∧ IsCompleteOrderEmbedding ι ∧
    (StarAlgebra.adjoin ℂ (Set.range fun x : E ↦ (ι x : C))).topologicalClosure = ⊤

theorem isCStarExtension_def (E : OperatorSubsystem A) (ι : E →ₗ[ℂ] (⊤ : OperatorSubsystem C)) :
    IsCStarExtension E ι = (IsUnital ι ∧ IsCompleteOrderEmbedding ι ∧
      (StarAlgebra.adjoin ℂ (Set.range fun x : E ↦ (ι x : C))).topologicalClosure = ⊤) := rfl

@[simp, grind =] theorem isCStarExtension_iff {E : OperatorSubsystem A}
    {ι : E →ₗ[ℂ] (⊤ : OperatorSubsystem C)} :
    IsCStarExtension E ι ↔ IsUnital ι ∧ IsCompleteOrderEmbedding ι ∧
      (StarAlgebra.adjoin ℂ (Set.range fun x : E ↦ (ι x : C))).topologicalClosure = ⊤ := Iff.rfl

/-- Hamana's **C⋆-envelope** universal property: a C⋆-extension `(C, ι)` of `E` such that every
UCP map `φ : C →CP B` into any unital C⋆-algebra `B : Type w` whose composition with `ι` is a
complete order embedding is itself a complete order embedding. -/
def IsCStarEnvelope (E : OperatorSubsystem A) (ι : E →ₗ[ℂ] (⊤ : OperatorSubsystem C)) : Prop :=
  IsCStarExtension E ι ∧
    ∀ (B : Type w) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      (φ : C →CP B), φ 1 = 1 →
      IsCompleteOrderEmbedding ((mapTop (φ : C →ₗ[ℂ] B)).comp ι) →
      IsCompleteOrderEmbedding (mapTop (φ : C →ₗ[ℂ] B))

theorem isCStarEnvelope_def (E : OperatorSubsystem A) (ι : E →ₗ[ℂ] (⊤ : OperatorSubsystem C)) :
    IsCStarEnvelope.{u, v, w} E ι = (IsCStarExtension E ι ∧
      ∀ (B : Type w) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (φ : C →CP B), φ 1 = 1 →
        IsCompleteOrderEmbedding ((mapTop (φ : C →ₗ[ℂ] B)).comp ι) →
        IsCompleteOrderEmbedding (mapTop (φ : C →ₗ[ℂ] B))) := rfl

@[simp, grind =] theorem isCStarEnvelope_iff {E : OperatorSubsystem A}
    {ι : E →ₗ[ℂ] (⊤ : OperatorSubsystem C)} :
    IsCStarEnvelope.{u, v, w} E ι ↔ IsCStarExtension E ι ∧
      ∀ (B : Type w) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (φ : C →CP B), φ 1 = 1 →
        IsCompleteOrderEmbedding ((mapTop (φ : C →ₗ[ℂ] B)).comp ι) →
        IsCompleteOrderEmbedding (mapTop (φ : C →ₗ[ℂ] B)) := Iff.rfl

/-- The inclusion `E.subtypeToTop` is a C⋆-extension iff `E.cstarClosure = ⊤`. -/
theorem isCStarExtension_subtypeToTop_iff (E : OperatorSubsystem A) :
    IsCStarExtension E E.subtypeToTop ↔ E.cstarClosure = ⊤ := by
  have hrange : (Set.range fun x : E ↦ (E.subtypeToTop x : A)) = (E : Set A) := by
    ext a; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩
  rw [isCStarExtension_iff, hrange]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨E.isUnital_subtypeToTop, E.isCompleteOrderEmbedding_subtypeToTop, h⟩⟩

/-- **Finite-dimensional simple C⋆-envelope theorem (matrix equivalence form)**: if `C` is
`⋆`-isomorphic to `CStarMatrix n n ℂ` for finite nonempty `n` and `E.cstarClosure = ⊤`, then
`E.subtypeToTop` satisfies Hamana's `IsCStarEnvelope` property at every universe level. -/
theorem isCStarEnvelope_subtype_of_starAlgEquiv_cstarMatrix {n : Type*} [Fintype n]
    [Nonempty n] (e : C ≃⋆ₐ[ℂ] CStarMatrix n n ℂ) {E : OperatorSubsystem C}
    (hgen : E.cstarClosure = ⊤) : IsCStarEnvelope.{v, v, w} E E.subtypeToTop := by
  classical
  refine ⟨(isCStarExtension_subtypeToTop_iff E).mpr hgen, fun B _ _ _ φ hφ1 hφE ↦ ?_⟩
  let φE : E →ₗ[ℂ] B := (φ : C →ₗ[ℂ] B).comp E.subtype
  have hφE_inj : Function.Injective φE := fun _ _ hxy ↦ hφE.injective (Subtype.ext hxy)
  let EB : OperatorSubsystem B :=
    { carrier := LinearMap.range φE
      one_mem' := ⟨1, by simpa [φE] using hφ1⟩
      star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨star x, φ.map_star_eq (x : C)⟩ }
  let eqv : E ≃ₗ[ℂ] EB := LinearEquiv.ofBijective φE.rangeRestrict
    ⟨fun _ _ h ↦ hφE_inj (congrArg Subtype.val h), φE.surjective_rangeRestrict⟩
  let ψ₀ : EB →ₗ[ℂ] CStarMatrix n n ℂ :=
    (e.toAlgEquiv.toLinearMap.comp E.subtype).comp eqv.symm.toLinearMap
  have hψ₀_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) EB),
      0 ≤ M.map EB.subtype → 0 ≤ M.map ψ₀ := fun k M hM ↦ by
    let N : CStarMatrix (Fin k) (Fin k) E := M.map eqv.symm
    have hN_map : (N.map ((mapTop (φ : C →ₗ[ℂ] B)).comp E.subtypeToTop)).map
        (⊤ : OperatorSubsystem B).subtype = M.map EB.subtype := by
      ext i j; exact congrArg Subtype.val (eqv.apply_symm_apply (M i j))
    have hN_pos : 0 ≤ N.map E.subtype := (hφE k N).mpr (hN_map.symm ▸ hM)
    have heq : M.map ψ₀ = (N.map E.subtype).map e.toNonUnitalStarAlgHom := by ext i j; rfl
    rw [heq]; exact map_nonneg (CStarMatrix.mapₙₐ e.toNonUnitalStarAlgHom) hN_pos
  obtain ⟨Θm, hΘm⟩ := exists_completelyPositive_extension_cstarMatrix EB ψ₀ hψ₀_cp
  let Θ : B →CP C :=
    { toLinearMap := e.symm.toAlgEquiv.toLinearMap.comp (Θm : B →ₗ[ℂ] CStarMatrix n n ℂ)
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map (e.symm.toAlgEquiv.toLinearMap.comp (Θm : B →ₗ[ℂ] CStarMatrix n n ℂ)) =
            CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom (M.map Θm) := by ext i j; rfl
        rw [LinearMap.toFun_eq_coe, heq]
        exact map_nonneg (CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom)
          (Θm.map_cstarMatrix_nonneg M hM) }
  have hΘφE : ∀ x : E, Θ (φ (x : C)) = (x : C) := fun x ↦ by
    have hxmem : φ (x : C) ∈ EB := ⟨x, rfl⟩
    change e.symm (Θm (⟨φ (x : C), hxmem⟩ : EB).val) = (x : C)
    rw [hΘm ⟨φ (x : C), hxmem⟩, show (⟨φ (x : C), hxmem⟩ : EB) = eqv x from rfl]
    simp [ψ₀]
  let Φ : C →CP C :=
    { toLinearMap := (Θ : B →ₗ[ℂ] C).comp (φ : C →ₗ[ℂ] B)
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map ((Θ : B →ₗ[ℂ] C).comp (φ : C →ₗ[ℂ] B)) = (M.map φ).map Θ := by
          ext i j; rfl
        rw [LinearMap.toFun_eq_coe, heq]
        exact Θ.map_cstarMatrix_nonneg _ (φ.map_cstarMatrix_nonneg M hM) }
  have hΦ1 : Φ 1 = 1 := by change Θ (φ 1) = 1; simpa using hΘφE 1
  have _ : FiniteDimensional ℂ (CStarMatrix n n ℂ) :=
    (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ)).toAlgEquiv.toLinearEquiv.finiteDimensional
  have _ : FiniteDimensional ℂ C := e.symm.toAlgEquiv.toLinearEquiv.finiteDimensional
  have _ : IsSimpleRing C := by
    let eMat : C ≃+* Matrix n n ℂ :=
      e.toRingEquiv.trans (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.toRingEquiv
    exact IsSimpleRing.of_ringEquiv eMat.symm inferInstance
  obtain ⟨Ψ, hΨ1, hΨidem, hΦΨ, hΨfix⟩ := Φ.exists_idempotent_cesaro_cluster hΦ1
  have hΨid : ∀ c : C, Ψ c = c :=
    Ψ.idempotent_eq_id_of_isSimpleRing hgen hΨ1 hΨidem fun x ↦ hΨfix (x : C) (hΘφE x)
  have hΦid : ∀ c : C, Φ c = c := fun c ↦ by have h := hΦΨ c; rwa [hΨid c] at h
  intro k M
  refine ⟨fun hM ↦ isCompletelyPositive_mapTop φ k M hM, fun hMφ ↦ ?_⟩
  have h1 : (M.map (⊤ : OperatorSubsystem C).subtype).map φ =
      (M.map (mapTop (φ : C →ₗ[ℂ] B))).map (⊤ : OperatorSubsystem B).subtype := by ext i j; rfl
  have h2 : ((M.map (⊤ : OperatorSubsystem C).subtype).map φ).map Θ =
      M.map (⊤ : OperatorSubsystem C).subtype := by ext i j; exact hΦid (M i j : C)
  rw [← h2]; exact Θ.map_cstarMatrix_nonneg _ (h1.symm ▸ hMφ)

/-- **Finite-dimensional simple C⋆-envelope theorem on `CStarMatrix n n ℂ`**: any operator
subsystem `E` generating `CStarMatrix n n ℂ` (for finite nonempty `n`) has `CStarMatrix n n ℂ` as
its C⋆-envelope. -/
theorem isCStarEnvelope_subtype_cstarMatrix {n : Type v} [Fintype n] [Nonempty n] [DecidableEq n]
    {E : OperatorSubsystem (CStarMatrix n n ℂ)} (hgen : E.cstarClosure = ⊤) :
    IsCStarEnvelope.{v, v, w} E E.subtypeToTop :=
  isCStarEnvelope_subtype_of_starAlgEquiv_cstarMatrix
    (StarAlgEquiv.refl (R := ℂ) (A := CStarMatrix n n ℂ)) hgen

/-- Canonical `⋆`-algebra equivalence `(H →L[ℂ] H) ≃⋆ₐ[ℂ] CStarMatrix (Fin (finrank ℂ H))
(Fin (finrank ℂ H)) ℂ` induced by an orthonormal basis of a finite-dimensional complex Hilbert
space `H`. -/
def continuousLinearMapStarAlgEquivCStarMatrix (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] CStarMatrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ := by
  let b := stdOrthonormalBasis ℂ H
  let eEnd : (H →L[ℂ] H) ≃ₐ[ℂ] (H →ₗ[ℂ] H) :=
    { toFun := ContinuousLinearMap.toLinearMap, invFun := LinearMap.toContinuousLinearMap
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eAlg : (H →L[ℂ] H) ≃ₐ[ℂ]
      CStarMatrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ :=
    (eEnd.trans (LinearMap.toMatrixAlgEquiv b.toBasis)).trans
      (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (Module.finrank ℂ H)) (A := ℂ)).toAlgEquiv
  refine StarAlgEquiv.ofAlgEquiv eAlg fun T ↦ ?_
  ext i j
  have hentry : ∀ S : H →L[ℂ] H, ∀ r c : Fin (Module.finrank ℂ H),
      eAlg S r c = inner ℂ (b r) (S (b c)) := fun S r c ↦ by
    change LinearMap.toMatrixAlgEquiv b.toBasis S.toLinearMap r c = inner ℂ (b r) (S (b c))
    rw [LinearMap.toMatrixAlgEquiv_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
      b.repr_apply_apply]; rfl
  rw [hentry (star T) i j, CStarMatrix.star_apply, hentry T j i]
  change inner ℂ (b i) (ContinuousLinearMap.adjoint T (b j)) = star (inner ℂ (b j) (T (b i)))
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]; rfl

/-- **Finite-dimensional simple C⋆-envelope theorem on `B(H)`**: if `H` is a finite-dimensional
nontrivial complex Hilbert space and `E : OperatorSubsystem (H →L[ℂ] H)` generates `H →L[ℂ] H` as
a C⋆-algebra (`E.cstarClosure = ⊤`), then `E ↪ H →L[ℂ] H` satisfies `IsCStarEnvelope`. -/
theorem isCStarEnvelope_subtype_continuousLinearMap {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
    {E : OperatorSubsystem (H →L[ℂ] H)} (hgen : E.cstarClosure = ⊤) :
    IsCStarEnvelope.{v, v, w} E E.subtypeToTop := by
  have : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, Module.finrank_pos⟩⟩
  exact isCStarEnvelope_subtype_of_starAlgEquiv_cstarMatrix
    (continuousLinearMapStarAlgEquivCStarMatrix H) hgen

/-- **Finite-dimensional simple C⋆-envelope theorem (`StarAlgebra.adjoin` form)**: if `E`
generates `H →L[ℂ] H` algebraically (`StarAlgebra.adjoin ℂ (E : Set (H →L[ℂ] H)) = ⊤`), then
`E ↪ H →L[ℂ] H` satisfies `IsCStarEnvelope`. -/
theorem isCStarEnvelope_subtype_continuousLinearMap_of_adjoin_eq_top {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [Nontrivial H] {E : OperatorSubsystem (H →L[ℂ] H)}
    (hgen : StarAlgebra.adjoin ℂ (E : Set (H →L[ℂ] H)) = ⊤) :
    IsCStarEnvelope.{v, v, w} E E.subtypeToTop :=
  isCStarEnvelope_subtype_continuousLinearMap (cstarClosure_eq_top_of_adjoin_eq_top hgen)

end CStarEnvelope

/-! ### Multiplication Spans and Propagation Numbers -/

section Propagation
variable {A : Type*} [CStarAlgebra A]

/-- The `n`-fold multiplication span `E^{∘ n}` of `E : OperatorSubsystem A` (`E.carrier ^ n`). -/
def spanMul (E : OperatorSubsystem A) (n : ℕ) : Submodule ℂ A := E.carrier ^ n

theorem spanMul_def (E : OperatorSubsystem A) (n : ℕ) : E.spanMul n = E.carrier ^ n := rfl

@[simp, grind =] theorem spanMul_zero (E : OperatorSubsystem A) :
    E.spanMul 0 = Submodule.span ℂ {(1 : A)} := by
  rw [spanMul_def, Submodule.pow_zero, Submodule.one_eq_span]

@[simp, grind =] theorem spanMul_one (E : OperatorSubsystem A) :
    E.spanMul 1 = E.carrier := Submodule.pow_one _

/-- Recursive step `E^{∘ (n + 1)} = E^{∘ n} * E`. -/
theorem spanMul_succ (E : OperatorSubsystem A) (n : ℕ) :
    E.spanMul (n + 1) = E.spanMul n * E.carrier := rfl

/-- Additivity of multiplication spans: `E^{∘ (m + n)} = E^{∘ m} * E^{∘ n}`. -/
theorem spanMul_add (E : OperatorSubsystem A) (m n : ℕ) :
    E.spanMul (m + n) = E.spanMul m * E.spanMul n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [spanMul_def]
  · exact Submodule.pow_add E.carrier hn

/-- `1` belongs to `E.spanMul n` for every `n : ℕ`. -/
theorem one_mem_spanMul (E : OperatorSubsystem A) (n : ℕ) : (1 : A) ∈ E.spanMul n := by
  induction n with
  | zero => rw [spanMul_zero]; exact Submodule.subset_span (Set.mem_singleton 1)
  | succ n ih => rw [spanMul_succ]; simpa only [mul_one] using Submodule.mul_mem_mul ih E.one_mem'

/-- Products of elements in `E.spanMul m` and `E.spanMul n` lie in `E.spanMul (m + n)`. -/
theorem mul_mem_spanMul {E : OperatorSubsystem A} {m n : ℕ} {x y : A}
    (hx : x ∈ E.spanMul m) (hy : y ∈ E.spanMul n) : x * y ∈ E.spanMul (m + n) := by
  rw [spanMul_add]; exact Submodule.mul_mem_mul hx hy

/-- Monotonicity of multiplication spans: `m ≤ n → E.spanMul m ≤ E.spanMul n`. -/
theorem spanMul_mono (E : OperatorSubsystem A) {m n : ℕ} (h : m ≤ n) :
    E.spanMul m ≤ E.spanMul n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact fun _ hx ↦ by simpa only [mul_one] using mul_mem_spanMul hx (E.one_mem_spanMul k)

/-- Every multiplication span `E.spanMul n` is contained in `StarAlgebra.adjoin ℂ (E : Set A)`. -/
theorem spanMul_le_adjoin (E : OperatorSubsystem A) (n : ℕ) :
    E.spanMul n ≤ (StarAlgebra.adjoin ℂ (E : Set A)).toSubmodule := by
  induction n with
  | zero =>
    rw [spanMul_zero, Submodule.span_le, Set.singleton_subset_iff]
    exact (StarAlgebra.adjoin ℂ (E : Set A)).one_mem
  | succ n ih =>
    rw [spanMul_succ, Submodule.mul_le]
    exact fun _ hx _ hy ↦ (StarAlgebra.adjoin ℂ (E : Set A)).mul_mem (ih hx)
      (StarAlgebra.subset_adjoin ℂ (E : Set A) hy)

/-- If some `E.spanMul n = ⊤`, then `E` generates `A` as a `⋆`-algebra. -/
theorem adjoin_eq_top_of_spanMul_eq_top {E : OperatorSubsystem A} {n : ℕ}
    (h : E.spanMul n = ⊤) : StarAlgebra.adjoin ℂ (E : Set A) = ⊤ :=
  top_unique fun _ _ ↦ E.spanMul_le_adjoin n (h.symm ▸ trivial)

/-- The **propagation number** `prop(E) : ℕ∞` of `E`: the smallest positive integer `n ≥ 1` such
that `E^{∘ n}` is closed under multiplication, or `⊤` if none exists. -/
def propagationNumber (E : OperatorSubsystem A) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) = m ∧ E.spanMul n * E.spanMul n ≤ E.spanMul n }

theorem propagationNumber_def (E : OperatorSubsystem A) :
    E.propagationNumber =
      sInf { m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) = m ∧ E.spanMul n * E.spanMul n ≤ E.spanMul n } :=
  rfl

/-- Every operator subsystem has propagation number at least `1`. -/
theorem one_le_propagationNumber (E : OperatorSubsystem A) : 1 ≤ E.propagationNumber :=
  le_sInf fun _ ⟨n, hn, hm, _⟩ ↦ hm ▸ (by exact_mod_cast hn)

/-- If `1 ≤ n` and `E.spanMul n` is closed under multiplication, then `E.propagationNumber ≤ n`. -/
theorem propagationNumber_le_of_mul_le {E : OperatorSubsystem A} {n : ℕ} (hn : 1 ≤ n)
    (hmul : E.spanMul n * E.spanMul n ≤ E.spanMul n) : E.propagationNumber ≤ n :=
  sInf_le ⟨n, hn, rfl, hmul⟩

/-- Propagation number equals `1` iff `E^{∘ 2} ≤ E` (equivalently `E` is closed under mul). -/
theorem propagationNumber_eq_one_iff (E : OperatorSubsystem A) :
    E.propagationNumber = 1 ↔ E.spanMul 2 ≤ E.carrier := by
  have h2 : E.spanMul 1 * E.spanMul 1 = E.spanMul 2 := by rw [← spanMul_add]
  refine ⟨fun h ↦ ?_, fun h ↦
    le_antisymm (propagationNumber_le_of_mul_le le_rfl (by rwa [h2, spanMul_one]))
      E.one_le_propagationNumber⟩
  have hne : { m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) = m ∧
      E.spanMul n * E.spanMul n ≤ E.spanMul n }.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [propagationNumber_def, hemp, sInf_empty] at h; exact ENat.top_ne_natCast 1 h
  obtain ⟨n, -, hn, hmul⟩ : (1 : ℕ∞) ∈ { m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) = m ∧
      E.spanMul n * E.spanMul n ≤ E.spanMul n } := by
    rw [← h, propagationNumber_def]; exact csInf_mem hne
  have hn1 : n = 1 := by exact_mod_cast hn
  subst hn1; rwa [h2, spanMul_one] at hmul

/-- Propagation number equals `1` iff `E` is closed under multiplication. -/
theorem propagationNumber_eq_one_iff_mul_mem (E : OperatorSubsystem A) :
    E.propagationNumber = 1 ↔ ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E := by
  rw [propagationNumber_eq_one_iff, show E.spanMul 2 = E.carrier * E.carrier by
    rw [show (2 : ℕ) = 1 + 1 from rfl, spanMul_add, spanMul_one], Submodule.mul_le]; rfl

@[simp] theorem propagationNumber_top : (⊤ : OperatorSubsystem A).propagationNumber = 1 :=
  (propagationNumber_eq_one_iff ⊤).mpr le_top

/-- If `E.spanMul 2 = ⊤`, then `E.propagationNumber ≤ 2`. -/
theorem propagationNumber_le_two_of_spanMul_two_eq_top {E : OperatorSubsystem A}
    (h : E.spanMul 2 = ⊤) : E.propagationNumber ≤ 2 :=
  propagationNumber_le_of_mul_le (by norm_num) (h.symm ▸ le_top)

/-- If `E.spanMul 2 = ⊤` and `E.carrier ≠ ⊤`, then `E.propagationNumber = 2`. -/
theorem propagationNumber_eq_two_of_spanMul_two_eq_top_of_ne_top {E : OperatorSubsystem A}
    (h2 : E.spanMul 2 = ⊤) (hne : E.carrier ≠ ⊤) : E.propagationNumber = 2 := by
  have hle : E.propagationNumber ≤ 2 := propagationNumber_le_two_of_spanMul_two_eq_top h2
  have hne1 : E.propagationNumber ≠ 1 := fun h1 ↦
    hne (top_unique (h2 ▸ (propagationNumber_eq_one_iff E).mp h1))
  have hlt : (1 : ℕ∞) < E.propagationNumber := lt_of_le_of_ne E.one_le_propagationNumber hne1.symm
  cases hval : E.propagationNumber with
  | top => rw [hval] at hle; exact absurd hle (by decide)
  | coe n =>
    rw [hval] at hle hlt
    have hn1 : 1 < n := by exact_mod_cast hlt
    have hn2 : n ≤ 2 := by exact_mod_cast hle
    exact_mod_cast (by omega : n = 2)

end Propagation

/-! ### Concrete $2 \times 2$ Witnesses -/

section Witnesses

/-- The $2 \times 2$ Toeplitz operator subsystem inside `CStarMatrix (Fin 2) (Fin 2) ℂ`,
consisting of matrices with equal diagonal entries `M 0 0 = M 1 1`. -/
def toeplitzFinTwo : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  carrier :=
    { carrier := { M : CStarMatrix (Fin 2) (Fin 2) ℂ | M 0 0 = M 1 1 }
      add_mem' := fun {M N} hM hN ↦ by change M 0 0 + N 0 0 = M 1 1 + N 1 1; rw [hM, hN]
      zero_mem' := rfl
      smul_mem' := fun c M hM ↦ by change c * M 0 0 = c * M 1 1; rw [hM] }
  one_mem' := rfl
  star_mem' := fun {M} hM ↦ by change star (M 0 0) = star (M 1 1); rw [hM]

@[simp, grind =] theorem mem_toeplitzFinTwo {M : CStarMatrix (Fin 2) (Fin 2) ℂ} :
    M ∈ toeplitzFinTwo ↔ M 0 0 = M 1 1 := Iff.rfl

/-- `toeplitzFinTwo` is a proper subsystem of `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem toeplitzFinTwo_carrier_ne_top : toeplitzFinTwo.carrier ≠ ⊤ := fun h ↦ by
  have heq : CStarMatrix.stdBasis (0 : Fin 2) 0 0 0 = CStarMatrix.stdBasis (0 : Fin 2) 0 1 1 :=
    (h.symm ▸ trivial : CStarMatrix.stdBasis (0 : Fin 2) 0 ∈ toeplitzFinTwo.carrier)
  simp at heq

/-- The $2$-fold multiplication span of `toeplitzFinTwo` is all of `M_2(ℂ)`. -/
theorem spanMul_two_toeplitzFinTwo : toeplitzFinTwo.spanMul 2 = ⊤ := by
  have h01 : CStarMatrix.stdBasis (0 : Fin 2) 1 ∈ toeplitzFinTwo.spanMul 1 := by
    rw [spanMul_one, mem_carrier, mem_toeplitzFinTwo]; simp
  have h10 : CStarMatrix.stdBasis (1 : Fin 2) 0 ∈ toeplitzFinTwo.spanMul 1 := by
    rw [spanMul_one, mem_carrier, mem_toeplitzFinTwo]; simp
  have h1 := toeplitzFinTwo.one_mem_spanMul 1
  have hbasis : ∀ i j : Fin 2, CStarMatrix.stdBasis i j ∈ toeplitzFinTwo.spanMul 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simpa using mul_mem_spanMul h01 h10
    · simpa using mul_mem_spanMul h1 h01
    · simpa using mul_mem_spanMul h1 h10
    · simpa using mul_mem_spanMul h10 h01
  refine top_unique fun M _ ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis M]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (hbasis i j)

/-- Concrete witness: the $2 \times 2$ Toeplitz subsystem has propagation number `2`. -/
theorem propagationNumber_toeplitzFinTwo : toeplitzFinTwo.propagationNumber = 2 :=
  propagationNumber_eq_two_of_spanMul_two_eq_top_of_ne_top spanMul_two_toeplitzFinTwo
    toeplitzFinTwo_carrier_ne_top

/-- Concrete witness: the $2 \times 2$ Toeplitz subsystem has C⋆-envelope `M_2(ℂ)`. -/
theorem isCStarEnvelope_toeplitzFinTwo.{w} :
    IsCStarEnvelope.{0, 0, w} toeplitzFinTwo toeplitzFinTwo.subtypeToTop :=
  isCStarEnvelope_subtype_cstarMatrix (cstarClosure_eq_top_of_adjoin_eq_top
    (adjoin_eq_top_of_spanMul_eq_top spanMul_two_toeplitzFinTwo))

/-- Concrete witness: the full matrix algebra `⊤` in `M_2(ℂ)` has propagation number `1`. -/
theorem propagationNumber_top_finTwo :
    (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)).propagationNumber = 1 :=
  propagationNumber_top

/-- Negative witness: `ℂ · 1 ↪ M_2(ℂ)` is not a C⋆-extension. -/
theorem not_isCStarExtension_bot_finTwo :
    ¬ IsCStarExtension (ofStarSubalgebra (⊥ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)))
      (ofStarSubalgebra (⊥ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))).subtypeToTop := by
  rw [isCStarExtension_subtypeToTop_iff]; intro htop
  have _ : FiniteDimensional ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 2) (A := ℂ)).toAlgEquiv
      |>.toLinearEquiv.finiteDimensional
  let S : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := ⊥
  have hle : (ofStarSubalgebra S).cstarClosure ≤ S :=
    cstarClosure_minimal (fun _ hx ↦ hx) S.toSubmodule.isClosed_of_finiteDimensional
  have h00 : CStarMatrix.stdBasis (0 : Fin 2) 0 ∈ S := hle (htop.symm ▸ trivial)
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.mp h00
  have h0 : c = 1 := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hc
  have h1 : c = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hc
  exact one_ne_zero (h0.symm.trans h1)

/-- Negative witness: `ℂ · 1 ↪ M_2(ℂ)` fails `IsCStarEnvelope`. -/
theorem not_isCStarEnvelope_bot_finTwo.{w} :
    ¬ IsCStarEnvelope.{0, 0, w}
      (ofStarSubalgebra (⊥ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)))
      (ofStarSubalgebra (⊥ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))).subtypeToTop :=
  fun h ↦ not_isCStarExtension_bot_finTwo h.1

end Witnesses

end OperatorSubsystem
