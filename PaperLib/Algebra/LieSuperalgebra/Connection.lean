module

public import PaperLib.Algebra.LieSuperalgebra.BilinearForm
public import PaperLib.Algebra.Superalgebra.LeftSymmetric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Connections, Graded Representations, Dual Superspaces, and Quasi-Frobenius Connections

Foundational theory of algebraic connections on Lie superalgebras, graded representations, dual and
parity-shifted dual superspaces, dual representations of flat connections, and the canonical
torsion-free flat connection associated with a homogeneous quasi-Frobenius Lie superalgebra,
proved under standard Lean axioms.

## Main declarations

- `LieSuperalgebra.IsConnection`, `LieSuperalgebra.connectionTorsion`,
  `LieSuperalgebra.IsTorsionFree`, `LieSuperalgebra.connectionCurvature`,
  `LieSuperalgebra.IsFlat`, `LieSuperalgebra.IsTorsionFreeFlat`,
  `LieSuperalgebra.isTorsionFreeFlat_iff_isCompatibleLSSA`.
- `LieSuperalgebra.IsGradedLieSuperRep`,
  `LieSuperalgebra.isConnection_and_isFlat_iff_isGradedLieSuperRep`.
- `LieSuperalgebra.dualGrading`, `LieSuperalgebra.instDecompositionDualGrading`,
  `LieSuperalgebra.parityShiftGrading`, `LieSuperalgebra.instDecompositionParityShiftGrading`,
  `LieSuperalgebra.piDualGrading`, `LieSuperalgebra.instDecompositionPiDualGrading`.
- `LieSuperalgebra.dualConnRep`, `LieSuperalgebra.isGradedLieSuperRep_dualConnRep`,
  `LieSuperalgebra.piDualConnRep`, `LieSuperalgebra.isGradedLieSuperRep_piDualConnRep`.
- `LieSuperalgebra.qfConnection`, `LieSuperalgebra.isTorsionFreeFlat_qfConnection`,
  `LieSuperalgebra.isCompatibleLSSA_qfConnection`.
- `LieSuperalgebra.affineConnection`, `LieSuperalgebra.isTorsionFreeFlat_affineConnection`,
  `LieSuperalgebra.qfConnection_affineLieAlgebra_eq`.

## References

* Sofiane Bouarroudj, Ana-Maria Radu, *Lagrangian extensions and left symmetric structures on
  the four-dimensional real Lie superalgebras*, arXiv:2410.01520 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma proj_add_proj_add_one {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] (i : ZMod 2) (x : V) :
    proj 𝒱 i x + proj 𝒱 (i + 1) x = x := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simp
  · rw [zmod2_one_add_one, add_comm]; exact proj_zero_add_proj_one 𝒱 x

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx

/-! ### Connections, torsion, curvature, and compatibility with LSSAs -/

section ConnectionBasics
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- An algebraic connection on a `ZMod 2`-graded module `(L, ℒ)` is an even `R`-bilinear map
`conn : L →ₗ[R] L →ₗ[R] L`. -/
def IsConnection (ℒ : ZMod 2 → Submodule R L) (conn : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsHomogeneousBilinearMap ℒ 0 conn

theorem isConnection_def (ℒ : ZMod 2 → Submodule R L) (conn : L →ₗ[R] L →ₗ[R] L) :
    IsConnection ℒ conn = IsHomogeneousBilinearMap ℒ 0 conn := by rfl

@[simp, grind =] theorem isConnection_iff {ℒ : ZMod 2 → Submodule R L}
    {conn : L →ₗ[R] L →ₗ[R] L} :
    IsConnection ℒ conn ↔ ∀ (i j : ZMod 2) (x y : L), x ∈ ℒ i → y ∈ ℒ j → conn x y ∈ ℒ (i + j) := by
  rw [isConnection_def, isHomogeneousBilinearMap_iff]
  simp only [add_zero]

theorem IsConnection.zero (ℒ : ZMod 2 → Submodule R L) :
    IsConnection ℒ (0 : L →ₗ[R] L →ₗ[R] L) :=
  IsHomogeneousBilinearMap.zero ℒ 0

section ConnectionDot
variable {ℒ : ZMod 2 → Submodule R L} {conn conn₁ conn₂ : L →ₗ[R] L →ₗ[R] L}

theorem IsConnection.apply_mem (hconn : IsConnection ℒ conn) {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) : conn x y ∈ ℒ (i + j) := by
  simpa only [add_zero] using hconn hx hy

theorem IsConnection.add (h₁ : IsConnection ℒ conn₁) (h₂ : IsConnection ℒ conn₂) :
    IsConnection ℒ (conn₁ + conn₂) :=
  IsHomogeneousBilinearMap.add h₁ h₂

theorem IsConnection.neg (hconn : IsConnection ℒ conn) : IsConnection ℒ (-conn) :=
  IsHomogeneousBilinearMap.neg hconn

theorem IsConnection.sub (h₁ : IsConnection ℒ conn₁) (h₂ : IsConnection ℒ conn₂) :
    IsConnection ℒ (conn₁ - conn₂) :=
  IsHomogeneousBilinearMap.sub h₁ h₂

theorem IsConnection.smul (hconn : IsConnection ℒ conn) (r : R) : IsConnection ℒ (r • conn) :=
  IsHomogeneousBilinearMap.smul hconn r

end ConnectionDot

section TorsionCurvature
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The torsion tensor `T(x, y) = conn x y - (-1)^{ij} conn y x - [x, y]` of a bilinear map
`conn` on a Lie superalgebra `(L, ℒ)`. -/
def connectionTorsion (conn : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L :=
  unnormSuperComm ℒ conn - bracket ℒ

theorem connectionTorsion_def (conn : L →ₗ[R] L →ₗ[R] L) :
    connectionTorsion ℒ conn = unnormSuperComm ℒ conn - bracket ℒ := by rfl

theorem connectionTorsion_apply (conn : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    connectionTorsion ℒ conn x y = unnormSuperComm ℒ conn x y - bracket ℒ x y := by rfl

/-- On homogeneous `x ∈ ℒ i` and `y ∈ ℒ j`,
`connectionTorsion ℒ conn x y = conn x y - koszulSign i j • conn y x - bracket ℒ x y`. -/
theorem connectionTorsion_apply_of_mem (conn : L →ₗ[R] L →ₗ[R] L) {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    connectionTorsion ℒ conn x y = conn x y - koszulSign i j • conn y x - bracket ℒ x y := by
  rw [connectionTorsion_apply, unnormSuperComm_apply_of_mem ℒ conn hx hy]

/-- A bilinear map `conn` on `(L, ℒ)` is torsion-free if its torsion vanishes identically. -/
def IsTorsionFree (conn : L →ₗ[R] L →ₗ[R] L) : Prop :=
  connectionTorsion ℒ conn = 0

theorem isTorsionFree_def (conn : L →ₗ[R] L →ₗ[R] L) :
    IsTorsionFree ℒ conn = (connectionTorsion ℒ conn = 0) := by rfl

/-- `conn` is torsion-free if and only if its supercommutator agrees with `bracket ℒ`. -/
theorem isTorsionFree_iff_unnormSuperComm {conn : L →ₗ[R] L →ₗ[R] L} :
    IsTorsionFree ℒ conn ↔ unnormSuperComm ℒ conn = bracket ℒ := by
  rw [isTorsionFree_def, connectionTorsion_def, sub_eq_zero]

@[simp, grind =] theorem isTorsionFree_iff {conn : L →ₗ[R] L →ₗ[R] L} :
    IsTorsionFree ℒ conn ↔
      ∀ (i j : ZMod 2) (x y : L), x ∈ ℒ i → y ∈ ℒ j →
        conn x y - koszulSign i j • conn y x = bracket ℒ x y := by
  rw [isTorsionFree_iff_unnormSuperComm]
  refine ⟨fun h i j x y hx hy ↦ ?_, fun h ↦ bilinearMap_ext_of_mem ℒ fun i j x hx y hy ↦ ?_⟩
  · rw [← unnormSuperComm_apply_of_mem ℒ conn hx hy, h]
  · rw [unnormSuperComm_apply_of_mem ℒ conn hx hy]; exact h i j x y hx hy


/-- The curvature tensor
`R(x, y) z = conn x (conn y z) - (-1)^{ij} conn y (conn x z) - conn [x, y] z`
extended bilinearly in `(x, y)` via homogeneous projections and the parity involution. -/
def connectionCurvature (conn : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R
    (fun x y ↦ (conn x).comp (conn y) -
      ((conn y).comp (conn (proj ℒ 0 x)) + (conn (parityInvolution ℒ y)).comp (conn (proj ℒ 1 x))) -
      conn (bracket ℒ x y))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_sub, smul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_sub, smul_add])

theorem connectionCurvature_def (conn : L →ₗ[R] L →ₗ[R] L) :
    connectionCurvature ℒ conn = LinearMap.mk₂ R
      (fun x y ↦ (conn x).comp (conn y) -
        ((conn y).comp (conn (proj ℒ 0 x)) +
          (conn (parityInvolution ℒ y)).comp (conn (proj ℒ 1 x))) -
        conn (bracket ℒ x y))
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, smul_sub, smul_add])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, smul_sub, smul_add]) := by rfl

theorem connectionCurvature_apply (conn : L →ₗ[R] L →ₗ[R] L) (x y z : L) :
    connectionCurvature ℒ conn x y z =
      conn x (conn y z) -
        (conn y (conn (proj ℒ 0 x) z) + conn (parityInvolution ℒ y) (conn (proj ℒ 1 x) z)) -
        conn (bracket ℒ x y) z := by rfl

/-- On homogeneous `x ∈ ℒ i`, `y ∈ ℒ j`, and arbitrary `z : L`,
`connectionCurvature ℒ conn x y z = conn x (conn y z) - koszulSign i j • conn y (conn x z) -
conn [x, y] z`. -/
theorem connectionCurvature_apply_of_mem (conn : L →ₗ[R] L →ₗ[R] L) {i j : ZMod 2} {x y : L}
    (z : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    connectionCurvature ℒ conn x y z =
      conn x (conn y z) - koszulSign i j • conn y (conn x z) - conn (bracket ℒ x y) z := by
  rw [connectionCurvature_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_one_ne_zero,
      parityInvolution_of_mem_zero ℒ hy]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_one_ne_zero,
      parityInvolution_of_mem_one ℒ hy]

/-- A bilinear map `conn` on `(L, ℒ)` is flat if its curvature tensor vanishes identically. -/
def IsFlat (conn : L →ₗ[R] L →ₗ[R] L) : Prop :=
  connectionCurvature ℒ conn = 0

theorem isFlat_def (conn : L →ₗ[R] L →ₗ[R] L) : IsFlat ℒ conn = (connectionCurvature ℒ conn = 0) :=
  by rfl

@[simp, grind =] theorem isFlat_iff {conn : L →ₗ[R] L →ₗ[R] L} :
    IsFlat ℒ conn ↔
      ∀ (i j : ZMod 2) (x y z : L), x ∈ ℒ i → y ∈ ℒ j →
        conn x (conn y z) - koszulSign i j • conn y (conn x z) = conn (bracket ℒ x y) z := by
  rw [isFlat_def]
  refine ⟨fun h i j x y z hx hy ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun F : L →ₗ[R] L →ₗ[R] L →ₗ[R] L ↦ F x y z) h
    rw [connectionCurvature_apply_of_mem ℒ conn z hx hy, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, sub_eq_zero] at h0
    exact h0
  · refine linearMap_ext_of_mem ℒ fun i x hx ↦ linearMap_ext_of_mem ℒ fun j y hy ↦
      LinearMap.ext fun z ↦ ?_
    rw [connectionCurvature_apply_of_mem ℒ conn z hx hy, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, sub_eq_zero]
    exact h i j x y z hx hy

/-- A torsion-free flat connection on a Lie superalgebra `(L, ℒ)`. -/
def IsTorsionFreeFlat (conn : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsConnection ℒ conn ∧ IsTorsionFree ℒ conn ∧ IsFlat ℒ conn

theorem isTorsionFreeFlat_def (conn : L →ₗ[R] L →ₗ[R] L) :
    IsTorsionFreeFlat ℒ conn = (IsConnection ℒ conn ∧ IsTorsionFree ℒ conn ∧ IsFlat ℒ conn) :=
  by rfl

@[simp, grind =] theorem isTorsionFreeFlat_iff {conn : L →ₗ[R] L →ₗ[R] L} :
    IsTorsionFreeFlat ℒ conn ↔ IsConnection ℒ conn ∧ IsTorsionFree ℒ conn ∧ IsFlat ℒ conn := by rfl

/-- A bilinear map `conn` on a Lie superalgebra `(L, ℒ)` is a torsion-free flat connection if and
only if it defines a compatible left-symmetric superalgebra (LSSA) structure on `(L, ℒ)`. -/
theorem isTorsionFreeFlat_iff_isCompatibleLSSA {conn : L →ₗ[R] L →ₗ[R] L} :
    IsTorsionFreeFlat ℒ conn ↔ IsCompatibleLSSA ℒ conn := by
  rw [isTorsionFreeFlat_iff, isCompatibleLSSA_iff, isLeftSymmetricSuper_iff_leftMul_comm,
    isTorsionFree_iff_unnormSuperComm, isConnection_def, isFlat_iff]
  constructor
  · rintro ⟨hconn, hcomm, hflat⟩
    refine ⟨⟨hconn, fun i j x y z hx hy ↦ ?_⟩, hcomm⟩
    rw [hcomm]; exact (hflat i j x y z hx hy).symm
  · rintro ⟨⟨hconn, hrep⟩, hcomm⟩
    refine ⟨hconn, hcomm, fun i j x y z hx hy ↦ ?_⟩
    rw [← hcomm]; exact (hrep i j x y z hx hy).symm

end TorsionCurvature

section TorsionCurvatureDot
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

theorem IsTorsionFree.unnormSuperComm_eq_bracket {conn : L →ₗ[R] L →ₗ[R] L}
    (h : IsTorsionFree ℒ conn) : unnormSuperComm ℒ conn = bracket ℒ :=
  (isTorsionFree_iff_unnormSuperComm ℒ).mp h

theorem IsFlat.apply_bracket {conn : L →ₗ[R] L →ₗ[R] L} (h : IsFlat ℒ conn) {i j : ZMod 2}
    {x y : L} (z : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    conn (bracket ℒ x y) z = conn x (conn y z) - koszulSign i j • conn y (conn x z) :=
  ((isFlat_iff ℒ).mp h i j x y z hx hy).symm

theorem IsTorsionFreeFlat.isConnection {conn : L →ₗ[R] L →ₗ[R] L}
    (h : IsTorsionFreeFlat ℒ conn) : IsConnection ℒ conn := h.1

theorem IsTorsionFreeFlat.isTorsionFree {conn : L →ₗ[R] L →ₗ[R] L}
    (h : IsTorsionFreeFlat ℒ conn) : IsTorsionFree ℒ conn := h.2.1

theorem IsTorsionFreeFlat.isFlat {conn : L →ₗ[R] L →ₗ[R] L}
    (h : IsTorsionFreeFlat ℒ conn) : IsFlat ℒ conn := h.2.2

theorem IsTorsionFreeFlat.isCompatibleLSSA {conn : L →ₗ[R] L →ₗ[R] L}
    (h : IsTorsionFreeFlat ℒ conn) : IsCompatibleLSSA ℒ conn :=
  (isTorsionFreeFlat_iff_isCompatibleLSSA ℒ).mp h

theorem IsCompatibleLSSA.isTorsionFreeFlat {conn : L →ₗ[R] L →ₗ[R] L}
    (h : IsCompatibleLSSA ℒ conn) : IsTorsionFreeFlat ℒ conn :=
  (isTorsionFreeFlat_iff_isCompatibleLSSA ℒ).mpr h

end TorsionCurvatureDot
end ConnectionBasics

/-! ### Graded representations of Lie superalgebras -/

section GradedRep
variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable (𝒱 : ZMod 2 → Submodule R V)

/-- A graded representation of a Lie superalgebra `(L, ℒ)` on a superspace `(V, 𝒱)` is an
`R`-linear map `ρ : L →ₗ[R] Module.End R V` preserving parity (`ρ(ℒ i)(𝒱 j) ⊆ 𝒱 (i + j)`) and
satisfying `ρ([x, y]) v = ρ(x)(ρ(y) v) - (-1)^{ij} ρ(y)(ρ(x) v)` on homogeneous `x ∈ ℒ i`,
`y ∈ ℒ j`. -/
def IsGradedLieSuperRep (ρ : L →ₗ[R] Module.End R V) : Prop :=
  (∀ ⦃i j : ZMod 2⦄ ⦃x : L⦄ ⦃v : V⦄, x ∈ ℒ i → v ∈ 𝒱 j → ρ x v ∈ 𝒱 (i + j)) ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (v : V), x ∈ ℒ i → y ∈ ℒ j →
      ρ (bracket ℒ x y) v = ρ x (ρ y v) - koszulSign i j • ρ y (ρ x v))

theorem isGradedLieSuperRep_def (ρ : L →ₗ[R] Module.End R V) :
    IsGradedLieSuperRep ℒ 𝒱 ρ =
      ((∀ ⦃i j : ZMod 2⦄ ⦃x : L⦄ ⦃v : V⦄, x ∈ ℒ i → v ∈ 𝒱 j → ρ x v ∈ 𝒱 (i + j)) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (v : V), x ∈ ℒ i → y ∈ ℒ j →
          ρ (bracket ℒ x y) v = ρ x (ρ y v) - koszulSign i j • ρ y (ρ x v))) := by rfl

@[simp, grind =] theorem isGradedLieSuperRep_iff {ρ : L →ₗ[R] Module.End R V} :
    IsGradedLieSuperRep ℒ 𝒱 ρ ↔
      (∀ (i j : ZMod 2) (x : L) (v : V), x ∈ ℒ i → v ∈ 𝒱 j → ρ x v ∈ 𝒱 (i + j)) ∧
        (∀ (i j : ZMod 2) (x y : L) (v : V), x ∈ ℒ i → y ∈ ℒ j →
          ρ (bracket ℒ x y) v = ρ x (ρ y v) - koszulSign i j • ρ y (ρ x v)) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ _ _ _ hx hv ↦ h1 hx hv, fun _ _ _ _ v hx hy ↦ h2 v hx hy⟩,
   fun ⟨h1, h2⟩ ↦ ⟨fun _ _ _ _ hx hv ↦ h1 _ _ _ _ hx hv, fun _ _ _ _ v hx hy ↦ h2 _ _ _ _ v hx hy⟩⟩

theorem isGradedLieSuperRep_zero : IsGradedLieSuperRep ℒ 𝒱 (0 : L →ₗ[R] Module.End R V) :=
  ⟨fun _ _ _ _ _ _ ↦ zero_mem _, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- A bilinear map `conn : L →ₗ[R] L →ₗ[R] L` is a flat connection on `(L, ℒ)` if and only if
`x ↦ conn x` is a graded Lie superalgebra representation of `(L, ℒ)` on itself. -/
theorem isConnection_and_isFlat_iff_isGradedLieSuperRep {conn : L →ₗ[R] L →ₗ[R] L} :
    (IsConnection ℒ conn ∧ IsFlat ℒ conn) ↔ IsGradedLieSuperRep ℒ ℒ conn := by
  rw [isConnection_iff, isFlat_iff, isGradedLieSuperRep_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j x y z hx hy ↦ (h2 i j x y z hx hy).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j x y z hx hy ↦ (h2 i j x y z hx hy).symm⟩⟩

end GradedRep

section GradedRepDot
variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {𝒱 : ZMod 2 → Submodule R V}

theorem IsGradedLieSuperRep.apply_mem {ρ : L →ₗ[R] Module.End R V}
    (hρ : IsGradedLieSuperRep ℒ 𝒱 ρ) {i j : ZMod 2} {x : L} {v : V} (hx : x ∈ ℒ i) (hv : v ∈ 𝒱 j) :
    ρ x v ∈ 𝒱 (i + j) :=
  hρ.1 hx hv

theorem IsGradedLieSuperRep.apply_bracket {ρ : L →ₗ[R] Module.End R V}
    (hρ : IsGradedLieSuperRep ℒ 𝒱 ρ) {i j : ZMod 2} {x y : L} (v : V) (hx : x ∈ ℒ i)
    (hy : y ∈ ℒ j) :
    ρ (bracket ℒ x y) v = ρ x (ρ y v) - koszulSign i j • ρ y (ρ x v) :=
  hρ.2 v hx hy

end GradedRepDot

/-! ### Dual superspace grading and parity shift -/

section DualAndShift
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The dual `ZMod 2`-grading on `Module.Dual R V`: `ξ ∈ dualGrading 𝒱 p` iff `ξ` vanishes on
`𝒱 i` for `i ≠ p`. -/
def dualGrading (𝒱 : ZMod 2 → Submodule R V) (p : ZMod 2) : Submodule R (Module.Dual R V) where
  carrier := {ξ : Module.Dual R V | IsHomogeneousDual 𝒱 p ξ}
  zero_mem' := IsHomogeneousDual.zero 𝒱 p
  add_mem' h₁ h₂ := IsHomogeneousDual.add h₁ h₂
  smul_mem' r _ h := IsHomogeneousDual.smul h r

theorem dualGrading_def (𝒱 : ZMod 2 → Submodule R V) (p : ZMod 2) :
    (dualGrading 𝒱 p : Set (Module.Dual R V)) = {ξ : Module.Dual R V | IsHomogeneousDual 𝒱 p ξ} :=
  by rfl

@[simp, grind =] theorem mem_dualGrading_iff {𝒱 : ZMod 2 → Submodule R V} {p : ZMod 2}
    {ξ : Module.Dual R V} : ξ ∈ dualGrading 𝒱 p ↔ IsHomogeneousDual 𝒱 p ξ := by rfl

private lemma comp_proj_mem_dualGrading (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (i : ZMod 2) (ξ : Module.Dual R V) : ξ.comp (proj 𝒱 i) ∈ dualGrading 𝒱 i :=
  mem_dualGrading_iff.mpr <| isHomogeneousDual_iff.mpr fun _ _ hx hne ↦ by
    rw [LinearMap.comp_apply, proj_of_mem_ne 𝒱 hx hne, map_zero]

/-- Over any commutative ring `R`, `Module.Dual R V` decomposes internally along `dualGrading 𝒱`
via composition with the homogeneous projections `proj 𝒱 i`. -/
instance instDecompositionDualGrading (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] :
    DirectSum.Decomposition (dualGrading 𝒱) :=
  let p (i : ZMod 2) : Module.Dual R V →ₗ[R] ↥(dualGrading 𝒱 i) :=
    { toFun := fun ξ ↦ ⟨ξ.comp (proj 𝒱 i),
        mem_dualGrading_iff.mpr <| isHomogeneousDual_iff.mpr fun _ _ hx hne ↦ by
          rw [LinearMap.comp_apply, proj_of_mem_ne 𝒱 hx hne, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
  DirectSum.Decomposition.ofLinearMap (dualGrading 𝒱)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(dualGrading 𝒱 i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(dualGrading 𝒱 i)) 1).comp (p 1))
    (LinearMap.ext fun ξ ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, p, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← map_add, proj_zero_add_proj_one 𝒱 x])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun ξ ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hξ : IsHomogeneousDual 𝒱 i ξ.val := mem_dualGrading_iff.mp ξ.property
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hp0 : p 0 ξ.val = ξ := Subtype.ext (LinearMap.ext fun x ↦ hξ.apply_proj_eq x)
        have hp1 : p 1 ξ.val = 0 := Subtype.ext (LinearMap.ext fun x ↦
          hξ.apply_eq_zero (proj_mem 𝒱 1 x) zmod2_one_ne_zero)
        rw [hp0, hp1, map_zero, add_zero]
      · have hp0 : p 0 ξ.val = 0 := Subtype.ext (LinearMap.ext fun x ↦
          hξ.apply_eq_zero (proj_mem 𝒱 0 x) zmod2_zero_ne_one)
        have hp1 : p 1 ξ.val = ξ := Subtype.ext (LinearMap.ext fun x ↦ hξ.apply_proj_eq x)
        rw [hp0, hp1, map_zero, zero_add])

/-- The homogeneous projection on `dualGrading 𝒱` acts by precomposition with `proj 𝒱 i`. -/
@[simp, grind =] theorem proj_dualGrading_apply (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] (i : ZMod 2) (ξ : Module.Dual R V) (x : V) :
    proj (dualGrading 𝒱) i ξ x = ξ (proj 𝒱 i x) := by
  have hmem0 : ξ.comp (proj 𝒱 0) ∈ dualGrading 𝒱 0 := comp_proj_mem_dualGrading 𝒱 0 ξ
  have hmem1 : ξ.comp (proj 𝒱 1) ∈ dualGrading 𝒱 1 := comp_proj_mem_dualGrading 𝒱 1 ξ
  have hsum : ξ = ξ.comp (proj 𝒱 0) + ξ.comp (proj 𝒱 1) := LinearMap.ext fun y ↦ by
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add,
      proj_zero_add_proj_one 𝒱 y]
  conv_lhs => rw [hsum, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same (dualGrading 𝒱) hmem0,
      proj_of_mem_ne (dualGrading 𝒱) hmem1 zmod2_one_ne_zero, add_zero, LinearMap.comp_apply]
  · rw [proj_of_mem_ne (dualGrading 𝒱) hmem0 zmod2_zero_ne_one,
      proj_of_mem_same (dualGrading 𝒱) hmem1, zero_add, LinearMap.comp_apply]

/-- The parity involution on `dualGrading 𝒱` acts by precomposition with `parityInvolution 𝒱`. -/
theorem parityInvolution_dualGrading_apply (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] (ξ : Module.Dual R V) (x : V) :
    parityInvolution (dualGrading 𝒱) ξ x = ξ (parityInvolution 𝒱 x) := by
  rw [parityInvolution_apply, parityInvolution_apply, LinearMap.sub_apply,
    proj_dualGrading_apply, proj_dualGrading_apply, map_sub]

/-- The parity-shifted grading `Π(V)` on `V`, defined by `(Π V)_i = V_{i + 1}`. -/
def parityShiftGrading (𝒱 : ZMod 2 → Submodule R V) (i : ZMod 2) : Submodule R V :=
  𝒱 (i + 1)

theorem parityShiftGrading_def (𝒱 : ZMod 2 → Submodule R V) (i : ZMod 2) :
    parityShiftGrading 𝒱 i = 𝒱 (i + 1) := by rfl

@[simp, grind =] theorem mem_parityShiftGrading_iff {𝒱 : ZMod 2 → Submodule R V} {i : ZMod 2}
    {x : V} : x ∈ parityShiftGrading 𝒱 i ↔ x ∈ 𝒱 (i + 1) := by rfl

/-- The parity-shifted grading inherits a canonical `DirectSum.Decomposition`. -/
instance instDecompositionParityShiftGrading (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] : DirectSum.Decomposition (parityShiftGrading 𝒱) :=
  let p (i : ZMod 2) : V →ₗ[R] ↥(parityShiftGrading 𝒱 i) :=
    (proj 𝒱 (i + 1)).codRestrict (parityShiftGrading 𝒱 i) fun x ↦
      mem_parityShiftGrading_iff.mpr (proj_mem 𝒱 (i + 1) x)
  DirectSum.Decomposition.ofLinearMap (parityShiftGrading 𝒱)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(parityShiftGrading 𝒱 i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(parityShiftGrading 𝒱 i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, p, LinearMap.codRestrict_apply, zero_add, zmod2_one_add_one]
      rw [add_comm]; exact proj_zero_add_proj_one 𝒱 x)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hx : (x : V) ∈ 𝒱 1 := by
          simpa only [zero_add] using mem_parityShiftGrading_iff.mp x.property
        have hp0 : p 0 x.val = x := Subtype.ext (by
          simpa only [p, LinearMap.codRestrict_apply, zero_add] using proj_of_mem_same 𝒱 hx)
        have hp1 : p 1 x.val = 0 := Subtype.ext (by
          simpa only [p, LinearMap.codRestrict_apply, zmod2_one_add_one, Submodule.coe_zero] using
            proj_of_mem_ne 𝒱 hx zmod2_one_ne_zero)
        rw [hp0, hp1, map_zero, add_zero]
      · have hx : (x : V) ∈ 𝒱 0 := by
          simpa only [zmod2_one_add_one] using mem_parityShiftGrading_iff.mp x.property
        have hp0 : p 0 x.val = 0 := Subtype.ext (by
          simpa only [p, LinearMap.codRestrict_apply, zero_add, Submodule.coe_zero] using
            proj_of_mem_ne 𝒱 hx zmod2_zero_ne_one)
        have hp1 : p 1 x.val = x := Subtype.ext (by
          simpa only [p, LinearMap.codRestrict_apply, zmod2_one_add_one] using
            proj_of_mem_same 𝒱 hx)
        rw [hp0, hp1, map_zero, zero_add])

/-- The homogeneous projection on `parityShiftGrading 𝒱` at parity `i` equals `proj 𝒱 (i + 1)`. -/
@[simp, grind =] theorem proj_parityShiftGrading_apply (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] (i : ZMod 2) (x : V) :
    proj (parityShiftGrading 𝒱) i x = proj 𝒱 (i + 1) x := by
  have hsum : x = proj 𝒱 (i + 1) x + proj 𝒱 i x := by
    rw [add_comm]; exact (proj_add_proj_add_one 𝒱 i x).symm
  have h1 : proj 𝒱 (i + 1) x ∈ parityShiftGrading 𝒱 i :=
    mem_parityShiftGrading_iff.mpr (proj_mem 𝒱 (i + 1) x)
  have h2 : proj 𝒱 i x ∈ parityShiftGrading 𝒱 (i + 1) := by
    rw [mem_parityShiftGrading_iff, add_assoc, zmod2_one_add_one, add_zero]
    exact proj_mem 𝒱 i x
  conv_lhs => rw [hsum, map_add]
  rw [proj_of_mem_same (parityShiftGrading 𝒱) h1,
    proj_of_mem_ne (parityShiftGrading 𝒱) h2 (zmod2_ne_add_one i).symm, add_zero]

/-- The parity involution on `parityShiftGrading 𝒱` is the negative of `parityInvolution 𝒱`. -/
theorem parityInvolution_parityShiftGrading_apply (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] (x : V) :
    parityInvolution (parityShiftGrading 𝒱) x = -parityInvolution 𝒱 x := by
  rw [parityInvolution_apply, parityInvolution_apply, proj_parityShiftGrading_apply,
    proj_parityShiftGrading_apply, zero_add, zmod2_one_add_one, neg_sub]

/-- The parity-shifted dual grading `Π(V*)` on `Module.Dual R V`. -/
def piDualGrading (𝒱 : ZMod 2 → Submodule R V) (i : ZMod 2) : Submodule R (Module.Dual R V) :=
  parityShiftGrading (dualGrading 𝒱) i

theorem piDualGrading_def (𝒱 : ZMod 2 → Submodule R V) (i : ZMod 2) :
    piDualGrading 𝒱 i = parityShiftGrading (dualGrading 𝒱) i := by rfl

@[simp, grind =] theorem mem_piDualGrading_iff {𝒱 : ZMod 2 → Submodule R V} {i : ZMod 2}
    {ξ : Module.Dual R V} : ξ ∈ piDualGrading 𝒱 i ↔ IsHomogeneousDual 𝒱 (i + 1) ξ := by rfl

instance instDecompositionPiDualGrading (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] : DirectSum.Decomposition (piDualGrading 𝒱) :=
  let p (i : ZMod 2) : Module.Dual R V →ₗ[R] ↥(piDualGrading 𝒱 i) :=
    { toFun := fun ξ ↦ ⟨ξ.comp (proj 𝒱 (i + 1)),
        mem_piDualGrading_iff.mpr <| isHomogeneousDual_iff.mpr fun _ _ hx hne ↦ by
          rw [LinearMap.comp_apply, proj_of_mem_ne 𝒱 hx hne, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
  DirectSum.Decomposition.ofLinearMap (piDualGrading 𝒱)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(piDualGrading 𝒱 i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(piDualGrading 𝒱 i)) 1).comp (p 1))
    (LinearMap.ext fun ξ ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, p, LinearMap.coe_mk, AddHom.coe_mk, zero_add, zmod2_one_add_one]
      rw [← map_add, add_comm, proj_zero_add_proj_one 𝒱 x])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun ξ ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hξ : IsHomogeneousDual 𝒱 (i + 1) ξ.val := mem_piDualGrading_iff.mp ξ.property
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [zero_add] at hξ
        have hp0 : p 0 ξ.val = ξ := Subtype.ext (LinearMap.ext fun x ↦ by
          simpa only [p, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, zero_add] using
            hξ.apply_proj_eq x)
        have hp1 : p 1 ξ.val = 0 := Subtype.ext (LinearMap.ext fun x ↦ by
          simpa only [p, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            zmod2_one_add_one, Submodule.coe_zero, LinearMap.zero_apply] using
            hξ.apply_eq_zero (proj_mem 𝒱 0 x) zmod2_zero_ne_one)
        rw [hp0, hp1, map_zero, add_zero]
      · rw [zmod2_one_add_one] at hξ
        have hp0 : p 0 ξ.val = 0 := Subtype.ext (LinearMap.ext fun x ↦ by
          simpa only [p, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, zero_add,
            Submodule.coe_zero, LinearMap.zero_apply] using
            hξ.apply_eq_zero (proj_mem 𝒱 1 x) zmod2_one_ne_zero)
        have hp1 : p 1 ξ.val = ξ := Subtype.ext (LinearMap.ext fun x ↦ by
          simpa only [p, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            zmod2_one_add_one] using hξ.apply_proj_eq x)
        rw [hp0, hp1, map_zero, zero_add])

@[simp, grind =] theorem proj_piDualGrading_apply (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] (i : ZMod 2) (ξ : Module.Dual R V) (x : V) :
    proj (piDualGrading 𝒱) i ξ x = ξ (proj 𝒱 (i + 1) x) := by
  have hmem0 : ξ.comp (proj 𝒱 1) ∈ piDualGrading 𝒱 0 := by
    rw [mem_piDualGrading_iff, zero_add]
    exact mem_dualGrading_iff.mp (comp_proj_mem_dualGrading 𝒱 1 ξ)
  have hmem1 : ξ.comp (proj 𝒱 0) ∈ piDualGrading 𝒱 1 := by
    rw [mem_piDualGrading_iff, zmod2_one_add_one]
    exact mem_dualGrading_iff.mp (comp_proj_mem_dualGrading 𝒱 0 ξ)
  have hsum : ξ = ξ.comp (proj 𝒱 1) + ξ.comp (proj 𝒱 0) := LinearMap.ext fun y ↦ by
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, add_comm,
      proj_zero_add_proj_one 𝒱 y]
  conv_lhs => rw [hsum, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same (piDualGrading 𝒱) hmem0,
      proj_of_mem_ne (piDualGrading 𝒱) hmem1 zmod2_one_ne_zero, add_zero, zero_add,
      LinearMap.comp_apply]
  · rw [proj_of_mem_ne (piDualGrading 𝒱) hmem0 zmod2_zero_ne_one,
      proj_of_mem_same (piDualGrading 𝒱) hmem1, zero_add, zmod2_one_add_one, LinearMap.comp_apply]

theorem parityInvolution_piDualGrading_apply (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] (ξ : Module.Dual R V) (x : V) :
    parityInvolution (piDualGrading 𝒱) ξ x = -parityInvolution (dualGrading 𝒱) ξ x := by
  rw [parityInvolution_apply, parityInvolution_apply, LinearMap.sub_apply, LinearMap.sub_apply,
    proj_piDualGrading_apply, proj_piDualGrading_apply, proj_dualGrading_apply,
    proj_dualGrading_apply, zero_add, zmod2_one_add_one, neg_sub]

end DualAndShift

/-! ### Dual and parity-shifted dual representations of a flat connection -/

section DualConnRep
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
variable (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]

/-- The dual representation `ρ : H →ₗ[R] End_R(H*)` associated with a connection `conn`, satisfying
`dualConnRep ℋ conn u ξ v = -(koszulSign i j • ξ (conn u v))` for `u ∈ ℋ i` and
`ξ ∈ dualGrading ℋ j`. -/
def dualConnRep (conn : H →ₗ[R] H →ₗ[R] H) : H →ₗ[R] Module.End R (Module.Dual R H) :=
  LinearMap.mk₂ R
    (fun u ξ ↦
      -(ξ.comp (conn (proj ℋ 0 u)) +
        (parityInvolution (dualGrading ℋ) ξ).comp (conn (proj ℋ 1 u))))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_neg, smul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_neg, smul_add])

theorem dualConnRep_def (conn : H →ₗ[R] H →ₗ[R] H) :
    dualConnRep ℋ conn = LinearMap.mk₂ R
      (fun u ξ ↦
        -(ξ.comp (conn (proj ℋ 0 u)) +
          (parityInvolution (dualGrading ℋ) ξ).comp (conn (proj ℋ 1 u))))
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
          LinearMap.comp_apply, smul_neg, smul_add])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
          LinearMap.comp_apply, smul_neg, smul_add]) := by rfl

theorem dualConnRep_apply (conn : H →ₗ[R] H →ₗ[R] H) (u : H) (ξ : Module.Dual R H) (v : H) :
    dualConnRep ℋ conn u ξ v =
      -(ξ (conn (proj ℋ 0 u) v) + parityInvolution (dualGrading ℋ) ξ (conn (proj ℋ 1 u) v)) :=
  by rfl

/-- On homogeneous `u ∈ ℋ i` and `ξ ∈ dualGrading ℋ j`,
`dualConnRep ℋ conn u ξ v = -(koszulSign i j • ξ (conn u v))`. -/
theorem dualConnRep_apply_of_mem (conn : H →ₗ[R] H →ₗ[R] H) {i j : ZMod 2} {u : H}
    {ξ : Module.Dual R H} (v : H) (hu : u ∈ ℋ i) (hξ : ξ ∈ dualGrading ℋ j) :
    dualConnRep ℋ conn u ξ v = -(koszulSign i j • ξ (conn u v)) := by
  rw [dualConnRep_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_one_ne_zero,
      parityInvolution_of_mem_zero (dualGrading ℋ) hξ]
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_one_ne_zero,
      parityInvolution_of_mem_one (dualGrading ℋ) hξ]

/-- The parity-shifted dual representation `χ : H →ₗ[R] End_R(Π(H*))` associated with a connection
`conn`, satisfying `piDualConnRep ℋ conn u ξ v = -(koszulSign i j • ξ (conn u v))` for `u ∈ ℋ i`
and `ξ ∈ piDualGrading ℋ j`, and `piDualConnRep ℋ conn u = (-1)^i • dualConnRep ℋ conn u` for
`u ∈ ℋ i`. -/
def piDualConnRep (conn : H →ₗ[R] H →ₗ[R] H) : H →ₗ[R] Module.End R (Module.Dual R H) :=
  LinearMap.mk₂ R
    (fun u ξ ↦
      -(ξ.comp (conn (proj ℋ 0 u)) +
        (parityInvolution (piDualGrading ℋ) ξ).comp (conn (proj ℋ 1 u))))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_neg, smul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_neg, smul_add])

theorem piDualConnRep_def (conn : H →ₗ[R] H →ₗ[R] H) :
    piDualConnRep ℋ conn = LinearMap.mk₂ R
      (fun u ξ ↦
        -(ξ.comp (conn (proj ℋ 0 u)) +
          (parityInvolution (piDualGrading ℋ) ξ).comp (conn (proj ℋ 1 u))))
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
          LinearMap.comp_apply, smul_neg, smul_add])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
          LinearMap.comp_apply, smul_neg, smul_add]) := by rfl

theorem piDualConnRep_apply (conn : H →ₗ[R] H →ₗ[R] H) (u : H) (ξ : Module.Dual R H) (v : H) :
    piDualConnRep ℋ conn u ξ v =
      -(ξ (conn (proj ℋ 0 u) v) + parityInvolution (piDualGrading ℋ) ξ (conn (proj ℋ 1 u) v)) :=
  by rfl

/-- On homogeneous `u ∈ ℋ i` and `ξ ∈ piDualGrading ℋ j`,
`piDualConnRep ℋ conn u ξ v = -(koszulSign i j • ξ (conn u v))`. -/
theorem piDualConnRep_apply_of_mem (conn : H →ₗ[R] H →ₗ[R] H) {i j : ZMod 2} {u : H}
    {ξ : Module.Dual R H} (v : H) (hu : u ∈ ℋ i) (hξ : ξ ∈ piDualGrading ℋ j) :
    piDualConnRep ℋ conn u ξ v = -(koszulSign i j • ξ (conn u v)) := by
  rw [piDualConnRep_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_one_ne_zero,
      parityInvolution_of_mem_zero (piDualGrading ℋ) hξ]
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_one_ne_zero,
      parityInvolution_of_mem_one (piDualGrading ℋ) hξ]

/-- On homogeneous `u ∈ ℋ i`, `piDualConnRep ℋ conn u` twists `dualConnRep ℋ conn u` by `(-1)^i`. -/
theorem piDualConnRep_apply_of_mem_left (conn : H →ₗ[R] H →ₗ[R] H) {i : ZMod 2} {u : H}
    (hu : u ∈ ℋ i) (ξ : Module.Dual R H) :
    piDualConnRep ℋ conn u ξ = koszulSign i 1 • dualConnRep ℋ conn u ξ := by
  ext v
  rw [piDualConnRep_apply, units_smul_linearMap_apply, dualConnRep_apply,
    parityInvolution_piDualGrading_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℋ hu, proj_of_mem_ne ℋ hu zmod2_one_ne_zero]

section DualConnRepTheorem
variable [LieSuperalgebra R ℋ]

/-- If `conn` is a flat connection on `(H, ℋ)`, then `dualConnRep ℋ conn` is a graded Lie
superalgebra representation on `(Module.Dual R H, dualGrading ℋ)`. -/
theorem isGradedLieSuperRep_dualConnRep {conn : H →ₗ[R] H →ₗ[R] H} (hconn : IsConnection ℋ conn)
    (hflat : IsFlat ℋ conn) : IsGradedLieSuperRep ℋ (dualGrading ℋ) (dualConnRep ℋ conn) := by
  have hmem : ∀ ⦃i j : ZMod 2⦄ ⦃u : H⦄ ⦃ξ : Module.Dual R H⦄,
      u ∈ ℋ i → ξ ∈ dualGrading ℋ j → dualConnRep ℋ conn u ξ ∈ dualGrading ℋ (i + j) := by
    intro i j u ξ hu hξ
    refine mem_dualGrading_iff.mpr <| isHomogeneousDual_iff.mpr fun k v hv hne ↦ ?_
    rw [dualConnRep_apply_of_mem ℋ conn v hu hξ]
    have hne' : i + k ≠ j := fun h ↦ hne (by
      calc k = (i + i) + k := by
            rcases eq_zero_or_eq_one i with rfl | rfl <;> simp [zmod2_one_add_one]
        _ = i + (i + k) := add_assoc i i k
        _ = i + j := by rw [h])
    rw [(mem_dualGrading_iff.mp hξ).apply_eq_zero (hconn.apply_mem hu hv) hne', smul_zero, neg_zero]
  refine ⟨hmem, fun i j u w ξ hu hw ↦ ?_⟩
  have hhom : ∀ {k : ZMod 2} {η : Module.Dual R H}, η ∈ dualGrading ℋ k →
      dualConnRep ℋ conn (bracket ℋ u w) η =
        dualConnRep ℋ conn u (dualConnRep ℋ conn w η) -
          koszulSign i j • dualConnRep ℋ conn w (dualConnRep ℋ conn u η) := by
    intro k η hη
    ext v
    rw [LinearMap.sub_apply, units_smul_linearMap_apply,
      dualConnRep_apply_of_mem ℋ conn v (bracket_mem_grading hu hw) hη,
      dualConnRep_apply_of_mem ℋ conn v hu (hmem hw hη),
      dualConnRep_apply_of_mem ℋ conn (conn u v) hw hη,
      dualConnRep_apply_of_mem ℋ conn v hw (hmem hu hη),
      dualConnRep_apply_of_mem ℋ conn (conn w v) hu hη,
      hflat.apply_bracket v hu hw, map_sub, map_units_smul]
    simp only [smul_neg, neg_neg, smul_sub, smul_smul, koszulSign_add_left, koszulSign_add_right]
    have h1 : koszulSign i j * koszulSign i k * koszulSign j k =
        koszulSign i k * koszulSign j k * koszulSign i j := by ac_rfl
    have h2 : koszulSign i j * (koszulSign j i * koszulSign j k * koszulSign i k) =
        koszulSign i k * koszulSign j k := by
      rw [koszulSign_comm j i, ← mul_assoc, ← mul_assoc, koszulSign_mul_self, one_mul, mul_comm]
    rw [h1, h2]
    abel
  rw [← proj_zero_add_proj_one (dualGrading ℋ) ξ]
  simp only [map_add, smul_add, hhom (proj_mem (dualGrading ℋ) 0 ξ),
    hhom (proj_mem (dualGrading ℋ) 1 ξ)]
  abel

/-- If `conn` is a flat connection on `(H, ℋ)`, then `piDualConnRep ℋ conn` is a graded Lie
superalgebra representation on `(Module.Dual R H, piDualGrading ℋ)`. -/
theorem isGradedLieSuperRep_piDualConnRep {conn : H →ₗ[R] H →ₗ[R] H} (hconn : IsConnection ℋ conn)
    (hflat : IsFlat ℋ conn) : IsGradedLieSuperRep ℋ (piDualGrading ℋ) (piDualConnRep ℋ conn) := by
  have hdual := isGradedLieSuperRep_dualConnRep ℋ hconn hflat
  refine ⟨fun i j u ξ hu hξ ↦ ?_, fun i j u w ξ hu hw ↦ ?_⟩
  · rw [piDualConnRep_apply_of_mem_left ℋ conn hu ξ]
    have hd : dualConnRep ℋ conn u ξ ∈ dualGrading ℋ (i + (j + 1)) :=
      hdual.apply_mem hu (mem_dualGrading_iff.mpr (mem_piDualGrading_iff.mp hξ))
    rw [← add_assoc] at hd
    exact units_smul_mem _ (mem_piDualGrading_iff.mpr (mem_dualGrading_iff.mp hd))
  · rw [piDualConnRep_apply_of_mem_left ℋ conn (bracket_mem_grading hu hw) ξ,
      piDualConnRep_apply_of_mem_left ℋ conn hw ξ,
      piDualConnRep_apply_of_mem_left ℋ conn hu (koszulSign j 1 • dualConnRep ℋ conn w ξ),
      piDualConnRep_apply_of_mem_left ℋ conn hu ξ,
      piDualConnRep_apply_of_mem_left ℋ conn hw (koszulSign i 1 • dualConnRep ℋ conn u ξ),
      map_units_smul, map_units_smul, smul_smul, smul_smul, smul_smul,
      hdual.apply_bracket ξ hu hw, smul_sub, smul_smul, koszulSign_add_left]
    have hc : koszulSign i 1 * koszulSign j 1 * koszulSign i j =
        koszulSign i j * koszulSign j 1 * koszulSign i 1 := by ac_rfl
    rw [hc]

end DualConnRepTheorem
end DualConnRep

/-! ### Canonical torsion-free flat connection of a quasi-Frobenius Lie superalgebra -/

section QFConnection
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

private def qfConnDual (ω : LinearMap.BilinForm K L) : L →ₗ[K] L →ₗ[K] Module.Dual K L :=
  LinearMap.mk₂ K
    (fun x y ↦ -(LinearMap.comp (ω y) (bracket ℒ (proj ℒ 0 x)) +
      LinearMap.comp (ω (parityInvolution ℒ y)) (bracket ℒ (proj ℒ 1 x))))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_neg, smul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.comp_apply, smul_neg, smul_add])

private lemma qfConnDual_apply_of_mem (ω : LinearMap.BilinForm K L) {i j : ZMod 2} {x y : L}
    (z : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    qfConnDual ℒ ω x y z = -(koszulSign i j • ω y (bracket ℒ x z)) := by
  change -(ω y (bracket ℒ (proj ℒ 0 x) z) +
    ω (parityInvolution ℒ y) (bracket ℒ (proj ℒ 1 x) z)) = _
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_one_ne_zero,
      parityInvolution_of_mem_zero ℒ hy]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_one_ne_zero,
      parityInvolution_of_mem_one ℒ hy]

variable [FiniteDimensional K L]

/-- The canonical connection determined by a nondegenerate bilinear form `ω` on a
finite-dimensional Lie superalgebra `(L, ℒ)` via
`ω (qfConnection ℒ ω hω x y) z = -(koszulSign i j • ω y [x, z])` for homogeneous `x ∈ ℒ i`,
`y ∈ ℒ j`. -/
noncomputable def qfConnection (ω : LinearMap.BilinForm K L) (hω : ω.Nondegenerate) :
    L →ₗ[K] L →ₗ[K] L :=
  LinearMap.mk₂ K (fun x y ↦ (ω.toDual hω).symm (qfConnDual ℒ ω x y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Pointwise defining identity of `qfConnection ℒ ω hω` against `ω`. -/
theorem apply_qfConnection (ω : LinearMap.BilinForm K L) (hω : ω.Nondegenerate) (x y z : L) :
    ω (qfConnection ℒ ω hω x y) z =
      -(ω y (bracket ℒ (proj ℒ 0 x) z) +
        ω (parityInvolution ℒ y) (bracket ℒ (proj ℒ 1 x) z)) := by
  have h : ω (qfConnection ℒ ω hω x y) z = (ω.toDual hω) (qfConnection ℒ ω hω x y) z := by
    simp [LinearMap.BilinForm.toDual_def]
  rw [h]
  change (ω.toDual hω) ((ω.toDual hω).symm (qfConnDual ℒ ω x y)) z = _
  rw [LinearEquiv.apply_symm_apply]; rfl

/-- Defining identity of `qfConnection ℒ ω hω` on homogeneous `x ∈ ℒ i`, `y ∈ ℒ j`, and arbitrary
`z : L`: `ω (qfConnection ℒ ω hω x y) z = -(koszulSign i j • ω y [x, z])`. -/
theorem apply_qfConnection_of_mem (ω : LinearMap.BilinForm K L) (hω : ω.Nondegenerate)
    {i j : ZMod 2} {x y : L} (z : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    ω (qfConnection ℒ ω hω x y) z = -(koszulSign i j • ω y (bracket ℒ x z)) := by
  have h : ω (qfConnection ℒ ω hω x y) z = (ω.toDual hω) (qfConnection ℒ ω hω x y) z := by
    simp [LinearMap.BilinForm.toDual_def]
  rw [h]
  change (ω.toDual hω) ((ω.toDual hω).symm (qfConnDual ℒ ω x y)) z = _
  rw [LinearEquiv.apply_symm_apply]
  exact qfConnDual_apply_of_mem ℒ ω z hx hy

/-- Uniqueness of `qfConnection ℒ ω hω` from its defining bilinear identity on homogeneous pairs. -/
theorem qfConnection_unique {ω : LinearMap.BilinForm K L} (hω : ω.Nondegenerate)
    {conn : L →ₗ[K] L →ₗ[K] L}
    (hconn : ∀ (i j : ZMod 2) (x y z : L), x ∈ ℒ i → y ∈ ℒ j →
      ω (conn x y) z = -(koszulSign i j • ω y (bracket ℒ x z))) :
    conn = qfConnection ℒ ω hω :=
  bilinearMap_ext_of_mem ℒ fun i j x hx y hy ↦
    sub_eq_zero.mp <| hω.1 _ fun z ↦ by
      rw [map_sub, LinearMap.sub_apply, hconn i j x y z hx hy,
        apply_qfConnection_of_mem ℒ ω hω z hx hy, sub_self]

/-- If `ω` is nondegenerate and homogeneous of parity `γ`, then `qfConnection ℒ ω hω` is an even
connection on `(L, ℒ)`. -/
theorem isConnection_qfConnection {γ : ZMod 2} {ω : LinearMap.BilinForm K L}
    (hω : ω.Nondegenerate) (hhom : IsHomogeneousBilinForm ℒ γ ω) :
    IsConnection ℒ (qfConnection ℒ ω hω) := by
  rw [isConnection_iff]
  intro i j x y hx hy
  have hproj : proj ℒ (i + j + 1) (qfConnection ℒ ω hω x y) = 0 := by
    refine hω.1 _ fun z ↦ ?_
    have hz : ∀ {k : ZMod 2} {w : L}, w ∈ ℒ k →
        ω (proj ℒ (i + j + 1) (qfConnection ℒ ω hω x y)) w = 0 := by
      intro k w hw
      by_cases hpar : (i + j + 1) + k = γ
      · have hne : (i + j) + k ≠ γ := by
          rw [← hpar]; intro heq
          have hadd := congrArg (fun a : ZMod 2 ↦ a + (i + j + k)) heq
          have h1 : (i + j) + k + (i + j + k) = 0 := by
            rcases eq_zero_or_eq_one ((i + j) + k) with h0 | h0 <;> simp [h0, zmod2_one_add_one]
          have h2 : (i + j + 1) + k + (i + j + k) = 1 := by
            calc (i + j + 1) + k + (i + j + k) = ((i + j) + k + (i + j + k)) + 1 := by abel
              _ = 1 := by rw [h1, zero_add]
          rw [h1, h2] at hadd; exact zmod2_zero_ne_one hadd
        have hsum : ω (proj ℒ (i + j) (qfConnection ℒ ω hω x y)) w +
            ω (proj ℒ (i + j + 1) (qfConnection ℒ ω hω x y)) w =
            ω (qfConnection ℒ ω hω x y) w := by
          rw [← LinearMap.add_apply, ← map_add, proj_add_proj_add_one ℒ (i + j)]
        rw [hhom.apply_eq_zero (proj_mem ℒ (i + j) _) hw hne, zero_add] at hsum
        rw [hsum, apply_qfConnection_of_mem ℒ ω hω w hx hy]
        have hne2 : j + (i + k) ≠ γ := by
          simpa only [show j + (i + k) = (i + j) + k by abel] using hne
        rw [hhom.apply_eq_zero hy (bracket_mem_grading hx hw) hne2, smul_zero, neg_zero]
      · exact hhom.apply_eq_zero (proj_mem ℒ (i + j + 1) _) hw hpar
    rw [← proj_zero_add_proj_one ℒ z, map_add, hz (proj_mem ℒ 0 z), hz (proj_mem ℒ 1 z), add_zero]
  have heq : qfConnection ℒ ω hω x y = proj ℒ (i + j) (qfConnection ℒ ω hω x y) := by
    simpa only [hproj, add_zero] using
      (proj_add_proj_add_one ℒ (i + j) (qfConnection ℒ ω hω x y)).symm
  rw [heq]; exact proj_mem ℒ (i + j) _

/-- For any quasi-Frobenius form `ω`, `qfConnection ℒ ω hω` is torsion-free. -/
theorem isTorsionFree_qfConnection {ω : LinearMap.BilinForm K L} (hQF : IsQuasiFrobenius ℒ ω) :
    IsTorsionFree ℒ (qfConnection ℒ ω hQF.nondegenerate) := by
  rw [isTorsionFree_iff]
  intro i j x y hx hy
  have hcl := (isClosedSuperForm_iff_bracket_left hQF.isSuperSkew).mp hQF.isClosed
  refine sub_eq_zero.mp <| hQF.nondegenerate.1 _ fun z ↦ ?_
  have hz : ∀ {k : ZMod 2} {w : L}, w ∈ ℒ k →
      ω (qfConnection ℒ ω hQF.nondegenerate x y -
        koszulSign i j • qfConnection ℒ ω hQF.nondegenerate y x - bracket ℒ x y) w = 0 := by
    intro k w hw
    simp only [map_sub, LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply,
      apply_qfConnection_of_mem ℒ ω hQF.nondegenerate w hx hy,
      apply_qfConnection_of_mem ℒ ω hQF.nondegenerate w hy hx,
      hcl hx hy hw, smul_neg, smul_smul, koszulSign_comm j i, koszulSign_mul_self, one_smul]
    abel
  rw [← proj_zero_add_proj_one ℒ z, map_add, hz (proj_mem ℒ 0 z), hz (proj_mem ℒ 1 z), add_zero]

/-- If `ω` is nondegenerate and homogeneous of parity `γ`, then `qfConnection ℒ ω hω` is flat. -/
theorem isFlat_qfConnection {γ : ZMod 2} {ω : LinearMap.BilinForm K L} (hω : ω.Nondegenerate)
    (hhom : IsHomogeneousBilinForm ℒ γ ω) : IsFlat ℒ (qfConnection ℒ ω hω) := by
  have hconn := isConnection_qfConnection ℒ hω hhom
  rw [isFlat_iff]
  intro i j x y z hx hy
  have hhom_z : ∀ {k : ZMod 2} {u : L}, u ∈ ℒ k →
      qfConnection ℒ ω hω x (qfConnection ℒ ω hω y u) -
        koszulSign i j • qfConnection ℒ ω hω y (qfConnection ℒ ω hω x u) =
        qfConnection ℒ ω hω (bracket ℒ x y) u := by
    intro k u hu
    refine sub_eq_zero.mp <| hω.1 _ fun w ↦ ?_
    simp only [map_sub, LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply,
      apply_qfConnection_of_mem ℒ ω hω w hx (hconn.apply_mem hy hu),
      apply_qfConnection_of_mem ℒ ω hω (bracket ℒ x w) hy hu,
      apply_qfConnection_of_mem ℒ ω hω w hy (hconn.apply_mem hx hu),
      apply_qfConnection_of_mem ℒ ω hω (bracket ℒ y w) hx hu,
      apply_qfConnection_of_mem ℒ ω hω w (bracket_mem_grading hx hy) hu]
    simp only [smul_neg, neg_neg, smul_smul, koszulSign_add_left, koszulSign_add_right]
    have h1 : koszulSign i j * koszulSign i k * koszulSign j k =
        koszulSign i k * koszulSign j k * koszulSign i j := by ac_rfl
    have h2 : koszulSign i j * (koszulSign j i * koszulSign j k * koszulSign i k) =
        koszulSign i k * koszulSign j k := by
      rw [koszulSign_comm j i, ← mul_assoc, ← mul_assoc, koszulSign_mul_self, one_mul, mul_comm]
    rw [h1, h2]
    have hj := congrArg (fun a : L ↦ (koszulSign i k * koszulSign j k) • ω u a)
      (bracket_jacobi (ℒ := ℒ) w hx hy)
    simp only [map_add, map_units_smul, smul_add, smul_smul] at hj
    have hfin : (koszulSign i k * koszulSign j k * koszulSign i j) •
          ω u (bracket ℒ y (bracket ℒ x w)) -
        (koszulSign i k * koszulSign j k) • ω u (bracket ℒ x (bracket ℒ y w)) -
        -((koszulSign i k * koszulSign j k) • ω u (bracket ℒ (bracket ℒ x y) w)) = 0 := by
      rw [hj]; abel
    simpa only [sub_neg_eq_add] using hfin
  rw [← proj_zero_add_proj_one ℒ z]
  simp only [map_add, smul_add, ← sub_add_sub_comm, hhom_z (proj_mem ℒ 0 z),
    hhom_z (proj_mem ℒ 1 z)]

/-- Every finite-dimensional homogeneous quasi-Frobenius Lie superalgebra admits a canonical
torsion-free flat connection `qfConnection ℒ ω hQF.nondegenerate`. -/
theorem isTorsionFreeFlat_qfConnection {γ : ZMod 2} {ω : LinearMap.BilinForm K L}
    (hQF : IsQuasiFrobenius ℒ ω) (hhom : IsHomogeneousBilinForm ℒ γ ω) :
    IsTorsionFreeFlat ℒ (qfConnection ℒ ω hQF.nondegenerate) :=
  ⟨isConnection_qfConnection ℒ hQF.nondegenerate hhom,
   isTorsionFree_qfConnection ℒ hQF,
   isFlat_qfConnection ℒ hQF.nondegenerate hhom⟩

/-- Every finite-dimensional homogeneous quasi-Frobenius Lie superalgebra admits a compatible LSSA
structure given by `qfConnection ℒ ω hQF.nondegenerate`. -/
theorem isCompatibleLSSA_qfConnection {γ : ZMod 2} {ω : LinearMap.BilinForm K L}
    (hQF : IsQuasiFrobenius ℒ ω) (hhom : IsHomogeneousBilinForm ℒ γ ω) :
    IsCompatibleLSSA ℒ (qfConnection ℒ ω hQF.nondegenerate) :=
  (isTorsionFreeFlat_qfConnection ℒ hQF hhom).isCompatibleLSSA

end QFConnection

/-! ### Canonical non-vacuity witnesses -/

section Witnesses

/-- On any abelian Lie superalgebra (`bracket ℒ = 0`), the zero map is a torsion-free flat
connection. -/
theorem isTorsionFreeFlat_zero_of_bracket_eq_zero {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (hbr : bracket ℒ = 0) : IsTorsionFreeFlat ℒ (0 : L →ₗ[R] L →ₗ[R] L) := by
  refine ⟨IsConnection.zero ℒ, ?_, ?_⟩
  · rw [isTorsionFree_iff]; intro _ _ _ _ _ _; simp [hbr]
  · rw [isFlat_iff]; intro _ _ _ _ _ _ _; simp

/-- Canonical torsion-free flat connection `conn (x₁, x₂) (y₁, y₂) = (-x₁ y₁, -x₂ y₁)` on the
`2`-dimensional affine Lie algebra `R × R`. -/
def affineConnection (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (-(x.1 * y.1), -(x.2 * y.1)))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring))

@[simp, grind =] theorem affineConnection_apply (R : Type*) [CommRing R] (x y : R × R) :
    affineConnection R x y = (-(x.1 * y.1), -(x.2 * y.1)) := by rfl

/-- `affineConnection R` is a torsion-free flat connection on the `2`-dimensional affine Lie
superalgebra `(R × R, purelyEvenGrading R (R × R))` over any commutative ring `R`. -/
theorem isTorsionFreeFlat_affineConnection (R : Type*) [CommRing R] :
    let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
    IsTorsionFreeFlat (purelyEvenGrading R (R × R)) (affineConnection R) := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
  have hbr : ∀ x y : R × R,
      bracket (purelyEvenGrading R (R × R)) x y = (0, x.1 * y.2 - x.2 * y.1) := fun _ _ ↦ rfl
  refine ⟨isHomogeneousBilinearMap_zero_purelyEvenGrading _, ?_, ?_⟩
  · rw [isTorsionFree_iff]
    intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [affineConnection_apply, koszulSign_zero_left, one_smul, hbr]
      ext <;> dsimp <;> ring
    · rw [(mem_purelyEvenGrading_one_iff R (R × R)).mp hy]; simp
    · rw [(mem_purelyEvenGrading_one_iff R (R × R)).mp hx]; simp
    · rw [(mem_purelyEvenGrading_one_iff R (R × R)).mp hx]; simp
  · rw [isFlat_iff]
    intro i j x y z hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [affineConnection_apply, koszulSign_zero_left, one_smul, hbr]
      ext <;> dsimp <;> ring
    · rw [(mem_purelyEvenGrading_one_iff R (R × R)).mp hy]; simp
    · rw [(mem_purelyEvenGrading_one_iff R (R × R)).mp hx]; simp
    · rw [(mem_purelyEvenGrading_one_iff R (R × R)).mp hx]; simp

/-- `affineConnection R` defines a compatible LSSA structure on the `2`-dimensional affine Lie
superalgebra. -/
theorem isCompatibleLSSA_affineConnection (R : Type*) [CommRing R] :
    let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
    IsCompatibleLSSA (purelyEvenGrading R (R × R)) (affineConnection R) := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
  exact (isTorsionFreeFlat_affineConnection R).isCompatibleLSSA

/-- Over any field `K`, the quasi-Frobenius connection of the `2`-dimensional affine Frobenius Lie
algebra `(K × K, stdSymplecticForm K)` equals `affineConnection K`. -/
theorem qfConnection_affineLieAlgebra_eq (K : Type*) [Field K] :
    let _ := affineLieRing K; let _ := affineLieAlgebra K; let _ := ofLieAlgebra K (K × K)
    qfConnection (purelyEvenGrading K (K × K)) (stdSymplecticForm K)
      (nondegenerate_stdSymplecticForm K) = affineConnection K := by
  let _ := affineLieRing K; let _ := affineLieAlgebra K; let _ := ofLieAlgebra K (K × K)
  have hbr : ∀ x y : K × K,
      bracket (purelyEvenGrading K (K × K)) x y = (0, x.1 * y.2 - x.2 * y.1) := fun _ _ ↦ rfl
  refine (qfConnection_unique (purelyEvenGrading K (K × K))
    (nondegenerate_stdSymplecticForm K) ?_).symm
  intro i j x y z hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp only [affineConnection_apply, stdSymplecticForm_apply, koszulSign_zero_left, one_smul, hbr]
    ring
  · rw [(mem_purelyEvenGrading_one_iff K (K × K)).mp hy]; simp
  · rw [(mem_purelyEvenGrading_one_iff K (K × K)).mp hx]; simp
  · rw [(mem_purelyEvenGrading_one_iff K (K × K)).mp hx]; simp

end Witnesses

end LieSuperalgebra
