module

public import PaperLib.Algebra.Dialgebra.HomDialgebra
public import PaperLib.Algebra.Dialgebra.Derivations
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Centroids, Centralizers, and Central Derivations of Hom-Dialgebras

This module develops linear $\alpha$-centroids, quadratic (idempotent-type) $\alpha$-centroids,
twisted centralizers, twisted centers, and central derivations of Hom-associative dialgebras over
commutative semirings and commutative rings, together with the associative-dialgebra
($\alpha = \mathrm{id}$) centroid--derivation identities, the general degree-shift theorem for
composing an $\alpha$-centroid with an $\alpha^k$-derivation, isomorphism transport, finite-basis
and `Fin`-coordinate matrix characterizations, and concrete witnesses on `Prod.projDialgebra`.

All results are proved under standard Lean axioms.

## Main declarations

- `HomDialgebra.IsAlphaCentroid`, `HomDialgebra.alphaCentroidSubmodule`,
  `HomDialgebra.isAlphaCentroid_of_homMap_eq_id_iff`,
  `HomDialgebra.isAlphaCentroid_id_of_homMap_eq_id`,
  `HomDialgebra.IsMultiplicative.isAlphaCentroid_homMap`: linear $\alpha$-centroids and their
  submodule structure.
- `HomDialgebra.IsQuadraticAlphaCentroid`, `HomDialgebra.isQuadraticAlphaCentroid_zero`,
  `HomDialgebra.isQuadraticAlphaCentroid_homMap`,
  `HomDialgebra.IsAlphaCentroid.isQuadraticAlphaCentroid_of_idempotent_of_homMap_eq_id`:
  quadratic (idempotent-type) $\alpha$-centroids.
- `HomDialgebra.IsAlphaCentroid.comp_alphaPowDerivation`: general Hom-dialgebra degree-shift
  theorem showing that $\varphi \circ d$ is an $\alpha^{k+1}$-derivation whenever $\varphi$ is an
  $\alpha$-centroid and $d$ is an $\alpha^k$-derivation.
- `HomDialgebra.homCentralizer`, `HomDialgebra.homCenter`,
  `HomDialgebra.coe_homCenter_eq_homCentralizer_univ`: twisted centralizer of a subset and
  twisted center submodule.
- `HomDialgebra.IsCentralDerivation`, `HomDialgebra.centralDerivationSubmodule`: central
  derivations and their submodule structure.
- `HomDialgebra.IsAlphaCentroid.comp_derivation_of_homMap_eq_id`,
  `HomDialgebra.IsAlphaCentroid.commutator_derivation_of_homMap_eq_id`,
  `HomDialgebra.IsAlphaCentroid.commutator_mem_centralDerivation_of_homMap_eq_id`,
  `HomDialgebra.isCentralDerivation_iff_centroid_and_derivation_of_homMap_eq_id`,
  `HomDialgebra.isAlphaCentroid_comp_iff_isCentralDerivation_of_homMap_eq_id`,
  `HomDialgebra.isAlphaPowDerivation_comp_iff_commutator_central_of_homMap_eq_id`: classical
  centroid--derivation identities when $\alpha = \mathrm{id}$.
- `HomDialgebraEquiv.alphaCentroidEquiv`, `HomDialgebraEquiv.isQuadraticAlphaCentroid_conj_iff`,
  `HomDialgebraEquiv.homCenterEquiv`, `HomDialgebraEquiv.centralDerivationEquiv`: isomorphism
  transport for centroids, quadratic centroids, centers, and central derivations.
- `HomDialgebra.isAlphaCentroid_iff_basis_matrix`,
  `HomDialgebra.isQuadraticAlphaCentroid_iff_basis_matrix`,
  `HomDialgebra.isAlphaCentroid_iff_matrix`,
  `HomDialgebra.isQuadraticAlphaCentroid_iff_matrix`: finite-basis and `Fin`-coordinate matrix
  characterizations.
- `HomDialgebra.homCenter_projDialgebra`,
  `HomDialgebra.not_isAlphaCentroid_projShearDerivation`: concrete witnesses on
  `Prod.projDialgebra`.

## References

* Ahmed Zahari, *Classification, $\alpha^k$-Derivations and Centroids of $4$-dimensional Complex
  Hom-associative Dialgebras*, arXiv:2305.04041 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Linear and quadratic $\alpha$-centroids -/

section CentroidsSemiring
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
namespace HomDialgebra

/-- An $R$-linear endomorphism $\psi : A \to_R A$ is an $\alpha$-centroid of a Hom-associative
dialgebra $H = (A, \dashv, \vdash, \alpha)$ if $\psi \circ \alpha = \alpha \circ \psi$ and
$\psi(x \circ y) = \psi(x) \circ \alpha(y) = \alpha(x) \circ \psi(y)$ for both
$\circ \in \{\dashv, \vdash\}$. -/
def IsAlphaCentroid (H : HomDialgebra R A) (ψ : A →ₗ[R] A) : Prop :=
  ψ.comp H.homMap = H.homMap.comp ψ ∧
    (∀ x y : A, ψ (H.leftMul x y) = H.leftMul (ψ x) (H.homMap y) ∧
      ψ (H.leftMul x y) = H.leftMul (H.homMap x) (ψ y)) ∧
    (∀ x y : A, ψ (H.rightMul x y) = H.rightMul (ψ x) (H.homMap y) ∧
      ψ (H.rightMul x y) = H.rightMul (H.homMap x) (ψ y))

theorem isAlphaCentroid_def (H : HomDialgebra R A) (ψ : A →ₗ[R] A) :
    H.IsAlphaCentroid ψ =
      (ψ.comp H.homMap = H.homMap.comp ψ ∧
        (∀ x y : A, ψ (H.leftMul x y) = H.leftMul (ψ x) (H.homMap y) ∧
          ψ (H.leftMul x y) = H.leftMul (H.homMap x) (ψ y)) ∧
        (∀ x y : A, ψ (H.rightMul x y) = H.rightMul (ψ x) (H.homMap y) ∧
          ψ (H.rightMul x y) = H.rightMul (H.homMap x) (ψ y))) := by rfl

lemma isAlphaCentroid_iff {H : HomDialgebra R A} {ψ : A →ₗ[R] A} :
    H.IsAlphaCentroid ψ ↔
      ψ.comp H.homMap = H.homMap.comp ψ ∧
        (∀ x y : A, ψ (H.leftMul x y) = H.leftMul (ψ x) (H.homMap y) ∧
          ψ (H.leftMul x y) = H.leftMul (H.homMap x) (ψ y)) ∧
        (∀ x y : A, ψ (H.rightMul x y) = H.rightMul (ψ x) (H.homMap y) ∧
          ψ (H.rightMul x y) = H.rightMul (H.homMap x) (ψ y)) := Iff.rfl

namespace IsAlphaCentroid

/-- Every $\alpha$-centroid commutes with the twisting map $\alpha$. -/
theorem comm_homMap {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ) :
    ψ.comp H.homMap = H.homMap.comp ψ := hψ.1

/-- Pointwise commutation $\psi(\alpha(x)) = \alpha(\psi(x))$ for an $\alpha$-centroid. -/
theorem comm_homMap_apply {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ)
    (x : A) : ψ (H.homMap x) = H.homMap (ψ x) :=
  DFunLike.congr_fun hψ.1 x

/-- Every $\alpha$-centroid commutes pointwise with all iterates $\alpha^m$. -/
theorem comm_homMap_pow_apply {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ)
    (m : ℕ) (x : A) : ψ ((H.homMap ^ m) x) = (H.homMap ^ m) (ψ x) :=
  commute_homMap_pow_apply hψ.1 m x

/-- Left-product left-factor centroid identity $\psi(x \dashv y) = \psi(x) \dashv \alpha(y)$. -/
theorem map_leftMul_left {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ)
    (x y : A) : ψ (H.leftMul x y) = H.leftMul (ψ x) (H.homMap y) := (hψ.2.1 x y).1

/-- Left-product right-factor centroid identity $\psi(x \dashv y) = \alpha(x) \dashv \psi(y)$. -/
theorem map_leftMul_right {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ)
    (x y : A) : ψ (H.leftMul x y) = H.leftMul (H.homMap x) (ψ y) := (hψ.2.1 x y).2

/-- Right-product left-factor centroid identity $\psi(x \vdash y) = \psi(x) \vdash \alpha(y)$. -/
theorem map_rightMul_left {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ)
    (x y : A) : ψ (H.rightMul x y) = H.rightMul (ψ x) (H.homMap y) := (hψ.2.2 x y).1

/-- Right-product right-factor centroid identity $\psi(x \vdash y) = \alpha(x) \vdash \psi(y)$. -/
theorem map_rightMul_right {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ)
    (x y : A) : ψ (H.rightMul x y) = H.rightMul (H.homMap x) (ψ y) := (hψ.2.2 x y).2

/-- Sum of two $\alpha$-centroids is an $\alpha$-centroid. -/
theorem add {H : HomDialgebra R A} {φ ψ : A →ₗ[R] A}
    (hφ : H.IsAlphaCentroid φ) (hψ : H.IsAlphaCentroid ψ) : H.IsAlphaCentroid (φ + ψ) :=
  ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, hφ.1, hψ.1],
    fun x y ↦ ⟨by simp only [LinearMap.add_apply, hφ.map_leftMul_left, hψ.map_leftMul_left,
        map_add],
      by simp only [LinearMap.add_apply, hφ.map_leftMul_right, hψ.map_leftMul_right, map_add]⟩,
    fun x y ↦ ⟨by simp only [LinearMap.add_apply, hφ.map_rightMul_left, hψ.map_rightMul_left,
        map_add],
      by simp only [LinearMap.add_apply, hφ.map_rightMul_right, hψ.map_rightMul_right, map_add]⟩⟩

/-- Scalar multiple of an $\alpha$-centroid is an $\alpha$-centroid. -/
theorem smul {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ) (r : R) :
    H.IsAlphaCentroid (r • ψ) :=
  ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, hψ.1],
    fun x y ↦ ⟨by simp only [LinearMap.smul_apply, hψ.map_leftMul_left, map_smul],
      by simp only [LinearMap.smul_apply, hψ.map_leftMul_right, map_smul]⟩,
    fun x y ↦ ⟨by simp only [LinearMap.smul_apply, hψ.map_rightMul_left, map_smul],
      by simp only [LinearMap.smul_apply, hψ.map_rightMul_right, map_smul]⟩⟩

/-- General Hom-dialgebra degree-shift theorem: if $\varphi$ is an $\alpha$-centroid and $d$ is an
$\alpha^k$-derivation, then $\varphi \circ d$ is an $\alpha^{k+1}$-derivation. -/
theorem comp_alphaPowDerivation {H : HomDialgebra R A} {φ d : A →ₗ[R] A} {k : ℕ}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation k d) :
    H.IsAlphaPowDerivation (k + 1) (φ.comp d) := by
  have hpow : ∀ u : A, H.homMap ((H.homMap ^ k) u) = (H.homMap ^ (k + 1)) u := fun u ↦ by
    rw [pow_succ', mul_apply_eq_comp]
  refine ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [LinearMap.comp_assoc, hd.comm_homMap, ← LinearMap.comp_assoc, hφ.comm_homMap,
      LinearMap.comp_assoc]
  · rw [LinearMap.comp_apply, hd.map_leftMul, map_add, hφ.map_leftMul_left,
      hφ.map_leftMul_right, hpow, hpow]; rfl
  · rw [LinearMap.comp_apply, hd.map_rightMul, map_add, hφ.map_rightMul_left,
      hφ.map_rightMul_right, hpow, hpow]; rfl

end IsAlphaCentroid

/-- The zero endomorphism is an $\alpha$-centroid of every Hom-associative dialgebra. -/
theorem isAlphaCentroid_zero (H : HomDialgebra R A) : H.IsAlphaCentroid (0 : A →ₗ[R] A) :=
  ⟨by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The $R$-submodule $\Gamma_\alpha(H) \subseteq \mathrm{End}_R(A)$ of all $\alpha$-centroids of
a Hom-associative dialgebra $H$. -/
def alphaCentroidSubmodule (H : HomDialgebra R A) : Submodule R (Module.End R A) :=
  ⟨⟨⟨{ψ | H.IsAlphaCentroid ψ}, fun h₁ h₂ ↦ h₁.add h₂⟩, H.isAlphaCentroid_zero⟩,
    fun r _ hψ ↦ hψ.smul r⟩

@[simp, grind =] lemma mem_alphaCentroidSubmodule_iff {H : HomDialgebra R A}
    {ψ : Module.End R A} : ψ ∈ H.alphaCentroidSubmodule ↔ H.IsAlphaCentroid ψ := Iff.rfl

/-- When $\alpha = \mathrm{id}_A$, $\alpha$-centroids reduce to classical associative-dialgebra
centroids satisfying $\psi(x \circ y) = \psi(x) \circ y = x \circ \psi(y)$ for
$\circ \in \{\dashv, \vdash\}$. -/
theorem isAlphaCentroid_of_homMap_eq_id_iff {H : HomDialgebra R A} (hα : H.homMap = LinearMap.id)
    {ψ : A →ₗ[R] A} :
    H.IsAlphaCentroid ψ ↔
      (∀ x y : A, ψ (H.leftMul x y) = H.leftMul (ψ x) y ∧
        ψ (H.leftMul x y) = H.leftMul x (ψ y)) ∧
      (∀ x y : A, ψ (H.rightMul x y) = H.rightMul (ψ x) y ∧
        ψ (H.rightMul x y) = H.rightMul x (ψ y)) := by
  simp [isAlphaCentroid_iff, hα]

/-- When $\alpha = \mathrm{id}_A$, the identity endomorphism is an $\alpha$-centroid. -/
theorem isAlphaCentroid_id_of_homMap_eq_id {H : HomDialgebra R A} (hα : H.homMap = LinearMap.id) :
    H.IsAlphaCentroid (LinearMap.id : A →ₗ[R] A) :=
  (isAlphaCentroid_of_homMap_eq_id_iff hα).mpr ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- When $\alpha = \mathrm{id}_A$, centroids are closed under composition. -/
theorem IsAlphaCentroid.comp_of_homMap_eq_id {H : HomDialgebra R A} (hα : H.homMap = LinearMap.id)
    {φ ψ : A →ₗ[R] A} (hφ : H.IsAlphaCentroid φ) (hψ : H.IsAlphaCentroid ψ) :
    H.IsAlphaCentroid (φ.comp ψ) := by
  rw [isAlphaCentroid_of_homMap_eq_id_iff hα] at hφ hψ ⊢
  exact ⟨fun x y ↦ ⟨by simp only [LinearMap.comp_apply, (hψ.1 x y).1, (hφ.1 (ψ x) y).1],
      by simp only [LinearMap.comp_apply, (hψ.1 x y).2, (hφ.1 x (ψ y)).2]⟩,
    fun x y ↦ ⟨by simp only [LinearMap.comp_apply, (hψ.2 x y).1, (hφ.2 (ψ x) y).1],
      by simp only [LinearMap.comp_apply, (hψ.2 x y).2, (hφ.2 x (ψ y)).2]⟩⟩

/-- The twisting map $\alpha$ is an $\alpha$-centroid if and only if $H$ is multiplicative. -/
theorem isAlphaCentroid_homMap_iff_isMultiplicative (H : HomDialgebra R A) :
    H.IsAlphaCentroid H.homMap ↔ H.IsMultiplicative := by
  simp [isAlphaCentroid_iff, isMultiplicative_iff]

/-- In a multiplicative Hom-associative dialgebra, the twisting map $\alpha$ is itself an
$\alpha$-centroid. -/
theorem IsMultiplicative.isAlphaCentroid_homMap {H : HomDialgebra R A} (hH : H.IsMultiplicative) :
    H.IsAlphaCentroid H.homMap :=
  (H.isAlphaCentroid_homMap_iff_isMultiplicative).mpr hH

/-- An $R$-linear endomorphism $\psi : A \to_R A$ is a quadratic (idempotent-type)
$\alpha$-centroid of $H = (A, \dashv, \vdash, \alpha)$ if $\psi \circ \alpha = \alpha \circ \psi$
and $\psi(x) \circ \alpha(y) = \psi(x) \circ \psi(y) = \alpha(x) \circ \psi(y)$ for both
$\circ \in \{\dashv, \vdash\}$. -/
def IsQuadraticAlphaCentroid (H : HomDialgebra R A) (ψ : A →ₗ[R] A) : Prop :=
  ψ.comp H.homMap = H.homMap.comp ψ ∧
    (∀ x y : A, H.leftMul (ψ x) (H.homMap y) = H.leftMul (ψ x) (ψ y) ∧
      H.leftMul (ψ x) (ψ y) = H.leftMul (H.homMap x) (ψ y)) ∧
    (∀ x y : A, H.rightMul (ψ x) (H.homMap y) = H.rightMul (ψ x) (ψ y) ∧
      H.rightMul (ψ x) (ψ y) = H.rightMul (H.homMap x) (ψ y))

theorem isQuadraticAlphaCentroid_def (H : HomDialgebra R A) (ψ : A →ₗ[R] A) :
    H.IsQuadraticAlphaCentroid ψ =
      (ψ.comp H.homMap = H.homMap.comp ψ ∧
        (∀ x y : A, H.leftMul (ψ x) (H.homMap y) = H.leftMul (ψ x) (ψ y) ∧
          H.leftMul (ψ x) (ψ y) = H.leftMul (H.homMap x) (ψ y)) ∧
        (∀ x y : A, H.rightMul (ψ x) (H.homMap y) = H.rightMul (ψ x) (ψ y) ∧
          H.rightMul (ψ x) (ψ y) = H.rightMul (H.homMap x) (ψ y))) := by rfl

lemma isQuadraticAlphaCentroid_iff {H : HomDialgebra R A} {ψ : A →ₗ[R] A} :
    H.IsQuadraticAlphaCentroid ψ ↔
      ψ.comp H.homMap = H.homMap.comp ψ ∧
        (∀ x y : A, H.leftMul (ψ x) (H.homMap y) = H.leftMul (ψ x) (ψ y) ∧
          H.leftMul (ψ x) (ψ y) = H.leftMul (H.homMap x) (ψ y)) ∧
        (∀ x y : A, H.rightMul (ψ x) (H.homMap y) = H.rightMul (ψ x) (ψ y) ∧
          H.rightMul (ψ x) (ψ y) = H.rightMul (H.homMap x) (ψ y)) := Iff.rfl

/-- Every quadratic $\alpha$-centroid commutes with the twisting map $\alpha$. -/
theorem IsQuadraticAlphaCentroid.comm_homMap {H : HomDialgebra R A} {ψ : A →ₗ[R] A}
    (hψ : H.IsQuadraticAlphaCentroid ψ) : ψ.comp H.homMap = H.homMap.comp ψ := hψ.1

/-- Pointwise commutation $\psi(\alpha(x)) = \alpha(\psi(x))$ for a quadratic $\alpha$-centroid. -/
theorem IsQuadraticAlphaCentroid.comm_homMap_apply {H : HomDialgebra R A} {ψ : A →ₗ[R] A}
    (hψ : H.IsQuadraticAlphaCentroid ψ) (x : A) : ψ (H.homMap x) = H.homMap (ψ x) :=
  DFunLike.congr_fun hψ.1 x

/-- The zero endomorphism is a quadratic $\alpha$-centroid of every Hom-associative dialgebra. -/
theorem isQuadraticAlphaCentroid_zero (H : HomDialgebra R A) :
    H.IsQuadraticAlphaCentroid (0 : A →ₗ[R] A) :=
  ⟨by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The twisting map $\alpha$ itself is always a quadratic $\alpha$-centroid. -/
theorem isQuadraticAlphaCentroid_homMap (H : HomDialgebra R A) :
    H.IsQuadraticAlphaCentroid H.homMap :=
  ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- When $\alpha = \mathrm{id}_A$, quadratic $\alpha$-centroids satisfy
$\psi(x) \circ y = \psi(x) \circ \psi(y) = x \circ \psi(y)$ for $\circ \in \{\dashv, \vdash\}$. -/
theorem isQuadraticAlphaCentroid_of_homMap_eq_id_iff {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {ψ : A →ₗ[R] A} :
    H.IsQuadraticAlphaCentroid ψ ↔
      (∀ x y : A, H.leftMul (ψ x) y = H.leftMul (ψ x) (ψ y) ∧
        H.leftMul (ψ x) (ψ y) = H.leftMul x (ψ y)) ∧
      (∀ x y : A, H.rightMul (ψ x) y = H.rightMul (ψ x) (ψ y) ∧
        H.rightMul (ψ x) (ψ y) = H.rightMul x (ψ y)) := by
  simp [isQuadraticAlphaCentroid_iff, hα]

/-- When $\alpha = \mathrm{id}_A$, the identity endomorphism is a quadratic $\alpha$-centroid. -/
theorem isQuadraticAlphaCentroid_id_of_homMap_eq_id {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) :
    H.IsQuadraticAlphaCentroid (LinearMap.id : A →ₗ[R] A) := by
  rw [← hα]; exact H.isQuadraticAlphaCentroid_homMap

/-- When $\alpha = \mathrm{id}_A$, every idempotent centroid ($\psi \circ \psi = \psi$) is a
quadratic $\alpha$-centroid. -/
theorem IsAlphaCentroid.isQuadraticAlphaCentroid_of_idempotent_of_homMap_eq_id
    {H : HomDialgebra R A} (hα : H.homMap = LinearMap.id) {ψ : A →ₗ[R] A}
    (hψ : H.IsAlphaCentroid ψ) (hidem : ψ.comp ψ = ψ) : H.IsQuadraticAlphaCentroid ψ := by
  rw [isAlphaCentroid_of_homMap_eq_id_iff hα] at hψ
  rw [isQuadraticAlphaCentroid_of_homMap_eq_id_iff hα]
  have hid : ∀ x : A, ψ (ψ x) = ψ x := DFunLike.congr_fun hidem
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : H.leftMul (ψ x) (ψ y) = ψ (H.leftMul x y) := by
      rw [← (hψ.1 (ψ x) y).2, ← (hψ.1 x y).1, hid]
    exact ⟨(hψ.1 x y).1.symm.trans h1.symm, h1.trans (hψ.1 x y).2⟩
  · have h1 : H.rightMul (ψ x) (ψ y) = ψ (H.rightMul x y) := by
      rw [← (hψ.2 (ψ x) y).2, ← (hψ.2 x y).1, hid]
    exact ⟨(hψ.2 x y).1.symm.trans h1.symm, h1.trans (hψ.2 x y).2⟩

/-! ### 2. Twisted centralizer, twisted center, and central derivations -/

/-- The twisted centralizer of a subset $S \subseteq A$ within $S$ (the twisted center of $S$):
elements $x \in S$ whose image $\alpha(x)$ annihilates every $y \in S$ on both sides under both
$\dashv$ and $\vdash$. -/
def homCentralizer (H : HomDialgebra R A) (S : Set A) : Set A :=
  {x ∈ S | ∀ y ∈ S, H.leftMul (H.homMap x) y = 0 ∧ H.leftMul y (H.homMap x) = 0 ∧
    H.rightMul (H.homMap x) y = 0 ∧ H.rightMul y (H.homMap x) = 0}

theorem homCentralizer_def (H : HomDialgebra R A) (S : Set A) :
    H.homCentralizer S =
      {x ∈ S | ∀ y ∈ S, H.leftMul (H.homMap x) y = 0 ∧ H.leftMul y (H.homMap x) = 0 ∧
        H.rightMul (H.homMap x) y = 0 ∧ H.rightMul y (H.homMap x) = 0} := by rfl

lemma mem_homCentralizer_iff {H : HomDialgebra R A} {S : Set A} {x : A} :
    x ∈ H.homCentralizer S ↔ x ∈ S ∧
      ∀ y ∈ S, H.leftMul (H.homMap x) y = 0 ∧ H.leftMul y (H.homMap x) = 0 ∧
        H.rightMul (H.homMap x) y = 0 ∧ H.rightMul y (H.homMap x) = 0 := Iff.rfl

/-- The twisted center submodule $Z_\alpha(H) \subseteq A$ of a Hom-associative dialgebra $H$,
consisting of all $x \in A$ such that $\alpha(x)$ annihilates $A$ on both sides under both
$\dashv$ and $\vdash$. -/
def homCenter (H : HomDialgebra R A) : Submodule R A where
  carrier := {x : A | ∀ y : A, H.leftMul (H.homMap x) y = 0 ∧ H.leftMul y (H.homMap x) = 0 ∧
    H.rightMul (H.homMap x) y = 0 ∧ H.rightMul y (H.homMap x) = 0}
  zero_mem' y := by simp
  add_mem' {a b} ha hb y := by
    have ⟨ha1, ha2, ha3, ha4⟩ := ha y
    have ⟨hb1, hb2, hb3, hb4⟩ := hb y
    simp only [map_add, LinearMap.add_apply, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, add_zero,
      and_self]
  smul_mem' r {x} hx y := by
    have ⟨hx1, hx2, hx3, hx4⟩ := hx y
    simp only [map_smul, LinearMap.smul_apply, hx1, hx2, hx3, hx4, smul_zero, and_self]

lemma mem_homCenter_iff {H : HomDialgebra R A} {x : A} :
    x ∈ H.homCenter ↔ ∀ y : A, H.leftMul (H.homMap x) y = 0 ∧ H.leftMul y (H.homMap x) = 0 ∧
      H.rightMul (H.homMap x) y = 0 ∧ H.rightMul y (H.homMap x) = 0 := Iff.rfl

/-- As a subset of $A$, the twisted center `H.homCenter` equals `H.homCentralizer Set.univ`. -/
theorem coe_homCenter_eq_homCentralizer_univ (H : HomDialgebra R A) :
    (H.homCenter : Set A) = H.homCentralizer Set.univ := by
  ext x; simp [mem_homCenter_iff, mem_homCentralizer_iff]

/-- When $\alpha = \mathrm{id}_A$, `H.homCenter` is the classical two-sided annihilator center of
the associative dialgebra. -/
theorem mem_homCenter_of_homMap_eq_id_iff {H : HomDialgebra R A} (hα : H.homMap = LinearMap.id)
    {x : A} :
    x ∈ H.homCenter ↔ ∀ y : A, H.leftMul x y = 0 ∧ H.leftMul y x = 0 ∧
      H.rightMul x y = 0 ∧ H.rightMul y x = 0 := by
  simp [mem_homCenter_iff, hα]

/-- An $R$-linear endomorphism $\psi : A \to_R A$ is a central derivation of $H$ if its image lies
in `H.homCenter` and it vanishes on all products $x \dashv y$ and $x \vdash y$. Note that this
does not require $\psi$ to commute with $\alpha$; when $\alpha = \mathrm{id}_A$ it coincides with
being simultaneously a centroid and a $1$-derivation. -/
def IsCentralDerivation (H : HomDialgebra R A) (ψ : A →ₗ[R] A) : Prop :=
  (∀ x : A, ψ x ∈ H.homCenter) ∧
    (∀ x y : A, ψ (H.leftMul x y) = 0 ∧ ψ (H.rightMul x y) = 0)

theorem isCentralDerivation_def (H : HomDialgebra R A) (ψ : A →ₗ[R] A) :
    H.IsCentralDerivation ψ =
      ((∀ x : A, ψ x ∈ H.homCenter) ∧
        (∀ x y : A, ψ (H.leftMul x y) = 0 ∧ ψ (H.rightMul x y) = 0)) := by rfl

lemma isCentralDerivation_iff {H : HomDialgebra R A} {ψ : A →ₗ[R] A} :
    H.IsCentralDerivation ψ ↔
      (∀ x : A, ψ x ∈ H.homCenter) ∧
        (∀ x y : A, ψ (H.leftMul x y) = 0 ∧ ψ (H.rightMul x y) = 0) := Iff.rfl

/-- The zero endomorphism is a central derivation of every Hom-associative dialgebra. -/
theorem isCentralDerivation_zero (H : HomDialgebra R A) :
    H.IsCentralDerivation (0 : A →ₗ[R] A) :=
  ⟨fun _ ↦ H.homCenter.zero_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩

namespace IsCentralDerivation

/-- Sum of two central derivations is a central derivation. -/
theorem add {H : HomDialgebra R A} {φ ψ : A →ₗ[R] A}
    (hφ : H.IsCentralDerivation φ) (hψ : H.IsCentralDerivation ψ) :
    H.IsCentralDerivation (φ + ψ) :=
  ⟨fun x ↦ H.homCenter.add_mem (hφ.1 x) (hψ.1 x),
    fun x y ↦ ⟨by simp [(hφ.2 x y).1, (hψ.2 x y).1], by simp [(hφ.2 x y).2, (hψ.2 x y).2]⟩⟩

/-- Scalar multiple of a central derivation is a central derivation. -/
theorem smul {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsCentralDerivation ψ) (r : R) :
    H.IsCentralDerivation (r • ψ) :=
  ⟨fun x ↦ H.homCenter.smul_mem r (hψ.1 x),
    fun x y ↦ ⟨by simp [(hψ.2 x y).1], by simp [(hψ.2 x y).2]⟩⟩

end IsCentralDerivation

/-- The $R$-submodule $\mathrm{CDer}(H) \subseteq \mathrm{End}_R(A)$ of all central derivations of
a Hom-associative dialgebra $H$. -/
def centralDerivationSubmodule (H : HomDialgebra R A) : Submodule R (Module.End R A) :=
  ⟨⟨⟨{ψ | H.IsCentralDerivation ψ}, fun h₁ h₂ ↦ h₁.add h₂⟩, H.isCentralDerivation_zero⟩,
    fun r _ hψ ↦ hψ.smul r⟩

@[simp, grind =] lemma mem_centralDerivationSubmodule_iff {H : HomDialgebra R A}
    {ψ : Module.End R A} : ψ ∈ H.centralDerivationSubmodule ↔ H.IsCentralDerivation ψ := Iff.rfl

end HomDialgebra
end CentroidsSemiring

/-! ### 3. Classical ($\alpha = \mathrm{id}$) centroid--derivation identities -/

section CentroidDerivationRing
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
namespace HomDialgebra

/-- Negation of an $\alpha$-centroid is an $\alpha$-centroid. -/
theorem IsAlphaCentroid.neg {H : HomDialgebra R A} {ψ : A →ₗ[R] A} (hψ : H.IsAlphaCentroid ψ) :
    H.IsAlphaCentroid (-ψ) := by
  simpa using hψ.smul (-1 : R)

/-- Difference of two $\alpha$-centroids is an $\alpha$-centroid. -/
theorem IsAlphaCentroid.sub {H : HomDialgebra R A} {φ ψ : A →ₗ[R] A}
    (hφ : H.IsAlphaCentroid φ) (hψ : H.IsAlphaCentroid ψ) : H.IsAlphaCentroid (φ - ψ) := by
  rw [sub_eq_add_neg]; exact hφ.add hψ.neg

/-- Negation of a central derivation is a central derivation. -/
theorem IsCentralDerivation.neg {H : HomDialgebra R A} {ψ : A →ₗ[R] A}
    (hψ : H.IsCentralDerivation ψ) : H.IsCentralDerivation (-ψ) := by
  simpa using hψ.smul (-1 : R)

/-- Difference of two central derivations is a central derivation. -/
theorem IsCentralDerivation.sub {H : HomDialgebra R A} {φ ψ : A →ₗ[R] A}
    (hφ : H.IsCentralDerivation φ) (hψ : H.IsCentralDerivation ψ) :
    H.IsCentralDerivation (φ - ψ) := by
  rw [sub_eq_add_neg]; exact hφ.add hψ.neg

private lemma isAlphaPowDerivation_one_of_homMap_eq_id_iff {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {d : A →ₗ[R] A} :
    H.IsAlphaPowDerivation 1 d ↔
      (∀ x y : A, d (H.leftMul x y) = H.leftMul (d x) y + H.leftMul x (d y)) ∧
      (∀ x y : A, d (H.rightMul x y) = H.rightMul (d x) y + H.rightMul x (d y)) := by
  simp [hα]

/-- When $\alpha = \mathrm{id}_A$, composing a centroid $\varphi$ with a $1$-derivation $d$ yields
a $1$-derivation $\varphi \circ d$. -/
theorem IsAlphaCentroid.comp_derivation_of_homMap_eq_id {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[R] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaPowDerivation 1 (φ.comp d) := by
  have h2 := hφ.comp_alphaPowDerivation hd
  rw [isAlphaPowDerivation_iff] at h2
  rw [isAlphaPowDerivation_one_of_homMap_eq_id_iff hα]
  simpa [hα] using h2.2

/-- When $\alpha = \mathrm{id}_A$, the commutator $[\varphi, d] = \varphi \circ d - d \circ \varphi$
of a centroid $\varphi$ and a $1$-derivation $d$ is a centroid. -/
theorem IsAlphaCentroid.commutator_derivation_of_homMap_eq_id {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[R] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaCentroid (φ.comp d - d.comp φ) := by
  rw [isAlphaCentroid_of_homMap_eq_id_iff hα] at hφ ⊢
  rw [isAlphaPowDerivation_one_of_homMap_eq_id_iff hα] at hd
  refine ⟨fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, hd.1, map_add, map_sub,
      (hφ.1 _ _).1]; abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, hd.1, map_add, map_sub,
      (hφ.1 _ _).2]; abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, hd.2, map_add, map_sub,
      (hφ.2 _ _).1]; abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, hd.2, map_add, map_sub,
      (hφ.2 _ _).2]; abel

/-- When $\alpha = \mathrm{id}_A$, the commutator $[\varphi, \psi] = \varphi \circ \psi -
\psi \circ \varphi$ of two centroids is a central derivation: it maps $A$ into `H.homCenter` and
vanishes on all products $x \dashv y$ and $x \vdash y$. -/
theorem IsAlphaCentroid.commutator_mem_centralDerivation_of_homMap_eq_id {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {φ ψ : A →ₗ[R] A}
    (hφ : H.IsAlphaCentroid φ) (hψ : H.IsAlphaCentroid ψ) :
    H.IsCentralDerivation (φ.comp ψ - ψ.comp φ) := by
  rw [isAlphaCentroid_of_homMap_eq_id_iff hα] at hφ hψ
  have hvanL : ∀ x y : A, (φ.comp ψ - ψ.comp φ) (H.leftMul x y) = 0 := fun x y ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [(hψ.1 x y).1, (hφ.1 (ψ x) y).2, (hφ.1 x y).2, (hψ.1 x (φ y)).1, sub_self]
  have hvanR : ∀ x y : A, (φ.comp ψ - ψ.comp φ) (H.rightMul x y) = 0 := fun x y ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [(hψ.2 x y).1, (hφ.2 (ψ x) y).2, (hφ.2 x y).2, (hψ.2 x (φ y)).1, sub_self]
  refine ⟨fun x ↦ (mem_homCenter_of_homMap_eq_id_iff hα).mpr fun y ↦ ?_,
    fun x y ↦ ⟨hvanL x y, hvanR x y⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [← (hφ.1 (ψ x) y).1, ← (hψ.1 x y).1, ← (hψ.1 (φ x) y).1, ← (hφ.1 x y).1]
    exact hvanL x y
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [← (hφ.1 y (ψ x)).2, ← (hψ.1 y x).2, ← (hψ.1 y (φ x)).2, ← (hφ.1 y x).2]
    exact hvanL y x
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [← (hφ.2 (ψ x) y).1, ← (hψ.2 x y).1, ← (hψ.2 (φ x) y).1, ← (hφ.2 x y).1]
    exact hvanR x y
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [← (hφ.2 y (ψ x)).2, ← (hψ.2 y x).2, ← (hψ.2 y (φ x)).2, ← (hφ.2 y x).2]
    exact hvanR y x

/-- When $\alpha = \mathrm{id}_A$, an endomorphism $\psi$ is a central derivation if and only if
it is simultaneously a centroid and a $1$-derivation. -/
theorem isCentralDerivation_iff_centroid_and_derivation_of_homMap_eq_id {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {ψ : A →ₗ[R] A} :
    H.IsCentralDerivation ψ ↔ H.IsAlphaCentroid ψ ∧ H.IsAlphaPowDerivation 1 ψ := by
  rw [isCentralDerivation_iff, isAlphaCentroid_of_homMap_eq_id_iff hα,
    isAlphaPowDerivation_one_of_homMap_eq_id_iff hα]
  constructor
  · rintro ⟨hZ, hP⟩
    have hZ' : ∀ x y : A, H.leftMul (ψ x) y = 0 ∧ H.leftMul y (ψ x) = 0 ∧
        H.rightMul (ψ x) y = 0 ∧ H.rightMul y (ψ x) = 0 :=
      fun x y ↦ ((mem_homCenter_of_homMap_eq_id_iff hα).mp (hZ x)) y
    refine ⟨⟨fun x y ↦ ⟨by rw [(hP x y).1, (hZ' x y).1], by rw [(hP x y).1, (hZ' y x).2.1]⟩,
      fun x y ↦ ⟨by rw [(hP x y).2, (hZ' x y).2.2.1], by rw [(hP x y).2, (hZ' y x).2.2.2]⟩⟩,
      ⟨fun x y ↦ by rw [(hP x y).1, (hZ' x y).1, (hZ' y x).2.1, add_zero],
      fun x y ↦ by rw [(hP x y).2, (hZ' x y).2.2.1, (hZ' y x).2.2.2, add_zero]⟩⟩
  · rintro ⟨⟨hCL, hCR⟩, ⟨hDL, hDR⟩⟩
    have hL0 : ∀ x y : A, H.leftMul x (ψ y) = 0 := fun x y ↦ by
      have h := (hCL x y).1.symm.trans (hDL x y)
      exact left_eq_add.mp h
    have hR0 : ∀ x y : A, H.rightMul x (ψ y) = 0 := fun x y ↦ by
      have h := (hCR x y).1.symm.trans (hDR x y)
      exact left_eq_add.mp h
    have hPL : ∀ x y : A, ψ (H.leftMul x y) = 0 := fun x y ↦ (hCL x y).2.trans (hL0 x y)
    have hPR : ∀ x y : A, ψ (H.rightMul x y) = 0 := fun x y ↦ (hCR x y).2.trans (hR0 x y)
    refine ⟨fun x ↦ (mem_homCenter_of_homMap_eq_id_iff hα).mpr fun y ↦ ?_,
      fun x y ↦ ⟨hPL x y, hPR x y⟩⟩
    exact ⟨(hCL x y).1.symm.trans (hPL x y), hL0 y x,
      (hCR x y).1.symm.trans (hPR x y), hR0 y x⟩

/-- When $\alpha = \mathrm{id}_A$, for a centroid $\varphi$ and a $1$-derivation $d$, the
composite $d \circ \varphi$ is a centroid if and only if $\varphi \circ d$ is a central
derivation. -/
theorem isAlphaCentroid_comp_iff_isCentralDerivation_of_homMap_eq_id {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[R] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaCentroid (d.comp φ) ↔ H.IsCentralDerivation (φ.comp d) := by
  have hcomm : H.IsAlphaCentroid (φ.comp d - d.comp φ) :=
    hφ.commutator_derivation_of_homMap_eq_id hα hd
  have hder : H.IsAlphaPowDerivation 1 (φ.comp d) :=
    hφ.comp_derivation_of_homMap_eq_id hα hd
  rw [isCentralDerivation_iff_centroid_and_derivation_of_homMap_eq_id hα]
  refine ⟨fun h ↦ ⟨?_, hder⟩, fun h ↦ ?_⟩
  · have hsum := hcomm.add h
    rwa [sub_add_cancel] at hsum
  · have hdiff := h.1.sub hcomm
    rwa [sub_sub_cancel] at hdiff

/-- When $\alpha = \mathrm{id}_A$, for a centroid $\varphi$ and a $1$-derivation $d$, the
composite $d \circ \varphi$ is a $1$-derivation if and only if $d \circ \varphi - \varphi \circ d$
is a central derivation. -/
theorem isAlphaPowDerivation_comp_iff_commutator_central_of_homMap_eq_id {H : HomDialgebra R A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[R] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaPowDerivation 1 (d.comp φ) ↔ H.IsCentralDerivation (d.comp φ - φ.comp d) := by
  have hcomm : H.IsAlphaCentroid (d.comp φ - φ.comp d) := by
    simpa [neg_sub] using (hφ.commutator_derivation_of_homMap_eq_id hα hd).neg
  have hder : H.IsAlphaPowDerivation 1 (φ.comp d) :=
    hφ.comp_derivation_of_homMap_eq_id hα hd
  rw [isCentralDerivation_iff_centroid_and_derivation_of_homMap_eq_id hα]
  refine ⟨fun h ↦ ⟨hcomm, h.sub hder⟩, fun h ↦ ?_⟩
  have hsum := h.2.add hder
  rwa [sub_add_cancel] at hsum

end HomDialgebra
end CentroidDerivationRing

/-! ### 4. Isomorphism transport for centroids, centers, and central derivations -/

section CentroidTransportSemiring
variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
namespace HomDialgebraEquiv
variable {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B}

private lemma conjEnd_comm_homMap' (e : HomDialgebraEquiv H₁ H₂) {ψ : A →ₗ[R] A}
    (hψ : ψ.comp H₁.homMap = H₁.homMap.comp ψ) :
    (e.conjEnd ψ).comp H₂.homMap = H₂.homMap.comp (e.conjEnd ψ) := by
  have hψ' : ∀ x : A, ψ (H₁.homMap x) = H₁.homMap (ψ x) := DFunLike.congr_fun hψ
  ext y; simp only [LinearMap.comp_apply, conjEnd_apply]
  rw [e.symm.map_homMap, hψ', e.map_homMap]

/-- Conjugation along $e : H_1 \simeq H_2$ preserves `HomDialgebra.IsAlphaCentroid`. -/
theorem isAlphaCentroid_conjEnd (e : HomDialgebraEquiv H₁ H₂) {ψ : A →ₗ[R] A}
    (hψ : H₁.IsAlphaCentroid ψ) : H₂.IsAlphaCentroid (e.conjEnd ψ) := by
  refine ⟨e.conjEnd_comm_homMap' hψ.1, fun u v ↦ ⟨?_, ?_⟩, fun u v ↦ ⟨?_, ?_⟩⟩
  · simp only [conjEnd_apply]
    rw [e.symm.map_leftMul, hψ.map_leftMul_left, e.map_leftMul, e.map_homMap, e.apply_symm_apply]
  · simp only [conjEnd_apply]
    rw [e.symm.map_leftMul, hψ.map_leftMul_right, e.map_leftMul, e.map_homMap, e.apply_symm_apply]
  · simp only [conjEnd_apply]
    rw [e.symm.map_rightMul, hψ.map_rightMul_left, e.map_rightMul, e.map_homMap,
      e.apply_symm_apply]
  · simp only [conjEnd_apply]
    rw [e.symm.map_rightMul, hψ.map_rightMul_right, e.map_rightMul, e.map_homMap,
      e.apply_symm_apply]

/-- Conjugation along $e : H_1 \simeq H_2$ reflects and preserves `HomDialgebra.IsAlphaCentroid`. -/
theorem isAlphaCentroid_conjEnd_iff (e : HomDialgebraEquiv H₁ H₂) {ψ : A →ₗ[R] A} :
    H₂.IsAlphaCentroid (e.conjEnd ψ) ↔ H₁.IsAlphaCentroid ψ :=
  ⟨fun h ↦ by simpa using e.symm.isAlphaCentroid_conjEnd h, e.isAlphaCentroid_conjEnd⟩

/-- Canonical $R$-linear isomorphism $\Gamma_{\alpha_1}(H_1) \simeq_R \Gamma_{\alpha_2}(H_2)$
induced by conjugation $\psi \mapsto e \circ \psi \circ e^{-1}$. -/
def alphaCentroidEquiv (e : HomDialgebraEquiv H₁ H₂) :
    H₁.alphaCentroidSubmodule ≃ₗ[R] H₂.alphaCentroidSubmodule :=
  LinearEquiv.mk ⟨⟨fun ψ ↦ ⟨e.conjEnd ψ.val, e.isAlphaCentroid_conjEnd ψ.property⟩,
    fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩, fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩
    (fun ψ ↦ ⟨e.symm.conjEnd ψ.val, e.symm.isAlphaCentroid_conjEnd ψ.property⟩)
    (fun _ ↦ by ext x; simp) (fun _ ↦ by ext y; simp)

@[simp, grind =] theorem alphaCentroidEquiv_apply (e : HomDialgebraEquiv H₁ H₂)
    (ψ : H₁.alphaCentroidSubmodule) :
    (e.alphaCentroidEquiv ψ : Module.End R B) = e.conjEnd ψ.val := by rfl

@[simp, grind =] theorem alphaCentroidEquiv_symm_apply (e : HomDialgebraEquiv H₁ H₂)
    (ψ : H₂.alphaCentroidSubmodule) :
    ((e.alphaCentroidEquiv).symm ψ : Module.End R A) = e.symm.conjEnd ψ.val := by rfl

/-- Isomorphic Hom-associative dialgebras have equal centroid-submodule `Module.finrank`. -/
theorem finrank_alphaCentroidSubmodule_eq (e : HomDialgebraEquiv H₁ H₂) :
    Module.finrank R H₁.alphaCentroidSubmodule = Module.finrank R H₂.alphaCentroidSubmodule :=
  e.alphaCentroidEquiv.finrank_eq

private lemma isQuadraticAlphaCentroid_conjEnd (e : HomDialgebraEquiv H₁ H₂) {ψ : A →ₗ[R] A}
    (hψ : H₁.IsQuadraticAlphaCentroid ψ) : H₂.IsQuadraticAlphaCentroid (e.conjEnd ψ) := by
  refine ⟨e.conjEnd_comm_homMap' hψ.1, fun u v ↦ ⟨?_, ?_⟩, fun u v ↦ ⟨?_, ?_⟩⟩
  · simp only [conjEnd_apply]
    rw [← e.apply_symm_apply (H₂.homMap v), e.symm.map_homMap, ← e.map_leftMul,
      (hψ.2.1 (e.symm u) (e.symm v)).1, e.map_leftMul]
  · simp only [conjEnd_apply]
    rw [← e.apply_symm_apply (H₂.homMap u), e.symm.map_homMap, ← e.map_leftMul,
      (hψ.2.1 (e.symm u) (e.symm v)).2, e.map_leftMul]
  · simp only [conjEnd_apply]
    rw [← e.apply_symm_apply (H₂.homMap v), e.symm.map_homMap, ← e.map_rightMul,
      (hψ.2.2 (e.symm u) (e.symm v)).1, e.map_rightMul]
  · simp only [conjEnd_apply]
    rw [← e.apply_symm_apply (H₂.homMap u), e.symm.map_homMap, ← e.map_rightMul,
      (hψ.2.2 (e.symm u) (e.symm v)).2, e.map_rightMul]

/-- Conjugation along $e : H_1 \simeq H_2$ preserves and reflects
`HomDialgebra.IsQuadraticAlphaCentroid`. -/
theorem isQuadraticAlphaCentroid_conj_iff (e : HomDialgebraEquiv H₁ H₂)
    {ψ : A →ₗ[R] A} :
    H₂.IsQuadraticAlphaCentroid (e.conjEnd ψ) ↔ H₁.IsQuadraticAlphaCentroid ψ :=
  ⟨fun h ↦ by simpa using e.symm.isQuadraticAlphaCentroid_conjEnd h,
    e.isQuadraticAlphaCentroid_conjEnd⟩

private lemma map_mem_homCenter (e : HomDialgebraEquiv H₁ H₂) {x : A} (hx : x ∈ H₁.homCenter) :
    e x ∈ H₂.homCenter := by
  intro y
  have h := hx (e.symm y)
  have h1 : H₂.leftMul (H₂.homMap (e x)) y = e (H₁.leftMul (H₁.homMap x) (e.symm y)) := by
    rw [e.map_leftMul, e.map_homMap, e.apply_symm_apply]
  have h2 : H₂.leftMul y (H₂.homMap (e x)) = e (H₁.leftMul (e.symm y) (H₁.homMap x)) := by
    rw [e.map_leftMul, e.map_homMap, e.apply_symm_apply]
  have h3 : H₂.rightMul (H₂.homMap (e x)) y = e (H₁.rightMul (H₁.homMap x) (e.symm y)) := by
    rw [e.map_rightMul, e.map_homMap, e.apply_symm_apply]
  have h4 : H₂.rightMul y (H₂.homMap (e x)) = e (H₁.rightMul (e.symm y) (H₁.homMap x)) := by
    rw [e.map_rightMul, e.map_homMap, e.apply_symm_apply]
  exact ⟨by rw [h1, h.1, map_zero], by rw [h2, h.2.1, map_zero],
    by rw [h3, h.2.2.1, map_zero], by rw [h4, h.2.2.2, map_zero]⟩

/-- Membership in `HomDialgebra.homCenter` is preserved and reflected by $e : H_1 \simeq H_2$. -/
theorem mem_homCenter_iff (e : HomDialgebraEquiv H₁ H₂) {x : A} :
    e x ∈ H₂.homCenter ↔ x ∈ H₁.homCenter :=
  ⟨fun h ↦ by simpa using e.symm.map_mem_homCenter h, e.map_mem_homCenter⟩

/-- Canonical $R$-linear isomorphism $Z_{\alpha_1}(H_1) \simeq_R Z_{\alpha_2}(H_2)$ induced by
restricting $e : H_1 \simeq H_2$. -/
def homCenterEquiv (e : HomDialgebraEquiv H₁ H₂) : H₁.homCenter ≃ₗ[R] H₂.homCenter :=
  LinearEquiv.mk ⟨⟨fun x ↦ ⟨e x.val, e.map_mem_homCenter x.property⟩,
    fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
    (fun y ↦ ⟨e.symm y.val, e.symm.map_mem_homCenter y.property⟩)
    (fun _ ↦ by ext; simp) (fun _ ↦ by ext; simp)

@[simp, grind =] theorem homCenterEquiv_apply (e : HomDialgebraEquiv H₁ H₂) (x : H₁.homCenter) :
    (e.homCenterEquiv x : B) = e x.val := by rfl

@[simp, grind =] theorem homCenterEquiv_symm_apply (e : HomDialgebraEquiv H₁ H₂)
    (y : H₂.homCenter) : ((e.homCenterEquiv).symm y : A) = e.symm y.val := by rfl

/-- Isomorphic Hom-associative dialgebras have equal twisted-center `Module.finrank`. -/
theorem finrank_homCenter_eq (e : HomDialgebraEquiv H₁ H₂) :
    Module.finrank R H₁.homCenter = Module.finrank R H₂.homCenter :=
  e.homCenterEquiv.finrank_eq

/-- Conjugation along $e : H_1 \simeq H_2$ preserves `HomDialgebra.IsCentralDerivation`. -/
theorem isCentralDerivation_conjEnd (e : HomDialgebraEquiv H₁ H₂) {ψ : A →ₗ[R] A}
    (hψ : H₁.IsCentralDerivation ψ) : H₂.IsCentralDerivation (e.conjEnd ψ) :=
  ⟨fun y ↦ e.map_mem_homCenter (hψ.1 (e.symm y)),
    fun u v ↦ ⟨by simp only [conjEnd_apply, e.symm.map_leftMul, (hψ.2 _ _).1, map_zero],
      by simp only [conjEnd_apply, e.symm.map_rightMul, (hψ.2 _ _).2, map_zero]⟩⟩

/-- Conjugation along $e : H_1 \simeq H_2$ preserves and reflects
`HomDialgebra.IsCentralDerivation`. -/
theorem isCentralDerivation_conjEnd_iff (e : HomDialgebraEquiv H₁ H₂)
    {ψ : A →ₗ[R] A} :
    H₂.IsCentralDerivation (e.conjEnd ψ) ↔ H₁.IsCentralDerivation ψ :=
  ⟨fun h ↦ by simpa using e.symm.isCentralDerivation_conjEnd h, e.isCentralDerivation_conjEnd⟩

/-- Canonical $R$-linear isomorphism $\mathrm{CDer}(H_1) \simeq_R \mathrm{CDer}(H_2)$ induced by
conjugation $\psi \mapsto e \circ \psi \circ e^{-1}$. -/
def centralDerivationEquiv (e : HomDialgebraEquiv H₁ H₂) :
    H₁.centralDerivationSubmodule ≃ₗ[R] H₂.centralDerivationSubmodule :=
  LinearEquiv.mk ⟨⟨fun ψ ↦ ⟨e.conjEnd ψ.val, e.isCentralDerivation_conjEnd ψ.property⟩,
    fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩, fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩
    (fun ψ ↦ ⟨e.symm.conjEnd ψ.val, e.symm.isCentralDerivation_conjEnd ψ.property⟩)
    (fun _ ↦ by ext x; simp) (fun _ ↦ by ext y; simp)

@[simp, grind =] theorem centralDerivationEquiv_apply (e : HomDialgebraEquiv H₁ H₂)
    (ψ : H₁.centralDerivationSubmodule) :
    (e.centralDerivationEquiv ψ : Module.End R B) = e.conjEnd ψ.val := by rfl

@[simp, grind =] theorem centralDerivationEquiv_symm_apply (e : HomDialgebraEquiv H₁ H₂)
    (ψ : H₂.centralDerivationSubmodule) :
    ((e.centralDerivationEquiv).symm ψ : Module.End R A) = e.symm.conjEnd ψ.val := by rfl

/-- Isomorphic Hom-associative dialgebras have equal central-derivation `Module.finrank`. -/
theorem finrank_centralDerivationSubmodule_eq (e : HomDialgebraEquiv H₁ H₂) :
    Module.finrank R H₁.centralDerivationSubmodule =
      Module.finrank R H₂.centralDerivationSubmodule :=
  e.centralDerivationEquiv.finrank_eq

end HomDialgebraEquiv
end CentroidTransportSemiring

/-! ### 5. Finite-basis and `Fin`-coordinate matrix characterizations -/

section BasisMatrixCharacterization
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
namespace HomDialgebra

private lemma basis_repr_comp_bilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (f : A →ₗ[R] A) (μ : A →ₗ[R] A →ₗ[R] A) (i j k : ι) :
    b.repr (f (μ (b i) (b j))) k =
      ∑ t : ι, LinearMap.toMatrix b b f k t * b.repr (μ (b i) (b j)) t := by
  let coord : (ι →₀ R) →ₗ[R] R := FunLike.evalLinearMap R (ι →₀ R) k
  change coord (b.repr (f (μ (b i) (b j)))) = _
  conv_lhs => rw [← b.sum_repr (μ (b i) (b j))]
  simp only [map_sum, map_smul, coord, FunLike.evalLinearMap_apply, smul_eq_mul,
    LinearMap.toMatrix_apply, mul_comm]

private lemma basis_repr_bilin_maps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (f g : A →ₗ[R] A) (μ : A →ₗ[R] A →ₗ[R] A) (i j k : ι) :
    b.repr (μ (f (b i)) (g (b j))) k =
      ∑ t : ι, ∑ s : ι,
        LinearMap.toMatrix b b f t i * LinearMap.toMatrix b b g s j * b.repr (μ (b t) (b s)) k := by
  let coord : (ι →₀ R) →ₗ[R] R := FunLike.evalLinearMap R (ι →₀ R) k
  change coord (b.repr (μ (f (b i)) (g (b j)))) = _
  conv_lhs => rw [← b.sum_repr (f (b i)), ← b.sum_repr (g (b j))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coord,
    FunLike.evalLinearMap_apply, smul_eq_mul, LinearMap.toMatrix_apply, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma basis_comp_bilin_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (f g h : A →ₗ[R] A) (μ : A →ₗ[R] A →ₗ[R] A) :
    (∀ x y : A, f (μ x y) = μ (g x) (h y)) ↔
      ∀ i j k : ι,
        ∑ t : ι, LinearMap.toMatrix b b f k t * b.repr (μ (b i) (b j)) t =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b g t i * LinearMap.toMatrix b b h s j *
              b.repr (μ (b t) (b s)) k := by
  have hbilin : (∀ x y : A, f (μ x y) = μ (g x) (h y)) ↔
      ∀ i j : ι, f (μ (b i) (b j)) = μ (g (b i)) (h (b j)) := by
    refine ⟨fun H i j ↦ H (b i) (b j), fun H x y ↦ ?_⟩
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, H]
  rw [hbilin]
  refine ⟨fun H i j k ↦ ?_, fun H i j ↦ b.repr.injective ?_⟩
  · rw [← basis_repr_comp_bilin, ← basis_repr_bilin_maps, H i j]
  · ext k
    rw [basis_repr_comp_bilin, basis_repr_bilin_maps]
    exact H i j k

private lemma basis_bilin_eq_bilin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (f₁ g₁ f₂ g₂ : A →ₗ[R] A) (μ : A →ₗ[R] A →ₗ[R] A) :
    (∀ x y : A, μ (f₁ x) (g₁ y) = μ (f₂ x) (g₂ y)) ↔
      ∀ i j k : ι,
        ∑ t : ι, ∑ s : ι,
          LinearMap.toMatrix b b f₁ t i * LinearMap.toMatrix b b g₁ s j *
            b.repr (μ (b t) (b s)) k =
        ∑ t : ι, ∑ s : ι,
          LinearMap.toMatrix b b f₂ t i * LinearMap.toMatrix b b g₂ s j *
            b.repr (μ (b t) (b s)) k := by
  have hbilin : (∀ x y : A, μ (f₁ x) (g₁ y) = μ (f₂ x) (g₂ y)) ↔
      ∀ i j : ι, μ (f₁ (b i)) (g₁ (b j)) = μ (f₂ (b i)) (g₂ (b j)) := by
    refine ⟨fun H i j ↦ H (b i) (b j), fun H x y ↦ ?_⟩
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, H]
  rw [hbilin]
  refine ⟨fun H i j k ↦ ?_, fun H i j ↦ b.repr.injective ?_⟩
  · rw [← basis_repr_bilin_maps, ← basis_repr_bilin_maps, H i j]
  · ext k
    rw [basis_repr_bilin_maps, basis_repr_bilin_maps]
    exact H i j k

/-- Structure-constant matrix characterization of `HomDialgebra.IsAlphaCentroid` relative to an
arbitrary finite $R$-basis `b`. -/
theorem isAlphaCentroid_iff_basis_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HomDialgebra R A) (b : Module.Basis ι R A) (ψ : A →ₗ[R] A) :
    H.IsAlphaCentroid ψ ↔
      LinearMap.toMatrix b b ψ * LinearMap.toMatrix b b H.homMap =
        LinearMap.toMatrix b b H.homMap * LinearMap.toMatrix b b ψ ∧
      (∀ i j k : ι,
        (∑ t : ι, LinearMap.toMatrix b b ψ k t * b.repr (H.leftMul (b i) (b j)) t =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
              b.repr (H.leftMul (b t) (b s)) k) ∧
        (∑ t : ι, LinearMap.toMatrix b b ψ k t * b.repr (H.leftMul (b i) (b j)) t =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.leftMul (b t) (b s)) k)) ∧
      (∀ i j k : ι,
        (∑ t : ι, LinearMap.toMatrix b b ψ k t * b.repr (H.rightMul (b i) (b j)) t =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
              b.repr (H.rightMul (b t) (b s)) k) ∧
        (∑ t : ι, LinearMap.toMatrix b b ψ k t * b.repr (H.rightMul (b i) (b j)) t =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.rightMul (b t) (b s)) k)) := by
  have hcomm : ψ.comp H.homMap = H.homMap.comp ψ ↔
      LinearMap.toMatrix b b ψ * LinearMap.toMatrix b b H.homMap =
        LinearMap.toMatrix b b H.homMap * LinearMap.toMatrix b b ψ := by
    rw [← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b]
    exact (LinearMap.toMatrix b b).injective.eq_iff.symm
  rw [isAlphaCentroid_iff]
  refine and_congr hcomm (and_congr ?_ ?_)
  · simp_rw [forall_and, basis_comp_bilin_eq_iff b ψ ψ H.homMap H.leftMul,
      basis_comp_bilin_eq_iff b ψ H.homMap ψ H.leftMul]
  · simp_rw [forall_and, basis_comp_bilin_eq_iff b ψ ψ H.homMap H.rightMul,
      basis_comp_bilin_eq_iff b ψ H.homMap ψ H.rightMul]

/-- Structure-constant matrix characterization of `HomDialgebra.IsQuadraticAlphaCentroid` relative
to an arbitrary finite $R$-basis `b`. -/
theorem isQuadraticAlphaCentroid_iff_basis_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HomDialgebra R A) (b : Module.Basis ι R A) (ψ : A →ₗ[R] A) :
    H.IsQuadraticAlphaCentroid ψ ↔
      LinearMap.toMatrix b b ψ * LinearMap.toMatrix b b H.homMap =
        LinearMap.toMatrix b b H.homMap * LinearMap.toMatrix b b ψ ∧
      (∀ i j k : ι,
        (∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
              b.repr (H.leftMul (b t) (b s)) k =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.leftMul (b t) (b s)) k) ∧
        (∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.leftMul (b t) (b s)) k =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.leftMul (b t) (b s)) k)) ∧
      (∀ i j k : ι,
        (∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
              b.repr (H.rightMul (b t) (b s)) k =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.rightMul (b t) (b s)) k) ∧
        (∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.rightMul (b t) (b s)) k =
          ∑ t : ι, ∑ s : ι,
            LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
              b.repr (H.rightMul (b t) (b s)) k)) := by
  have hcomm : ψ.comp H.homMap = H.homMap.comp ψ ↔
      LinearMap.toMatrix b b ψ * LinearMap.toMatrix b b H.homMap =
        LinearMap.toMatrix b b H.homMap * LinearMap.toMatrix b b ψ := by
    rw [← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b]
    exact (LinearMap.toMatrix b b).injective.eq_iff.symm
  rw [isQuadraticAlphaCentroid_iff]
  refine and_congr hcomm (and_congr ?_ ?_)
  · simp_rw [forall_and, basis_bilin_eq_bilin_iff b ψ H.homMap ψ ψ H.leftMul,
      basis_bilin_eq_bilin_iff b ψ ψ H.homMap ψ H.leftMul]
  · simp_rw [forall_and, basis_bilin_eq_bilin_iff b ψ H.homMap ψ ψ H.rightMul,
      basis_bilin_eq_bilin_iff b ψ ψ H.homMap ψ H.rightMul]

/-- Coordinate matrix characterization of `HomDialgebra.IsAlphaCentroid` on the standard
`Fin n`-coordinate module `Fin n → R` for `Matrix.toLin' M`. -/
theorem isAlphaCentroid_iff_matrix {n : ℕ} (H : HomDialgebra R (Fin n → R))
    (M : Matrix (Fin n) (Fin n) R) :
    H.IsAlphaCentroid (Matrix.toLin' M) ↔
      M * LinearMap.toMatrix' H.homMap = LinearMap.toMatrix' H.homMap * M ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n, M k t * H.leftMul (Pi.single i 1) (Pi.single j 1) t =
          ∑ t : Fin n, ∑ s : Fin n,
            M t i * LinearMap.toMatrix' H.homMap s j *
              H.leftMul (Pi.single t 1) (Pi.single s 1) k) ∧
        (∑ t : Fin n, M k t * H.leftMul (Pi.single i 1) (Pi.single j 1) t =
          ∑ t : Fin n, ∑ s : Fin n,
            LinearMap.toMatrix' H.homMap t i * M s j *
              H.leftMul (Pi.single t 1) (Pi.single s 1) k)) ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n, M k t * H.rightMul (Pi.single i 1) (Pi.single j 1) t =
          ∑ t : Fin n, ∑ s : Fin n,
            M t i * LinearMap.toMatrix' H.homMap s j *
              H.rightMul (Pi.single t 1) (Pi.single s 1) k) ∧
        (∑ t : Fin n, M k t * H.rightMul (Pi.single i 1) (Pi.single j 1) t =
          ∑ t : Fin n, ∑ s : Fin n,
            LinearMap.toMatrix' H.homMap t i * M s j *
              H.rightMul (Pi.single t 1) (Pi.single s 1) k)) := by
  simpa [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin, Pi.basisFun_apply,
    Pi.basisFun_repr] using
    H.isAlphaCentroid_iff_basis_matrix (Pi.basisFun R (Fin n)) (Matrix.toLin' M)

/-- Coordinate matrix characterization of `HomDialgebra.IsQuadraticAlphaCentroid` on the standard
`Fin n`-coordinate module `Fin n → R` for `Matrix.toLin' M`. -/
theorem isQuadraticAlphaCentroid_iff_matrix {n : ℕ} (H : HomDialgebra R (Fin n → R))
    (M : Matrix (Fin n) (Fin n) R) :
    H.IsQuadraticAlphaCentroid (Matrix.toLin' M) ↔
      M * LinearMap.toMatrix' H.homMap = LinearMap.toMatrix' H.homMap * M ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n, ∑ s : Fin n,
            M t i * LinearMap.toMatrix' H.homMap s j *
              H.leftMul (Pi.single t 1) (Pi.single s 1) k =
          ∑ t : Fin n, ∑ s : Fin n,
            M t i * M s j * H.leftMul (Pi.single t 1) (Pi.single s 1) k) ∧
        (∑ t : Fin n, ∑ s : Fin n,
            M t i * M s j * H.leftMul (Pi.single t 1) (Pi.single s 1) k =
          ∑ t : Fin n, ∑ s : Fin n,
            LinearMap.toMatrix' H.homMap t i * M s j *
              H.leftMul (Pi.single t 1) (Pi.single s 1) k)) ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n, ∑ s : Fin n,
            M t i * LinearMap.toMatrix' H.homMap s j *
              H.rightMul (Pi.single t 1) (Pi.single s 1) k =
          ∑ t : Fin n, ∑ s : Fin n,
            M t i * M s j * H.rightMul (Pi.single t 1) (Pi.single s 1) k) ∧
        (∑ t : Fin n, ∑ s : Fin n,
            M t i * M s j * H.rightMul (Pi.single t 1) (Pi.single s 1) k =
          ∑ t : Fin n, ∑ s : Fin n,
            LinearMap.toMatrix' H.homMap t i * M s j *
              H.rightMul (Pi.single t 1) (Pi.single s 1) k)) := by
  simpa [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin, Pi.basisFun_apply,
    Pi.basisFun_repr] using
    H.isQuadraticAlphaCentroid_iff_basis_matrix (Pi.basisFun R (Fin n)) (Matrix.toLin' M)

end HomDialgebra
end BasisMatrixCharacterization

/-! ### 6. Concrete witnesses on `Prod.projDialgebra` -/

section ProjCentroidWitnesses
variable {R : Type*} [CommRing R]
namespace HomDialgebra

/-- The twisted center of `(Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra` is trivial. -/
theorem homCenter_projDialgebra :
    (Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra.homCenter = ⊥ := by
  ext x
  simp only [mem_homCenter_iff, Submodule.mem_bot]
  constructor
  · intro hx
    have h1 := (hx (1, 0)).1
    simp only [Dialgebra.toHomDialgebra_leftMul, Dialgebra.toHomDialgebra_homMap,
      LinearMap.id_apply, Prod.projDialgebra_leftMul_apply, mul_one] at h1
    exact h1
  · rintro rfl y
    simp

/-- Over a nontrivial commutative ring $R$, the shear derivation `Prod.projShearDerivation` is not
an $\alpha$-centroid of `(Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra`. -/
theorem not_isAlphaCentroid_projShearDerivation [Nontrivial R] :
    ¬ (Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra.IsAlphaCentroid
      Prod.projShearDerivation := by
  intro h
  have h1 := congrArg Prod.snd (h.map_leftMul_right (0, 1) (1, 0))
  simp only [Dialgebra.toHomDialgebra_leftMul, Dialgebra.toHomDialgebra_homMap,
    LinearMap.id_apply, Prod.projDialgebra_leftMul_apply, Prod.projShearDerivation_apply,
    mul_one, sub_zero, mul_zero] at h1
  exact one_ne_zero h1

end HomDialgebra
end ProjCentroidWitnesses
