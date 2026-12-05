module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Spherical Vector Uniqueness, Satake Polynomials, and Casselman C-Functions

This module develops the algebraic theory of unramified spherical vectors in principal series
representations, reciprocal Satake polynomials and their Weyl-orbit uniqueness, symmetric spherical
Hecke eigenvalues, normalized Borel modulus twists, and the Casselman-Macdonald regular Weyl-orbit
c-function identities following W. Casselman (1980, Compositio Mathematica 40, 387-406, Proposition
2.4 and Theorem 3.1), I. N. Bernstein and A. V. Zelevinsky (1977, Annales Scientifiques de l'Ecole
Normale Superieure (4) 10, 441-472), I. Satake (1963), and I. G. Macdonald (1971).

1. **Group Iwasawa decompositions and spherical multiplicity one**:
   Under G = B * U, left (B, psi)-equivariant and right U-invariant functions form a K-submodule of
   G -> K. Over a field K, ramification on B cap U annihilates all spherical vectors, while
   unramifiedness yields a canonical normalized spherical vector and an explicit K-linear
   equivalence onto K via evaluation at 1.
2. **Reciprocal Satake polynomials and Weyl-orbit uniqueness**:
   The reciprocal Satake polynomial prod_j (1 - alpha_j X) and monic reversed Hecke polynomial
   prod_j (X - alpha_j) are Perm (Fin n)-invariant and linked by antidiagonal reversal. Over any
   field K, non-vanishing Satake families have equal reciprocal Satake polynomials iff they lie in
   the same Perm (Fin n) Weyl orbit, and across arbitrary ranks Satake equality recovers n.
3. **Spherical Hecke eigenvalues, Borel modulus twists, and Casselman-Macdonald c-functions**:
   Matching Satake polynomials force equal power sums, elementary symmetric eigenvalues, and central
   characters. Half-sum Borel twists preserve central characters, and Weyl-summing the normalized
   Casselman c-function yields 1 + q^{-1} in rank 2 and (1 + q^{-1})(1 + q^{-1} + q^{-2}) in rank 3.
4. **Concrete matrix realizations and sharpness counterexamples**:
   Global factorization GL_2(Q) = B_2(Q) * GL_2(Z), unramified 1-dimensional and ramified trivial
   spherical submodules, rank-2/3 examples, and sharpness counterexamples.
-/

@[expose] public section

open scoped BigOperators

namespace RepresentationTheory.PAdicGroups.SphericalVectorUnique

/-! ### 1. Group Iwasawa Factorization and Spherical Vector Multiplicity One -/

/-- The Iwasawa intersection subgroup B cap U of a Borel subgroup B and compact subgroup U. -/
def iwasawaInter {G : Type*} [Group G] (B U : Subgroup G) : Subgroup G := B ⊓ U

/-- Membership in the Iwasawa intersection subgroup holds iff the element lies in both B and U. -/
@[scoped simp]
theorem mem_iwasawaInter {G : Type*} [Group G] {B U : Subgroup G} {g : G} :
    g ∈ iwasawaInter B U ↔ g ∈ B ∧ g ∈ U := Iff.rfl

/-- The Iwasawa intersection subgroup is contained in the left Borel factor B. -/
theorem iwasawaInter_le_left {G : Type*} [Group G] (B U : Subgroup G) :
    iwasawaInter B U ≤ B := inf_le_left

/-- The Iwasawa intersection subgroup is contained in the right compact factor U. -/
theorem iwasawaInter_le_right {G : Type*} [Group G] (B U : Subgroup G) :
    iwasawaInter B U ≤ U := inf_le_right

/-- Group Iwasawa factorization predicate asserting G = B * U. -/
def IsIwasawaFactor {G : Type*} [Group G] (B U : Subgroup G) : Prop :=
  ∀ g : G, ∃ b ∈ B, ∃ u ∈ U, g = b * u

/-- Any subgroup B paired with the full ambient group satisfies the Iwasawa factorization. -/
theorem isIwasawaFactor_top_right {G : Type*} [Group G] (B : Subgroup G) :
    IsIwasawaFactor B ⊤ :=
  fun g => ⟨1, B.one_mem, g, Subgroup.mem_top g, (one_mul g).symm⟩

/-- Any two Iwasawa factorizations b1 * u1 = b2 * u2 differ by b1^{-1} * b2 in B cap U. -/
theorem inv_mul_mem_iwasawaInter {G : Type*} [Group G] {B U : Subgroup G}
    {b₁ b₂ u₁ u₂ : G} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (heq : b₁ * u₁ = b₂ * u₂) :
    b₁⁻¹ * b₂ ∈ iwasawaInter B U := by
  rw [mem_iwasawaInter]
  refine ⟨B.mul_mem (B.inv_mem hb₁) hb₂, ?_⟩
  have hrel : b₁⁻¹ * b₂ = u₁ * u₂⁻¹ := by
    calc b₁⁻¹ * b₂
        = b₁⁻¹ * (b₂ * u₂) * u₂⁻¹ := by group
      _ = b₁⁻¹ * (b₁ * u₁) * u₂⁻¹ := by rw [heq]
      _ = u₁ * u₂⁻¹ := by group
  rw [hrel]
  exact U.mul_mem hu₁ (U.inv_mem hu₂)

/-- An Iwasawa decomposition G = B * U symmetrically induces G = U * B by inversion. -/
theorem iwasawa_reverse_factor {G : Type*} [Group G] {B U : Subgroup G}
    (hIw : IsIwasawaFactor B U) (g : G) :
    ∃ u ∈ U, ∃ b ∈ B, g = u * b := by
  rcases hIw g⁻¹ with ⟨b, hb, u, hu, hinv⟩
  refine ⟨u⁻¹, U.inv_mem hu, b⁻¹, B.inv_mem hb, ?_⟩
  rw [← inv_inv g, hinv, mul_inv_rev]

/-- Unramifiedness of a Borel character psi : B ->* K^x relative to U (trivial on B cap U). -/
def IsUnramifiedOn {G K : Type*} [Group G] [CommRing K] (B U : Subgroup G)
    (ψ : B →* Kˣ) : Prop :=
  ∀ (g : G) (hb : g ∈ B), g ∈ U → ψ ⟨g, hb⟩ = 1

/-- The trivial Borel character is unramified relative to every subgroup U. -/
theorem isUnramifiedOn_one {G K : Type*} [Group G] [CommRing K] (B U : Subgroup G) :
    IsUnramifiedOn B U (1 : B →* Kˣ) := fun _ _ _ => rfl

/-- Well-definedness of an unramified Borel character across Iwasawa factorizations
b1 * u1 = b2 * u2 (Casselman 1980, Proposition 2.4). -/
theorem iwasawa_char_unique {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hUnram : IsUnramifiedOn B U ψ)
    {b₁ b₂ u₁ u₂ : G} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (heq : b₁ * u₁ = b₂ * u₂) : ψ ⟨b₁, hb₁⟩ = ψ ⟨b₂, hb₂⟩ := by
  rcases mem_iwasawaInter.mp (inv_mul_mem_iwasawaInter hb₁ hb₂ hu₁ hu₂ heq) with ⟨hB, hU⟩
  have hsub : (⟨b₁, hb₁⟩⁻¹ * ⟨b₂, hb₂⟩ : B) = ⟨b₁⁻¹ * b₂, hB⟩ := rfl
  have hmul : (ψ ⟨b₁, hb₁⟩)⁻¹ * ψ ⟨b₂, hb₂⟩ = 1 := by
    rw [← map_inv, ← map_mul, hsub, hUnram (b₁⁻¹ * b₂) hB hU]
  exact inv_mul_eq_one.mp hmul

/-- Predicate for a (B, psi)-left-equivariant, U-right-invariant spherical function f : G -> K. -/
def IsSphericalFunc {G K : Type*} [Group G] [CommRing K] (B U : Subgroup G)
    (ψ : B →* Kˣ) (f : G → K) : Prop :=
  (∀ (b : B) (g : G), f ((b : G) * g) = (ψ b : K) * f g) ∧
    (∀ (g : G) (u : U), f (g * (u : G)) = f g)

/-- The identically zero function is always a spherical function. -/
theorem isSphericalFunc_zero {G K : Type*} [Group G] [CommRing K] (B U : Subgroup G)
    (ψ : B →* Kˣ) : IsSphericalFunc B U ψ (0 : G → K) := ⟨fun _ _ => by simp, fun _ _ => rfl⟩

/-- Pointwise addition preserves spherical functions. -/
theorem isSphericalFunc_add {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} {f₁ f₂ : G → K}
    (hf₁ : IsSphericalFunc B U ψ f₁) (hf₂ : IsSphericalFunc B U ψ f₂) :
    IsSphericalFunc B U ψ (f₁ + f₂) :=
  ⟨fun b g => by simp only [Pi.add_apply, hf₁.1 b g, hf₂.1 b g, mul_add],
    fun g u => by simp only [Pi.add_apply, hf₁.2 g u, hf₂.2 g u]⟩

/-- Scalar multiplication by elements of K preserves spherical functions. -/
theorem isSphericalFunc_smul {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (c : K) {f : G → K} (hf : IsSphericalFunc B U ψ f) :
    IsSphericalFunc B U ψ (c • f) := by
  refine ⟨fun b g => ?_, fun g u => by simp only [Pi.smul_apply, smul_eq_mul, hf.2 g u]⟩
  simp only [Pi.smul_apply, smul_eq_mul, hf.1 b g]
  ring

/-- Every spherical function f satisfies f(b * u) = psi(b) * f(1) on every product b * u. -/
theorem sphericalFunc_apply_mul {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} {f : G → K} (hf : IsSphericalFunc B U ψ f)
    {b u : G} (hb : b ∈ B) (hu : u ∈ U) : f (b * u) = (ψ ⟨b, hb⟩ : K) * f 1 :=
  (hf.2 b ⟨u, hu⟩).trans ((congrArg f (mul_one b).symm).trans (hf.1 ⟨b, hb⟩ 1))

/-- Under G = B * U, spherical functions agreeing at 1 are equal everywhere on G. -/
theorem sphericalFunc_ext_one {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) {f₁ f₂ : G → K}
    (hf₁ : IsSphericalFunc B U ψ f₁) (hf₂ : IsSphericalFunc B U ψ f₂) (hone : f₁ 1 = f₂ 1) :
    f₁ = f₂ := by
  funext g
  rcases hIw g with ⟨b, hb, u, hu, rfl⟩
  rw [sphericalFunc_apply_mul hf₁ hb hu, sphericalFunc_apply_mul hf₂ hb hu, hone]

/-- Over a field K, if psi is ramified on B cap U, every spherical function vanishes at 1. -/
theorem eval_one_eq_zero_ramified {G K : Type*} [Group G] [Field K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hRam : ¬ IsUnramifiedOn B U ψ) {f : G → K}
    (hf : IsSphericalFunc B U ψ f) : f 1 = 0 := by
  unfold IsUnramifiedOn at hRam
  push Not at hRam
  rcases hRam with ⟨g, hb, hu, hne⟩
  have hleft : f g = (ψ ⟨g, hb⟩ : K) * f 1 := (congrArg f (mul_one g).symm).trans (hf.1 ⟨g, hb⟩ 1)
  have hright : f g = f 1 := (congrArg f (one_mul g).symm).trans (hf.2 1 ⟨g, hu⟩)
  have hdiff : ((ψ ⟨g, hb⟩ : K) - 1) * f 1 = 0 := by
    calc ((ψ ⟨g, hb⟩ : K) - 1) * f 1 = (ψ ⟨g, hb⟩ : K) * f 1 - f 1 := by ring
      _ = f g - f 1 := by rw [← hleft]
      _ = 0 := sub_eq_zero.mpr hright
  exact (mul_eq_zero.mp hdiff).resolve_left (fun hsub => hne (Units.ext (sub_eq_zero.mp hsub)))

/-- Ramified spherical annihilation: under G = B * U over a field K, if psi is non-trivial on
B cap U, every spherical function vanishes identically on G. -/
theorem sphericalFunc_eq_zero_ramified {G K : Type*} [Group G] [Field K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hRam : ¬ IsUnramifiedOn B U ψ)
    {f : G → K} (hf : IsSphericalFunc B U ψ f) : f = 0 :=
  sphericalFunc_ext_one hIw hf (isSphericalFunc_zero B U ψ) (eval_one_eq_zero_ramified hRam hf)

/-- The K-submodule of U-spherical vectors in the space induced from (B, psi). -/
def sphericalSubmodule {G K : Type*} [Group G] [CommRing K] (B U : Subgroup G)
    (ψ : B →* Kˣ) : Submodule K (G → K) where
  carrier := {f : G → K | IsSphericalFunc B U ψ f}
  zero_mem' := isSphericalFunc_zero B U ψ
  add_mem' hf₁ hf₂ := isSphericalFunc_add hf₁ hf₂
  smul_mem' c _ hf := isSphericalFunc_smul c hf

/-- Membership in sphericalSubmodule is equivalent to IsSphericalFunc. -/
@[scoped simp]
theorem mem_sphericalSubmodule {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} {f : G → K} :
    f ∈ sphericalSubmodule B U ψ ↔ IsSphericalFunc B U ψ f := Iff.rfl

/-- Over a field K, when G = B * U and psi is ramified on B cap U, sphericalSubmodule vanishes. -/
theorem sphericalSubmodule_eq_bot {G K : Type*} [Group G] [Field K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hRam : ¬ IsUnramifiedOn B U ψ) :
    sphericalSubmodule B U ψ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro _ hf
  exact sphericalFunc_eq_zero_ramified hIw hRam hf

/-- The canonical normalized spherical vector phi_0 : G -> K sending g = b * u to psi(b). -/
noncomputable def normalizedSpherical {G K : Type*} [Group G] [CommRing K]
    {B U : Subgroup G} (hIw : IsIwasawaFactor B U) (ψ : B →* Kˣ) (g : G) : K :=
  (ψ ⟨Classical.choose (hIw g), (Classical.choose_spec (hIw g)).1⟩ : K)

/-- For an unramified Borel character psi, normalizedSpherical evaluates to psi(b) on b * u. -/
theorem normalizedSpherical_mul {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ)
    {b u : G} (hb : b ∈ B) (hu : u ∈ U) :
    normalizedSpherical hIw ψ (b * u) = (ψ ⟨b, hb⟩ : K) := by
  unfold normalizedSpherical
  set b₀ := Classical.choose (hIw (b * u))
  have hb₀ : b₀ ∈ B := (Classical.choose_spec (hIw (b * u))).1
  rcases (Classical.choose_spec (hIw (b * u))).2 with ⟨u₀, hu₀, hfac⟩
  exact congrArg (fun x : Kˣ => (x : K)) (iwasawa_char_unique hUnram hb₀ hb hu₀ hu hfac.symm)

/-- The canonical normalized spherical vector takes the value 1 at 1. -/
@[scoped simp]
theorem normalizedSpherical_one {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ) :
    normalizedSpherical hIw ψ 1 = 1 := by
  have hmul := normalizedSpherical_mul hIw hUnram B.one_mem U.one_mem
  rw [mul_one] at hmul
  have hone : (⟨1, B.one_mem⟩ : B) = 1 := rfl
  rw [hmul, hone, map_one, Units.val_one]

/-- When psi is unramified on B cap U, normalizedSpherical is a spherical function. -/
theorem isSphericalFunc_normalized {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ) :
    IsSphericalFunc B U ψ (normalizedSpherical hIw ψ) := by
  refine ⟨fun b g => ?_, fun g u => ?_⟩
  · rcases hIw g with ⟨b₀, hb₀, u₀, hu₀, rfl⟩
    have hmem : (b : G) * b₀ ∈ B := B.mul_mem b.2 hb₀
    rw [← mul_assoc (b : G) b₀ u₀, normalizedSpherical_mul hIw hUnram hmem hu₀,
      normalizedSpherical_mul hIw hUnram hb₀ hu₀]
    have hsub : (⟨(b : G) * b₀, hmem⟩ : B) = b * ⟨b₀, hb₀⟩ := rfl
    rw [hsub, map_mul, Units.val_mul]
  · rcases hIw g with ⟨b₀, hb₀, u₀, hu₀, rfl⟩
    have hmem : u₀ * (u : G) ∈ U := U.mul_mem hu₀ u.2
    rw [mul_assoc b₀ u₀ (u : G), normalizedSpherical_mul hIw hUnram hb₀ hmem,
      normalizedSpherical_mul hIw hUnram hb₀ hu₀]

/-- The canonical normalized spherical vector belongs to sphericalSubmodule. -/
theorem mem_spherical_normalized {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ) :
    normalizedSpherical hIw ψ ∈ sphericalSubmodule B U ψ :=
  isSphericalFunc_normalized hIw hUnram

/-- Every spherical vector f equals f(1) times normalizedSpherical. -/
theorem eq_smul_normalizedSpherical {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ)
    {f : G → K} (hf : f ∈ sphericalSubmodule B U ψ) :
    f = (f 1) • normalizedSpherical hIw ψ := by
  apply sphericalFunc_ext_one hIw hf
    (isSphericalFunc_smul (f 1) (isSphericalFunc_normalized hIw hUnram))
  simp [normalizedSpherical_one hIw hUnram]

/-- Canonical K-linear equivalence from the unramified spherical submodule onto K given by
evaluation at 1 (Casselman 1980, Proposition 2.4). -/
noncomputable def sphericalEvalEquiv {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ) :
    sphericalSubmodule B U ψ ≃ₗ[K] K where
  toFun f := f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c • normalizedSpherical hIw ψ,
    Submodule.smul_mem (sphericalSubmodule B U ψ) c (mem_spherical_normalized hIw hUnram)⟩
  left_inv f := Subtype.ext (eq_smul_normalizedSpherical hIw hUnram f.2).symm
  right_inv c := by
    change (c • normalizedSpherical hIw ψ) 1 = c
    simp [normalizedSpherical_one hIw hUnram]

/-- Evaluation of sphericalEvalEquiv on a spherical vector returns its value at 1. -/
@[scoped simp]
theorem sphericalEvalEquiv_apply {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ)
    (f : sphericalSubmodule B U ψ) :
    sphericalEvalEquiv hIw hUnram f = f.1 1 := rfl

/-- The inverse of sphericalEvalEquiv sends c in K to a spherical function evaluating to c at 1. -/
@[scoped simp]
theorem sphericalEvalEquiv_symm_one {G K : Type*} [Group G] [CommRing K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) (hUnram : IsUnramifiedOn B U ψ) (c : K) :
    ((sphericalEvalEquiv hIw hUnram).symm c).1 1 = c :=
  (sphericalEvalEquiv hIw hUnram).apply_symm_apply c

/-- Casselman's spherical dichotomy over a field K: under G = B * U, sphericalSubmodule contains a
nonzero vector iff psi is unramified on B cap U. -/
theorem unramified_iff_nontrivial {G K : Type*} [Group G] [Field K] {B U : Subgroup G}
    {ψ : B →* Kˣ} (hIw : IsIwasawaFactor B U) :
    IsUnramifiedOn B U ψ ↔ ∃ f ∈ sphericalSubmodule B U ψ, f ≠ 0 := by
  refine ⟨fun hUnram => ⟨normalizedSpherical hIw ψ, mem_spherical_normalized hIw hUnram, ?_⟩, ?_⟩
  · intro hzero
    have hone := normalizedSpherical_one hIw hUnram
    rw [hzero] at hone
    exact zero_ne_one hone
  · rintro ⟨f, hf, hne⟩
    by_contra hRam
    exact hne (sphericalFunc_eq_zero_ramified hIw hRam hf)

/-- Unramified torus character on the valuation cocharacter lattice Z^n sending m to
prod_j alpha_j^{m_j}. -/
def latticeTorusChar {n : ℕ} {K : Type*} [CommRing K] (α : Fin n → Kˣ) :
    Multiplicative (Fin n → ℤ) →* Kˣ where
  toFun m := ∏ j : Fin n, (α j) ^ (Multiplicative.toAdd m j)
  map_one' := by simp
  map_mul' _ _ := by simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Explicit product formula for latticeTorusChar on a valuation exponent vector. -/
@[scoped simp]
theorem latticeTorusChar_apply {n : ℕ} {K : Type*} [CommRing K] (α : Fin n → Kˣ)
    (m : Multiplicative (Fin n → ℤ)) :
    latticeTorusChar α m = ∏ j : Fin n, (α j) ^ (Multiplicative.toAdd m j) := rfl

/-- Pulling back latticeTorusChar along any valuation map B ->* Multiplicative (Fin n -> Z)
trivial on B cap U produces an unramified Borel character. -/
theorem isUnramifiedOn_latticeComp {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    {B U : Subgroup G} (α : Fin n → Kˣ) (valHom : B →* Multiplicative (Fin n → ℤ))
    (hker : ∀ (g : G) (hb : g ∈ B), g ∈ U → valHom ⟨g, hb⟩ = 1) :
    IsUnramifiedOn B U ((latticeTorusChar α).comp valHom) := by
  intro g hb hu
  simp only [MonoidHom.comp_apply, hker g hb hu, map_one]

/-! ### 2. Unramified Satake Polynomials and Exact Weyl-Orbit Uniqueness -/

/-- Weyl-group Perm (Fin n) orbit equivalence between rank-n Satake parameter families. -/
def WeylOrbitRel {n : ℕ} {R : Type*} (α β : Fin n → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, α (σ j) = β j

/-- Weyl-orbit equivalence is reflexive. -/
theorem weylOrbitRel_refl {n : ℕ} {R : Type*} (α : Fin n → R) : WeylOrbitRel α α :=
  ⟨1, fun _ => rfl⟩

/-- Weyl-orbit equivalence is symmetric. -/
theorem weylOrbitRel_symm {n : ℕ} {R : Type*} {α β : Fin n → R} (h : WeylOrbitRel α β) :
    WeylOrbitRel β α := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ.symm, fun j => ?_⟩
  have h1 := hσ (σ.symm j)
  rw [Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- Weyl-orbit equivalence is transitive. -/
theorem weylOrbitRel_trans {n : ℕ} {R : Type*} {α β γ : Fin n → R}
    (h₁ : WeylOrbitRel α β) (h₂ : WeylOrbitRel β γ) : WeylOrbitRel α γ := by
  rcases h₁ with ⟨σ₁, hσ₁⟩
  rcases h₂ with ⟨σ₂, hσ₂⟩
  refine ⟨σ₂.trans σ₁, fun j => ?_⟩
  change α (σ₁ (σ₂ j)) = γ j
  rw [hσ₁ (σ₂ j), hσ₂ j]

/-- The reciprocal unramified Satake polynomial P(alpha, X) = prod_j (1 - alpha_j X) in R[X]. -/
noncomputable def satakePoly {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : Polynomial R :=
  ∏ j : Fin n, (1 - Polynomial.C (α j) * Polynomial.X)

/-- Evaluating the reciprocal unramified Satake polynomial at X = 0 always gives 1. -/
@[scoped simp]
theorem satakePoly_eval_zero {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    (satakePoly α).eval 0 = 1 := by
  unfold satakePoly
  rw [Polynomial.eval_prod]
  simp

/-- The constant term (degree-0 coefficient) of satakePoly is 1. -/
theorem satakePoly_coeff_zero {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    (satakePoly α).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact satakePoly_eval_zero α

/-- Weyl-group Perm (Fin n) invariance of the reciprocal Satake polynomial. -/
theorem satakePoly_perm {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) : satakePoly (fun j => α (σ j)) = satakePoly α :=
  Equiv.prod_comp σ (fun i => 1 - Polynomial.C (α i) * Polynomial.X)

/-- Weyl-equivalent Satake parameter families have identical reciprocal Satake polynomials. -/
theorem satakePoly_eq_of_orbit {n : ℕ} {R : Type*} [CommRing R] {α β : Fin n → R}
    (h : WeylOrbitRel α β) : satakePoly α = satakePoly β := by
  rcases h with ⟨σ, hσ⟩
  rw [← funext hσ, satakePoly_perm]

/-- The monic reversed Hecke polynomial prod_j (X - alpha_j) in R[X]. -/
noncomputable def reversedSatakePoly {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    Polynomial R :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))

/-- The reversed Hecke polynomial reversedSatakePoly is always monic. -/
theorem reversedSatakePoly_monic {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    (reversedSatakePoly α).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ (fun j _ => Polynomial.monic_X_sub_C (α j))

/-- Weyl-group Perm (Fin n) invariance of the monic reversed Hecke polynomial. -/
theorem reversedSatakePoly_perm {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    reversedSatakePoly (fun j => α (σ j)) = reversedSatakePoly α :=
  Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (α i))

/-- Exact reciprocal evaluation compatibility between reversedSatakePoly and satakePoly at any
nonzero field element t. -/
theorem reversedSatakePoly_eval_inv {n : ℕ} {K : Type*} [Field K] (α : Fin n → K)
    {t : K} (ht : t ≠ 0) :
    (reversedSatakePoly α).eval t = t ^ n * (satakePoly α).eval t⁻¹ := by
  unfold reversedSatakePoly satakePoly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hpow : t ^ n = ∏ _j : Fin n, t := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_mul]
  calc t - α j
      = t - α j * (t * t⁻¹) := by rw [mul_inv_cancel₀ ht, mul_one]
    _ = t * (1 - α j * t⁻¹) := by ring

private theorem coeffFinsetSum {n : ℕ} {R : Type*} [CommRing R]
    (u : Finset (Finset (Fin n))) (g : Finset (Fin n) → Polynomial R) (r : ℕ) :
    (∑ i ∈ u, g i).coeff r = ∑ i ∈ u, (g i).coeff r := by
  refine Finset.induction_on u (by simp) (fun a s ha ih => ?_)
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem satakePowersetExp {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    satakePoly α = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      Polynomial.C ((-1 : R) ^ s.card * ∏ j ∈ s, α j) * Polynomial.X ^ s.card := by
  unfold satakePoly
  simp_rw [show ∀ j : Fin n, (1 : Polynomial R) - Polynomial.C (α j) * Polynomial.X =
    1 + (-(Polynomial.C (α j) * Polynomial.X)) from fun _ => sub_eq_add_neg _ _,
    Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun s _ => Finset.induction_on s (by simp) ?_)
  intro a u ha ih
  rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha,
    Finset.prod_insert ha, pow_succ, pow_succ]
  simp only [map_mul, map_neg, map_one]
  ring

/-- Antidiagonal degree-d reciprocal polynomial reversal sum_{(u, v) in antidiagonal d} p_u X^v. -/
noncomputable def polyRecipRev (d : ℕ) {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial R :=
  ∑ uv ∈ Finset.antidiagonal d, Polynomial.C (p.coeff uv.1) * Polynomial.X ^ uv.2

/-- Exact coefficient-level polynomial reversal identity over any commutative ring: applying
polyRecipRev n to satakePoly alpha yields reversedSatakePoly alpha. -/
theorem polyRecipRev_satakePoly {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    polyRecipRev n (satakePoly α) = reversedSatakePoly α := by
  have hexpR : reversedSatakePoly α =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        Polynomial.C ((-1 : R) ^ s.card * ∏ j ∈ s, α j) *
          Polynomial.X ^ ((Finset.univ : Finset (Fin n)) \ s).card := by
    unfold reversedSatakePoly
    simp_rw [show ∀ j : Fin n, Polynomial.X - Polynomial.C (α j) =
      (-Polynomial.C (α j)) + Polynomial.X from fun _ => sub_eq_neg_add _ _, Finset.prod_add]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hX : ∏ _j ∈ (Finset.univ : Finset (Fin n)) \ s, (Polynomial.X : Polynomial R) =
        Polynomial.X ^ ((Finset.univ : Finset (Fin n)) \ s).card := by simp
    have hC : ∏ j ∈ s, (-Polynomial.C (α j)) =
        Polynomial.C ((-1 : R) ^ s.card * ∏ j ∈ s, α j) := by
      refine Finset.induction_on s (by simp) (fun a u ha ih => ?_)
      rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha,
        Finset.prod_insert ha, pow_succ]
      simp only [map_mul, map_neg, map_one]
      ring
    rw [hC, hX]
  unfold polyRecipRev
  rw [satakePowersetExp α, hexpR]
  have hlin : ∀ uv ∈ Finset.antidiagonal n,
      Polynomial.C ((∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        Polynomial.C ((-1 : R) ^ s.card * ∏ j ∈ s, α j) * Polynomial.X ^ s.card).coeff uv.1) *
          Polynomial.X ^ uv.2 =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        if s.card = uv.1 then
          Polynomial.C ((-1 : R) ^ s.card * ∏ j ∈ s, α j) * Polynomial.X ^ uv.2 else 0 := by
    intro uv _
    rw [coeffFinsetSum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hcard : uv.1 = s.card
    · rw [hcard]
      simp
    · simp [hcard, Ne.symm hcard]
  rw [Finset.sum_congr rfl hlin, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hsum_card : s.card + ((Finset.univ : Finset (Fin n)) \ s).card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [Finset.sum_eq_single (s.card, ((Finset.univ : Finset (Fin n)) \ s).card)]
  · simp
  · intro uv huv hne
    by_cases hc : s.card = uv.1
    · exfalso
      apply hne
      ext
      · exact hc.symm
      · have huv_sum := Finset.mem_antidiagonal.mp huv
        omega
    · simp [hc]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr hsum_card))

private theorem finsetMapPerm {n : ℕ} {K : Type*} :
    ∀ (s t : Finset (Fin n)) (α β : Fin n → K), s.val.map α = t.val.map β →
      ∃ e : ↥s ≃ ↥t, ∀ x : ↥s, α x.1 = β (e x).1 := by
  intro s
  refine Finset.induction_on s (fun t α β hmap => ?_) (fun a s ha ih t α β hmap => ?_)
  · have ht0 : t.val.map β = 0 := by simpa using hmap.symm
    have hte : t = ∅ := by rwa [Multiset.map_eq_zero, Finset.val_eq_zero] at ht0
    subst hte
    exact ⟨Equiv.refl _, fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
  · have hcons : α a ::ₘ s.val.map α = t.val.map β := by
      simpa [Finset.insert_val_of_notMem ha] using hmap
    have hmem : α a ∈ t.val.map β := hcons ▸ Multiset.mem_cons_self (α a) _
    rcases Multiset.mem_map.mp hmem with ⟨b, hb_val, hba⟩
    have hb : b ∈ t := hb_val
    have ht_ins : insert b (t.erase b) = t := Finset.insert_erase hb
    have hb_not : b ∉ t.erase b := Finset.notMem_erase b t
    have ht_cons : t.val.map β = α a ::ₘ (t.erase b).val.map β := by
      conv_lhs => rw [← ht_ins]
      rw [Finset.insert_val_of_notMem hb_not, Multiset.map_cons, hba]
    have htail : s.val.map α = (t.erase b).val.map β :=
      (Multiset.cons_inj_right (α a)).mp (hcons.trans ht_cons)
    rcases ih (t.erase b) α β htail with ⟨e', he'⟩
    let eInsL := Finset.subtypeInsertEquivOption ha
    let eInsR := Finset.subtypeInsertEquivOption hb_not
    let eCast : ↥(insert b (t.erase b)) ≃ ↥t := Equiv.subtypeEquivRight (fun _ => by rw [ht_ins])
    let e := eInsL.trans ((Equiv.optionCongr e').trans (eInsR.symm.trans eCast))
    refine ⟨e, fun ⟨xval, hxmem⟩ => ?_⟩
    by_cases hxa : xval = a
    · subst hxa
      have he_app : (e ⟨xval, hxmem⟩).1 = b := by
        simp [e, eInsL, eInsR, eCast, Finset.subtypeInsertEquivOption]
      exact he_app.symm ▸ hba.symm
    · have hxs : xval ∈ s := (Finset.mem_insert.mp hxmem).resolve_left hxa
      have he_app : (e ⟨xval, hxmem⟩).1 = (e' ⟨xval, hxs⟩).1 := by
        simp [e, eInsL, eInsR, eCast, Finset.subtypeInsertEquivOption, hxa]
      exact he_app ▸ he' ⟨xval, hxs⟩

private theorem rootsProdLinear {K : Type*} [Field K] :
    ∀ (m : Multiset K), ((m.map fun a => Polynomial.X - Polynomial.C a).prod).roots = m ∧
      (m.map fun a => Polynomial.X - Polynomial.C a).prod ≠ 0 := by
  intro m
  refine Multiset.induction_on m (by simp) (fun a s ih => ?_)
  have hmul : (Polynomial.X - Polynomial.C a) *
      (s.map fun b => Polynomial.X - Polynomial.C b).prod ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero a) ih.2
  refine ⟨?_, by simpa using hmul⟩
  rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hmul,
    Polynomial.roots_X_sub_C, ih.1, Multiset.singleton_add]

/-- For every nonzero Satake coordinate alpha_i, its reciprocal alpha_i^{-1} is a root of
satakePoly alpha. -/
theorem isRoot_inv_satakePoly {n : ℕ} {K : Type*} [Field K] (α : Fin n → K)
    {i : Fin n} (hαi : α i ≠ 0) : (satakePoly α).eval (α i)⁻¹ = 0 := by
  unfold satakePoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mul_inv_cancel₀ hαi])

/-- Over a field K, when every Satake coordinate alpha_j is nonzero, the root multiset of
satakePoly alpha equals the multiset of reciprocals alpha_j^{-1}. -/
theorem roots_satakePoly_eq_inv {n : ℕ} {K : Type*} [Field K]
    (α : Fin n → K) (hα : ∀ j : Fin n, α j ≠ 0) :
    (satakePoly α).roots = Finset.univ.val.map (fun j : Fin n => (α j)⁻¹) := by
  have hfac : ∀ j : Fin n, (1 : Polynomial K) - Polynomial.C (α j) * Polynomial.X =
      Polynomial.C (- α j) * (Polynomial.X - Polynomial.C (α j)⁻¹) := by
    intro j
    have hinv : Polynomial.C (α j) * Polynomial.C (α j)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (hα j), map_one]
    calc (1 : Polynomial K) - Polynomial.C (α j) * Polynomial.X
        = Polynomial.C (α j) * Polynomial.C (α j)⁻¹ - Polynomial.C (α j) * Polynomial.X := by
          rw [hinv]
      _ = Polynomial.C (- α j) * (Polynomial.X - Polynomial.C (α j)⁻¹) := by
          rw [map_neg]
          ring
  have hprod : satakePoly α = Polynomial.C (∏ j : Fin n, (- α j)) *
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)⁻¹) := by
    unfold satakePoly
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, map_prod]
  have hlead : (∏ j : Fin n, (- α j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => neg_ne_zero.mpr (hα j))
  rw [hprod, Polynomial.roots_C_mul _ hlead]
  have hm : (∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)⁻¹)) =
      ((Finset.univ.val.map (fun j : Fin n => (α j)⁻¹)).map
        (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hm]
  exact (rootsProdLinear _).1

/-- Core unramified Satake Weyl-orbit uniqueness theorem: over any field K, non-vanishing Satake
families alpha, beta : Fin n -> K have equal reciprocal Satake polynomials if and only if they lie
in the same Perm (Fin n) Weyl orbit (Satake 1963, Bernstein-Zelevinsky 1977). -/
theorem satakePoly_eq_iff_orbit {n : ℕ} {K : Type*} [Field K]
    {α β : Fin n → K} (hα : ∀ j : Fin n, α j ≠ 0) (hβ : ∀ j : Fin n, β j ≠ 0) :
    satakePoly α = satakePoly β ↔ WeylOrbitRel α β := by
  refine ⟨fun heq => ?_, satakePoly_eq_of_orbit⟩
  have hroots : Finset.univ.val.map (fun j : Fin n => (α j)⁻¹) =
      Finset.univ.val.map (fun j : Fin n => (β j)⁻¹) := by
    rw [← roots_satakePoly_eq_inv α hα, ← roots_satakePoly_eq_inv β hβ, heq]
  rcases finsetMapPerm Finset.univ Finset.univ
      (fun j : Fin n => (α j)⁻¹) (fun j : Fin n => (β j)⁻¹) hroots with ⟨e, he⟩
  let u : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  let τ : Equiv.Perm (Fin n) := u.symm.trans (e.trans u)
  refine ⟨τ.symm, fun j => ?_⟩
  have hinv_eq : (α (τ.symm j))⁻¹ = (β (τ (τ.symm j)))⁻¹ := he ⟨τ.symm j, Finset.mem_univ _⟩
  rw [Equiv.apply_symm_apply] at hinv_eq
  exact inv_inj.mp hinv_eq

/-- Explicit permutation formulation of unramified Satake Weyl-orbit uniqueness over a field K. -/
theorem satakePoly_eq_iff_perm {n : ℕ} {K : Type*} [Field K]
    {α β : Fin n → K} (hα : ∀ j : Fin n, α j ≠ 0) (hβ : ∀ j : Fin n, β j ≠ 0) :
    satakePoly α = satakePoly β ↔ ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, α (σ j) = β j :=
  satakePoly_eq_iff_orbit hα hβ

/-- Cross-rank Satake recovery: over any field K, if non-vanishing Satake tuples alpha : Fin m -> K
and beta : Fin n -> K have identical reciprocal Satake polynomials, their ranks m and n coincide. -/
theorem rank_eq_of_satakePoly_eq {m n : ℕ} {K : Type*} [Field K]
    {α : Fin m → K} {β : Fin n → K}
    (hα : ∀ i : Fin m, α i ≠ 0) (hβ : ∀ j : Fin n, β j ≠ 0) (heq : satakePoly α = satakePoly β) :
    m = n := by
  have hc : (satakePoly α).roots.card = (satakePoly β).roots.card := by rw [heq]
  rw [roots_satakePoly_eq_inv α hα, roots_satakePoly_eq_inv β hβ] at hc
  simpa using hc

/-! ### 3. Spherical Hecke Eigenvalues, Borel Modulus Twist, and Casselman C-Functions -/

/-- Pure-data unramified local place Satake configuration holding the residue field cardinality
q_v and the rank-n Satake parameter family. -/
structure UnramifiedParam (n : ℕ) (K : Type*) where
  /-- Cardinality q_v of the residue field O_{E_v} / p_{E_v} at an unramified local place. -/
  residueCard : ℕ
  /-- Unramified Satake Frobenius eigenvalues (alpha_0, ..., alpha_{n-1}) in K. -/
  satakeVal : Fin n → K

/-- Well-formedness predicate for an unramified local Satake configuration: residue cardinality
at least 2 and non-vanishing Satake eigenvalues. -/
def IsSatakePlace {n : ℕ} {K : Type*} [Zero K] (P : UnramifiedParam n K) : Prop :=
  2 ≤ P.residueCard ∧ ∀ j : Fin n, P.satakeVal j ≠ 0

/-- Degree-k Newton power-sum spherical Hecke eigenvalue sum_j alpha_j^k. -/
def heckePowerSum {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (α : Fin n → R) : R :=
  ∑ j : Fin n, (α j) ^ k

/-- Weyl-group Perm (Fin n) invariance of the degree-k power-sum spherical Hecke eigenvalue. -/
theorem heckePowerSum_perm {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) : heckePowerSum k (fun j => α (σ j)) = heckePowerSum k α :=
  Equiv.sum_comp σ (fun i => (α i) ^ k)

/-- Central / determinant spherical Hecke character prod_j alpha_j. -/
def heckeCentralDet {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : R :=
  ∏ j : Fin n, α j

/-- Weyl-group Perm (Fin n) invariance of the central determinant spherical Hecke character. -/
theorem heckeCentralDet_perm {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) : heckeCentralDet (fun j => α (σ j)) = heckeCentralDet α :=
  Equiv.prod_comp σ α

/-- Degree-r exterior-power elementary symmetric spherical Hecke eigenvalue e_r(alpha). -/
def heckeElemSym {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (α : Fin n → R) : R :=
  ∑ s ∈ Finset.powersetCard r Finset.univ, ∏ j ∈ s, α j

/-- Vieta's formula identifying the r-th coefficient of satakePoly alpha with (-1)^r times the
r-th exterior-power spherical Hecke eigenvalue e_r(alpha). -/
theorem satakePoly_coeff_elemSym {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) (r : ℕ) :
    (satakePoly α).coeff r = (-1 : R) ^ r * heckeElemSym r α := by
  rw [satakePowersetExp α, coeffFinsetSum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  unfold heckeElemSym
  rw [Finset.powersetCard_eq_filter, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases h : s.card = r
  · rw [h]
    simp
  · simp [h, Ne.symm h]

/-- The top degree-n elementary symmetric spherical Hecke eigenvalue equals heckeCentralDet. -/
theorem heckeElemSym_top_eq_det {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    heckeElemSym n α = heckeCentralDet α := by
  unfold heckeElemSym heckeCentralDet
  have hp : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    have h1 := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  rw [hp, Finset.sum_singleton]

/-- Spherical Hecke spectral rigidity: over any field K, matching reciprocal Satake polynomials on
non-vanishing Satake families force identical power-sum eigenvalues, elementary symmetric
eigenvalues, and central determinant characters. -/
theorem hecke_spectral_rigidity {n : ℕ} {K : Type*} [Field K]
    {α β : Fin n → K} (hα : ∀ j : Fin n, α j ≠ 0) (hβ : ∀ j : Fin n, β j ≠ 0)
    (heq : satakePoly α = satakePoly β) :
    (∀ k : ℕ, heckePowerSum k α = heckePowerSum k β) ∧
      (∀ r : ℕ, heckeElemSym r α = heckeElemSym r β) ∧
      heckeCentralDet α = heckeCentralDet β := by
  rcases (satakePoly_eq_iff_perm hα hβ).mp heq with ⟨σ, hσ⟩
  have hfun : (fun j => α (σ j)) = β := funext hσ
  refine ⟨fun k => ?_, fun r => ?_, ?_⟩
  · rw [← hfun, heckePowerSum_perm]
  · have hc : (satakePoly α).coeff r = (satakePoly β).coeff r := by rw [heq]
    rw [satakePoly_coeff_elemSym, satakePoly_coeff_elemSym] at hc
    exact mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1 : K) ≠ 0)) hc
  · rw [← hfun, heckeCentralDet_perm]

/-- Integer Weyl half-sum exponent (n - 1) - 2 j governing the Borel modular character twist. -/
def borelModulusExp (n : ℕ) (j : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (j.1 : ℤ)

/-- Order-reversing Weyl involution Fin.rev negates the Borel modulus exponent. -/
theorem borelModulusExp_rev {n : ℕ} (j : Fin n) :
    borelModulusExp n (Fin.rev j) = -borelModulusExp n j := by
  unfold borelModulusExp
  have hj : j.1 < n := j.2
  rw [Fin.val_rev]
  omega

/-- The sum of Borel modulus exponents across all torus coordinates vanishes identically. -/
theorem sum_borelModulusExp_zero (n : ℕ) : ∑ j : Fin n, borelModulusExp n j = 0 := by
  have hrev := (Equiv.sum_comp Fin.revPerm (borelModulusExp n)).symm
  simp only [Fin.revPerm_apply] at hrev
  have hneg : ∑ j : Fin n, borelModulusExp n (Fin.rev j) =
      -(∑ j : Fin n, borelModulusExp n j) := by
    simp_rw [borelModulusExp_rev, Finset.sum_neg_distrib]
  linarith

/-- Over any characteristic-zero field K, half of borelModulusExp n j equals (n - 1)/2 - j. -/
theorem borelModulusExp_half_cast {n : ℕ} {K : Type*} [Field K] [CharZero K] (j : Fin n) :
    (borelModulusExp n j : K) / 2 = ((n : K) - 1) / 2 - (j.1 : K) := by
  unfold borelModulusExp
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  push_cast
  field_simp [h2]

/-- Normalized Borel modulus twist sending coordinate j to qHalf^{(n - 1) - 2 j} * alpha_j. -/
def modulusTwist {n : ℕ} {K : Type*} [Field K] (qHalf : K) (α : Fin n → K) (j : Fin n) : K :=
  qHalf ^ borelModulusExp n j * α j

/-- Normalized Borel modulus twisting preserves heckeCentralDet whenever qHalf != 0. -/
theorem det_modulusTwist_eq {n : ℕ} {K : Type*} [Field K] {qHalf : K} (hq : qHalf ≠ 0)
    (α : Fin n → K) : heckeCentralDet (modulusTwist qHalf α) = heckeCentralDet α := by
  unfold heckeCentralDet modulusTwist
  rw [Finset.prod_mul_distrib]
  let uQ : Kˣ := Units.mk0 qHalf hq
  have hzpow : ∀ s : Finset (Fin n),
      ∏ j ∈ s, uQ ^ borelModulusExp n j = uQ ^ (∑ j ∈ s, borelModulusExp n j) := by
    intro s
    refine Finset.induction_on s (by simp) (fun a u ha ih => ?_)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hunit : ∀ j : Fin n, qHalf ^ borelModulusExp n j =
      (Units.coeHom K) (uQ ^ borelModulusExp n j) :=
    fun j => (Units.val_zpow_eq_zpow_val uQ (borelModulusExp n j)).symm
  simp_rw [hunit]
  rw [← map_prod (Units.coeHom K), hzpow, sum_borelModulusExp_zero, zpow_zero, map_one, one_mul]

/-- Normalized Borel modulus twisting preserves non-vanishing of every Satake coordinate. -/
theorem modulusTwist_ne_zero {n : ℕ} {K : Type*} [Field K] {qHalf : K} (hq : qHalf ≠ 0)
    {α : Fin n → K} (hα : ∀ j : Fin n, α j ≠ 0) (j : Fin n) :
    modulusTwist qHalf α j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero (borelModulusExp n j) hq) (hα j)

/-- Finset of positive root index pairs (i, j) in Fin n x Fin n satisfying i < j. -/
def posRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

/-- In rank 2 there is a unique positive root pair (0, 1). -/
theorem card_posRootPairs_two : (posRootPairs 2).card = 1 := by decide

/-- Polynomial Casselman numerator prod_{i < j} (q * alpha_i - alpha_j). -/
def casselmanNumer {n : ℕ} {R : Type*} [CommRing R] (q : R) (α : Fin n → R) : R :=
  ∏ p ∈ posRootPairs n, (q * α p.1 - α p.2)

/-- Casselman-Macdonald unnormalized positive-root weight prod_{i < j} (alpha_i - q^{-1} alpha_j).
-/
def casselmanWeight {n : ℕ} {K : Type*} [Field K] (q : K) (α : Fin n → K) : K :=
  ∏ p ∈ posRootPairs n, (α p.1 - q⁻¹ * α p.2)

/-- Scaling casselmanWeight by q^{|Phi^+|} recovers casselmanNumer. -/
theorem casselmanWeight_mul_pow {n : ℕ} {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (α : Fin n → K) : q ^ (posRootPairs n).card * casselmanWeight q α = casselmanNumer q α := by
  unfold casselmanWeight casselmanNumer
  have hpow : q ^ (posRootPairs n).card = ∏ _p ∈ posRootPairs n, q := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  calc q * (α p.1 - q⁻¹ * α p.2)
      = q * α p.1 - (q * q⁻¹) * α p.2 := by ring
    _ = q * α p.1 - α p.2 := by rw [mul_inv_cancel₀ hq, one_mul]

/-- Symmetric Weyl-sum identity for casselmanWeight in rank 2: the sum over S_2 equals
(1 - q^{-1}) times the degree-1 Hecke trace a + b. -/
theorem casselmanWeight_rank2_sum {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (a b : K) :
    casselmanWeight q ![a, b] + casselmanWeight q ![b, a] = (1 - q⁻¹) * (a + b) := by
  apply mul_left_cancel₀ hq
  have hpairs : posRootPairs 2 = {(0, 1)} := by decide
  unfold casselmanWeight
  rw [hpairs, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hq]
  ring

/-- Antisymmetric Weyl-difference identity for casselmanWeight in rank 2: the difference equals
(1 + q^{-1}) times the Vandermonde factor a - b. -/
theorem casselmanWeight_rank2_diff {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (a b : K) :
    casselmanWeight q ![a, b] - casselmanWeight q ![b, a] = (1 + q⁻¹) * (a - b) := by
  apply mul_left_cancel₀ hq
  have hpairs : posRootPairs 2 = {(0, 1)} := by decide
  unfold casselmanWeight
  rw [hpairs, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hq]
  ring

/-- Positive-root Vandermonde Weyl denominator prod_{i < j} (alpha_i - alpha_j). -/
def weylVandermonde {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : R :=
  ∏ p ∈ posRootPairs n, (α p.1 - α p.2)

/-- In rank 2, the Vandermonde Weyl denominator equals a - b. -/
theorem weylVandermonde_rank2 {R : Type*} [CommRing R] (a b : R) :
    weylVandermonde ![a, b] = a - b := by
  have hpairs : posRootPairs 2 = {(0, 1)} := by decide
  unfold weylVandermonde
  rw [hpairs, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Over a field K, weylVandermonde is nonzero whenever alpha is injective. -/
theorem weylVandermonde_ne_zero {n : ℕ} {K : Type*} [Field K] {α : Fin n → K}
    (hreg : Function.Injective α) : weylVandermonde α ≠ 0 := by
  unfold weylVandermonde
  exact Finset.prod_ne_zero_iff.mpr
    (fun p hp => sub_ne_zero.mpr (fun heq => ne_of_lt (Finset.mem_filter.mp hp).2 (hreg heq)))

/-- Normalized Casselman-Macdonald regular spherical c-function
casselmanWeight q alpha / weylVandermonde alpha (Casselman 1980, Theorem 3.1). -/
def casselmanCFunc {n : ℕ} {K : Type*} [Field K] (q : K) (α : Fin n → K) : K :=
  casselmanWeight q α / weylVandermonde α

/-- Rank-2 Macdonald-Casselman constant-term Weyl-sum identity: for nonzero q and regular
alpha_0 != alpha_1, summing casselmanCFunc over Perm (Fin 2) yields 1 + q^{-1}. -/
theorem sum_weyl_casselman_rank2 {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {α : Fin 2 → K} (hreg : α 0 ≠ α 1) :
    ∑ σ : Equiv.Perm (Fin 2), casselmanCFunc q (fun j => α (σ j)) = 1 + q⁻¹ := by
  have hpairs : posRootPairs 2 = {(0, 1)} := by decide
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [hperm, Finset.sum_pair hne]
  unfold casselmanCFunc casselmanWeight weylVandermonde
  rw [hpairs]
  simp only [Finset.prod_singleton, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  field_simp [hq, sub_ne_zero.mpr hreg, sub_ne_zero.mpr hreg.symm]
  ring

/-- Rank-3 Macdonald-Casselman constant-term Weyl-sum identity: for nonzero q and pairwise-distinct
Satake parameters in Fin 3 -> K, summing casselmanCFunc over Perm (Fin 3) yields
(1 + q^{-1})(1 + q^{-1} + q^{-2}). -/
theorem sum_weyl_casselman_rank3 {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {α : Fin 3 → K} (h01 : α 0 ≠ α 1) (h02 : α 0 ≠ α 2) (h12 : α 1 ≠ α 2) :
    ∑ σ : Equiv.Perm (Fin 3), casselmanCFunc q (fun j => α (σ j)) =
      (1 + q⁻¹) * (1 + q⁻¹ + (q⁻¹) ^ 2) := by
  have hpairs : posRootPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  let s1 : Equiv.Perm (Fin 3) := 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s4 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s5 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1) * (Equiv.swap 1 2)
  let s6 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2) * (Equiv.swap 0 1)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {s1, s2, s3, s4, s5, s6} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  unfold casselmanCFunc casselmanWeight weylVandermonde
  have hp12 : ((0 : Fin 3), (1 : Fin 3)) ∉ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  have hp23 : ((0 : Fin 3), (2 : Fin 3)) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  rw [hpairs]
  simp only [Finset.prod_insert hp12, Finset.prod_insert hp23, Finset.prod_singleton]
  have hs : (s1 0, s1 1, s1 2, s2 0, s2 1, s2 2) = (0, 1, 2, 1, 0, 2) := by decide
  have ht : (s3 0, s3 1, s3 2, s4 0, s4 1, s4 2) = (0, 2, 1, 2, 1, 0) := by decide
  have hu : (s5 0, s5 1, s5 2, s6 0, s6 1, s6 2) = (1, 2, 0, 2, 0, 1) := by decide
  simp only [Prod.mk.injEq] at hs ht hu
  rcases hs with ⟨r10, r11, r12, r20, r21, r22⟩
  rcases ht with ⟨r30, r31, r32, r40, r41, r42⟩
  rcases hu with ⟨r50, r51, r52, r60, r61, r62⟩
  rw [r10, r11, r12, r20, r21, r22, r30, r31, r32, r40, r41, r42, r50, r51, r52, r60, r61, r62]
  field_simp [hq, sub_ne_zero.mpr h01, sub_ne_zero.mpr h01.symm, sub_ne_zero.mpr h02,
    sub_ne_zero.mpr h02.symm, sub_ne_zero.mpr h12, sub_ne_zero.mpr h12.symm]
  ring

/-! ### 4. Concrete Matrix Iwasawa Realizations, Rank-2/3 Examples, and Sharpness -/

/-- Upper-triangular matrix predicate on Fin n x Fin n matrices. -/
def IsUpperTriMat {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

/-- The n x n identity matrix is upper triangular over every semiring. -/
theorem isUpperTriMat_one (n : ℕ) {R : Type*} [Semiring R] :
    IsUpperTriMat (1 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ hij => Matrix.one_apply_ne' (ne_of_lt hij)

/-- In GL_2(R), any upper-triangular matrix A with two-sided inverse B has upper-triangular inverse
B and inverse upper-left diagonal entries A_{0,0} * B_{0,0} = 1. -/
theorem gl2UpperTri_inv_diag {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} (hAB : A * B = 1) (hBA : B * A = 1) (hA : A 1 0 = 0) :
    B 1 0 = 0 ∧ A 0 0 * B 0 0 = 1 ∧ B 0 0 * A 0 0 = 1 := by
  have h11 : (A * B) 1 1 = 1 := by rw [hAB, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_two, hA, zero_mul, zero_add] at h11
  have h10 : (A * B) 1 0 = 0 := by
    rw [hAB]
    exact Matrix.one_apply_ne (by decide)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hA, zero_mul, zero_add] at h10
  have hB10 : B 1 0 = 0 := by
    calc B 1 0 = (B 1 1 * A 1 1) * B 1 0 := by rw [mul_comm (B 1 1) (A 1 1), h11, one_mul]
      _ = B 1 1 * (A 1 1 * B 1 0) := by ring
      _ = 0 := by rw [h10, mul_zero]
  have h00 : (A * B) 0 0 = 1 := by rw [hAB, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_two, hB10, mul_zero, add_zero] at h00
  have h00_rev : (B * A) 0 0 = 1 := by rw [hBA, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_two, hA, mul_zero, add_zero] at h00_rev
  exact ⟨hB10, h00, h00_rev⟩

/-- The standard upper-triangular Borel subgroup B_2(R) inside GL_2(R). -/
def gl2BorelSubgroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | g.1 1 0 = 0}
  one_mem' := Matrix.one_apply_ne (by decide)
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  inv_mem' {a} ha := (gl2UpperTri_inv_diag a.3 a.4 ha).1

/-- Membership in gl2BorelSubgroup holds iff the bottom-left (1, 0) matrix entry vanishes. -/
@[scoped simp]
theorem mem_gl2BorelSubgroup {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin 2) R} :
    g ∈ gl2BorelSubgroup R ↔ g.1 1 0 = 0 := Iff.rfl

/-- The integral unimodular subgroup GL_2(Z) embedded into GL_2(Q) as the compact model U. -/
def gl2IntSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)).range

private theorem bezoutMatMul {c₁ c₂ a b : ℤ} (hbez : c₁ * a + c₂ * b = 1) :
    Matrix.of ![![b, -a], ![c₁, c₂]] * Matrix.of ![![c₂, a], ![-c₁, b]] =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals linarith

/-- Concrete matrix Iwasawa decomposition GL_2(Q) = B_2(Q) * GL_2(Z). -/
theorem isIwasawaFactor_gl2Rat : IsIwasawaFactor (gl2BorelSubgroup ℚ) gl2IntSubgroup := by
  intro g
  let z : ℚ := g.1 1 0
  let w : ℚ := g.1 1 1
  have hzw : z ≠ 0 ∨ w ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdet0 : g.1.det = 0 := by
      rw [Matrix.det_fin_two]
      change g.1 0 0 * w - g.1 0 1 * z = 0
      rw [hboth.1, hboth.2]
      ring
    exact (Matrix.GeneralLinearGroup.det g).isUnit.ne_zero hdet0
  let m : ℤ := z.num * (w.den : ℤ)
  let n : ℤ := w.num * (z.den : ℤ)
  have hmn : m ≠ 0 ∨ n ≠ 0 :=
    hzw.imp (fun hz => mul_ne_zero (Rat.num_ne_zero.mpr hz) (Nat.cast_ne_zero.mpr w.den_nz))
      (fun hw => mul_ne_zero (Rat.num_ne_zero.mpr hw) (Nat.cast_ne_zero.mpr z.den_nz))
  let d : ℕ := Int.gcd m n
  have hd_ne : d ≠ 0 := fun hd0 =>
    hmn.elim (fun hm0 => hm0 (Int.gcd_eq_zero_iff.mp hd0).1)
      (fun hn0 => hn0 (Int.gcd_eq_zero_iff.mp hd0).2)
  let c₁ : ℤ := m / (d : ℤ)
  let c₂ : ℤ := n / (d : ℤ)
  have hm_eq : m = c₁ * (d : ℤ) := (Int.ediv_mul_cancel (Int.gcd_dvd_left m n)).symm
  have hn_eq : n = c₂ * (d : ℤ) := (Int.ediv_mul_cancel (Int.gcd_dvd_right m n)).symm
  let a : ℤ := Int.gcdA m n
  let b : ℤ := Int.gcdB m n
  have hbez : c₁ * a + c₂ * b = 1 := by
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd_ne : (d : ℤ) ≠ 0)
    calc (c₁ * a + c₂ * b) * (d : ℤ) = (c₁ * (d : ℤ)) * a + (c₂ * (d : ℤ)) * b := by ring
      _ = m * a + n * b := by rw [← hm_eq, ← hn_eq]
      _ = 1 * (d : ℤ) := by rw [← Int.gcd_eq_gcd_ab m n, one_mul]
  have hright : Matrix.of ![![c₂, a], ![-c₁, b]] * Matrix.of ![![b, -a], ![c₁, c₂]] =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    simpa using bezoutMatMul (show (-c₁) * (-a) + b * c₂ = 1 by linarith)
  let kInt : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![b, -a], ![c₁, c₂]], Matrix.of ![![c₂, a], ![-c₁, b]], bezoutMatMul hbez, hright⟩
  let u := Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) kInt
  have hbB : g * u⁻¹ ∈ gl2BorelSubgroup ℚ := by
    rw [mem_gl2BorelSubgroup]
    change (g.1 * u⁻¹.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hu_inv : u⁻¹ = Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) kInt⁻¹ :=
      (map_inv (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)) kInt).symm
    have h00 : u⁻¹.1 0 0 = (c₂ : ℚ) := by
      rw [hu_inv]
      rfl
    have h10 : u⁻¹.1 1 0 = (-c₁ : ℚ) := by
      rw [hu_inv]
      simp [kInt]
    rw [h00, h10]
    change z * (c₂ : ℚ) + w * (-c₁ : ℚ) = 0
    have hscale_ne : (z.den : ℚ) * (w.den : ℚ) * (d : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr z.den_nz)
        (Nat.cast_ne_zero.mpr w.den_nz)) (Nat.cast_ne_zero.mpr hd_ne)
    have hmQ : (z.num : ℚ) * (w.den : ℚ) = (c₁ : ℚ) * (d : ℚ) := by exact_mod_cast hm_eq
    have hnQ : (w.num : ℚ) * (z.den : ℚ) = (c₂ : ℚ) * (d : ℚ) := by exact_mod_cast hn_eq
    have hprod0 : (z * (c₂ : ℚ) + w * (-c₁ : ℚ)) * ((z.den : ℚ) * (w.den : ℚ) * (d : ℚ)) = 0 := by
      calc (z * (c₂ : ℚ) + w * (-c₁ : ℚ)) * ((z.den : ℚ) * (w.den : ℚ) * (d : ℚ))
          = (z * (z.den : ℚ) * (w.den : ℚ)) * ((c₂ : ℚ) * (d : ℚ)) -
              (w * (w.den : ℚ) * (z.den : ℚ)) * ((c₁ : ℚ) * (d : ℚ)) := by ring
        _ = ((z.num : ℚ) * (w.den : ℚ)) * ((c₂ : ℚ) * (d : ℚ)) -
              ((w.num : ℚ) * (z.den : ℚ)) * ((c₁ : ℚ) * (d : ℚ)) := by
              rw [Rat.mul_den_eq_num z, Rat.mul_den_eq_num w]
        _ = 0 := by
              rw [hmQ, hnQ]
              ring
    exact (mul_eq_zero.mp hprod0).resolve_right hscale_ne
  exact ⟨g * u⁻¹, hbB, u, ⟨kInt, rfl⟩, by group⟩

/-- Multiplicative Borel character extracting the upper-left (0, 0) diagonal unit of B_2(R). -/
def gl2DiagZeroChar (R : Type*) [CommRing R] : gl2BorelSubgroup R →* Rˣ where
  toFun b := ⟨b.1.1 0 0, b⁻¹.1.1 0 0,
    (gl2UpperTri_inv_diag b.1.3 b.1.4 b.2).2.1,
    (gl2UpperTri_inv_diag b.1.3 b.1.4 b.2).2.2⟩
  map_one' := Units.ext (Matrix.one_apply_eq 0)
  map_mul' b₁ b₂ := by
    ext
    change (b₁.1.1 * b₂.1.1) 0 0 = b₁.1.1 0 0 * b₂.1.1 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, b₂.2, mul_zero, add_zero]

/-- Squared upper-left diagonal character b |-> (b_{0,0})^2 on B_2(Q), trivial on +-1 in Z^x. -/
def gl2SqBorelChar : gl2BorelSubgroup ℚ →* ℚˣ where
  toFun b := (gl2DiagZeroChar ℚ b) ^ 2
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, mul_pow]

/-- The squared Borel character gl2SqBorelChar is unramified relative to GL_2(Z). -/
theorem isUnramifiedOn_gl2SqChar :
    IsUnramifiedOn (gl2BorelSubgroup ℚ) gl2IntSubgroup gl2SqBorelChar := by
  intro g hb hu
  rcases hu with ⟨k, hk⟩
  subst hk
  have hk10_Q : (k.1 1 0 : ℚ) = 0 := hb
  have hkB : k ∈ gl2BorelSubgroup ℤ := by
    rw [mem_gl2BorelSubgroup]
    exact_mod_cast hk10_Q
  let uZ : ℤˣ := gl2DiagZeroChar ℤ ⟨k, hkB⟩
  have hsqZ : (uZ : ℤ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or uZ with h1 | hm1
    · rw [h1]
      norm_num
    · rw [hm1]
      norm_num
  ext
  change ((k.1 0 0 : ℚ) ^ 2) = 1
  exact_mod_cast hsqZ

/-- Concrete 1-dimensional Q-linear equivalence on the GL_2(Z)-spherical subspace of GL_2(Q). -/
noncomputable def gl2SphericalEquiv :
    sphericalSubmodule (gl2BorelSubgroup ℚ) gl2IntSubgroup gl2SqBorelChar ≃ₗ[ℚ] ℚ :=
  sphericalEvalEquiv isIwasawaFactor_gl2Rat isUnramifiedOn_gl2SqChar

/-- Evaluation of gl2SphericalEquiv on the canonical normalized spherical vector returns 1. -/
theorem gl2SphericalEquiv_basis :
    gl2SphericalEquiv
      ⟨normalizedSpherical isIwasawaFactor_gl2Rat gl2SqBorelChar,
        mem_spherical_normalized isIwasawaFactor_gl2Rat isUnramifiedOn_gl2SqChar⟩ = 1 :=
  normalizedSpherical_one isIwasawaFactor_gl2Rat isUnramifiedOn_gl2SqChar

/-- Concrete rank-2 unramified Satake configuration at q_v = 3 with eigenvalues (2, 5). -/
def rankTwoAlpha : UnramifiedParam 2 ℚ := { residueCard := 3, satakeVal := ![2, 5] }

/-- Concrete Weyl-permuted rank-2 Satake configuration at q_v = 3 with swapped eigenvalues (5, 2).
-/
def rankTwoBeta : UnramifiedParam 2 ℚ := { residueCard := 3, satakeVal := ![5, 2] }

/-- Both rankTwoAlpha and rankTwoBeta satisfy IsSatakePlace while having distinct ordered tuples. -/
theorem isSatakePlace_rankTwo :
    IsSatakePlace rankTwoAlpha ∧ IsSatakePlace rankTwoBeta ∧
      rankTwoAlpha.satakeVal ≠ rankTwoBeta.satakeVal := by
  refine ⟨⟨by decide, fun j => ?_⟩, ⟨by decide, fun j => ?_⟩, fun heq => ?_⟩
  · fin_cases j
    all_goals norm_num [rankTwoAlpha]
  · fin_cases j
    all_goals norm_num [rankTwoBeta]
  · have h0 := congrFun heq 0
    norm_num [rankTwoAlpha, rankTwoBeta] at h0

/-- Rank-2 Weyl equivalence and explicit shared Satake polynomial 1 - 7 X + 10 X^2. -/
theorem rankTwo_weyl_and_satake :
    WeylOrbitRel rankTwoAlpha.satakeVal rankTwoBeta.satakeVal ∧
      satakePoly rankTwoAlpha.satakeVal = satakePoly rankTwoBeta.satakeVal ∧
      satakePoly rankTwoAlpha.satakeVal = 1 - 7 * Polynomial.X + 10 * Polynomial.X ^ 2 := by
  have horb : WeylOrbitRel rankTwoAlpha.satakeVal rankTwoBeta.satakeVal := by
    refine ⟨Equiv.swap 0 1, fun j => ?_⟩
    fin_cases j
    all_goals rfl
  refine ⟨horb, satakePoly_eq_of_orbit horb, ?_⟩
  unfold satakePoly rankTwoAlpha
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]
  ring

/-- Explicit rank-2 spherical Hecke power sums and central character on rankTwoAlpha. -/
theorem rankTwo_hecke_eigenvalues :
    heckePowerSum 1 rankTwoAlpha.satakeVal = 7 ∧
      heckePowerSum 2 rankTwoAlpha.satakeVal = 29 ∧
      heckeCentralDet rankTwoAlpha.satakeVal = 10 := by
  simp only [heckePowerSum, heckeCentralDet, rankTwoAlpha, Fin.sum_univ_two, Fin.prod_univ_two]
  norm_num

/-- Rank-2 Casselman-Macdonald Weyl-sum evaluation at q_v = 3: clearing 3 gives 4. -/
theorem rankTwo_casselman_sum :
    3 * ∑ σ : Equiv.Perm (Fin 2),
      casselmanCFunc (rankTwoAlpha.residueCard : ℚ)
        (fun j => rankTwoAlpha.satakeVal (σ j)) = 4 := by
  rw [sum_weyl_casselman_rank2 (by norm_num [rankTwoAlpha]) (by norm_num [rankTwoAlpha])]
  norm_num [rankTwoAlpha]

/-- Concrete 2 x 2 upper-triangular Borel factor matrix over Q. -/
def rankTwoBorelMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![6, 5], ![0, 3]]

/-- Concrete 2 x 2 unimodular integer compact-factor matrix in SL_2(Z). -/
def rankTwoCompactMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![3, 2]]

/-- Concrete 2 x 2 rational target matrix factoring as rankTwoBorelMat * rankTwoCompactMat. -/
def rankTwoTargetMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![27, 16], ![9, 6]]

/-- Explicit 2 x 2 Iwasawa matrix factorization, upper-triangularity, and unimodularity. -/
theorem rankTwoMatrix_iwasawa :
    rankTwoTargetMat = rankTwoBorelMat * Matrix.map rankTwoCompactMat (Int.cast : ℤ → ℚ) ∧
      IsUpperTriMat rankTwoBorelMat ∧ Matrix.det rankTwoCompactMat = 1 := by
  refine ⟨?_, fun i j hij => ?_, ?_⟩
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      norm_num [rankTwoTargetMat, rankTwoBorelMat, rankTwoCompactMat, Matrix.mul_apply,
        Fin.sum_univ_two]
  · fin_cases i
    · exact False.elim (Nat.not_lt_zero j.1 hij)
    · fin_cases j
      · rfl
      · exact False.elim (lt_irrefl (1 : Fin 2) hij)
  · rw [Matrix.det_fin_two]
    norm_num [rankTwoCompactMat]

/-- Concrete rank-3 unramified Satake configuration at q_v = 5 with eigenvalues (1, 2, 4). -/
def rankThreeAlpha : UnramifiedParam 3 ℚ := { residueCard := 5, satakeVal := ![1, 2, 4] }

/-- Concrete 3-cycle Weyl-permuted rank-3 Satake configuration at q_v = 5 with (2, 4, 1). -/
def rankThreeBeta : UnramifiedParam 3 ℚ := { residueCard := 5, satakeVal := ![2, 4, 1] }

/-- Both rankThreeAlpha and rankThreeBeta satisfy IsSatakePlace with distinct ordered tuples. -/
theorem isSatakePlace_rankThree :
    IsSatakePlace rankThreeAlpha ∧ IsSatakePlace rankThreeBeta ∧
      rankThreeAlpha.satakeVal ≠ rankThreeBeta.satakeVal := by
  refine ⟨⟨by decide, fun j => ?_⟩, ⟨by decide, fun j => ?_⟩, fun heq => ?_⟩
  · fin_cases j
    all_goals norm_num [rankThreeAlpha]
  · fin_cases j
    all_goals norm_num [rankThreeBeta]
  · have h0 := congrFun heq 0
    norm_num [rankThreeAlpha, rankThreeBeta] at h0

/-- Rank-3 Weyl equivalence under a 3-cycle and shared cubic Satake polynomial
1 - 7 X + 14 X^2 - 8 X^3. -/
theorem rankThree_weyl_and_satake :
    WeylOrbitRel rankThreeAlpha.satakeVal rankThreeBeta.satakeVal ∧
      satakePoly rankThreeAlpha.satakeVal = satakePoly rankThreeBeta.satakeVal ∧
      satakePoly rankThreeAlpha.satakeVal =
        1 - 7 * Polynomial.X + 14 * Polynomial.X ^ 2 - 8 * Polynomial.X ^ 3 := by
  have horb : WeylOrbitRel rankThreeAlpha.satakeVal rankThreeBeta.satakeVal := by
    refine ⟨(Equiv.swap 0 1) * (Equiv.swap 1 2), fun j => ?_⟩
    fin_cases j
    all_goals rfl
  refine ⟨horb, satakePoly_eq_of_orbit horb, ?_⟩
  unfold satakePoly
  rw [Fin.prod_univ_three, show rankThreeAlpha.satakeVal 0 = 1 from rfl,
    show rankThreeAlpha.satakeVal 1 = 2 from rfl, show rankThreeAlpha.satakeVal 2 = 4 from rfl]
  simp only [map_one, map_ofNat]
  ring

/-- Rank-3 Casselman-Macdonald Weyl-sum evaluation at q_v = 5: scaling by 125 gives 186. -/
theorem rankThree_casselman_sum :
    125 * ∑ σ : Equiv.Perm (Fin 3),
      casselmanCFunc (rankThreeAlpha.residueCard : ℚ)
        (fun j => rankThreeAlpha.satakeVal (σ j)) = 186 := by
  rw [sum_weyl_casselman_rank3 (by norm_num [rankThreeAlpha]) (by norm_num [rankThreeAlpha])
    (by norm_num [rankThreeAlpha]) (by norm_num [rankThreeAlpha])]
  norm_num [rankThreeAlpha]

/-- Concrete 3 x 3 upper-triangular Borel factor matrix over Q. -/
def rankThreeBorelMat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![5, 2, 1], ![0, 1, 3], ![0, 0, 25]]

/-- Concrete 3 x 3 unimodular integer compact-factor matrix of determinant -1 in GL_3(Z). -/
def rankThreeCompactMat : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- Concrete 3 x 3 rational target matrix factoring as rankThreeBorelMat * rankThreeCompactMat. -/
def rankThreeTargetMat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![2, 6, 3], ![1, 3, 4], ![0, 25, 25]]

/-- Explicit 3 x 3 Iwasawa matrix factorization, upper-triangularity, and det = -1 unimodularity. -/
theorem rankThreeMatrix_iwasawa :
    rankThreeTargetMat = rankThreeBorelMat * Matrix.map rankThreeCompactMat (Int.cast : ℤ → ℚ) ∧
      IsUpperTriMat rankThreeBorelMat ∧ Matrix.det rankThreeCompactMat = -1 := by
  refine ⟨?_, fun i j hij => ?_, ?_⟩
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      norm_num [rankThreeTargetMat, rankThreeBorelMat, rankThreeCompactMat, Matrix.mul_apply,
        Fin.sum_univ_three]
  · fin_cases i
    · exact False.elim (Nat.not_lt_zero j.1 hij)
    · fin_cases j
      · rfl
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · fin_cases j
      · rfl
      · rfl
      · exact absurd hij (by decide)
  · rw [Matrix.det_fin_three]
    norm_num [rankThreeCompactMat]

/-- Sharpness 1 (ramified character): the unsquared upper-left diagonal character on B_2(Q) fails
to be unramified on B_2(Q) cap GL_2(Z) since diag(-1, 1) maps to -1. -/
theorem not_unramified_gl2DiagChar :
    ¬ IsUnramifiedOn (gl2BorelSubgroup ℚ) gl2IntSubgroup (gl2DiagZeroChar ℚ) := by
  intro hUnram
  have hmul : Matrix.of ![![(-1 : ℤ), 0], ![0, 1]] * Matrix.of ![![(-1 : ℤ), 0], ![0, 1]] = 1 := by
    decide
  let kNeg : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![-1, 0], ![0, 1]], Matrix.of ![![-1, 0], ![0, 1]], hmul, hmul⟩
  let gNeg := Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) kNeg
  have hgB : gNeg ∈ gl2BorelSubgroup ℚ := rfl
  have heval : gl2DiagZeroChar ℚ ⟨gNeg, hgB⟩ = 1 := hUnram gNeg hgB ⟨kNeg, rfl⟩
  have hval : (gl2DiagZeroChar ℚ ⟨gNeg, hgB⟩ : ℚ) = -1 := rfl
  rw [heval, Units.val_one] at hval
  norm_num at hval

/-- Sharpness 1 consequence: the GL_2(Z)-spherical submodule of GL_2(Q) for gl2DiagZeroChar Q
collapses to zero. -/
theorem spherical_gl2DiagChar_bot :
    sphericalSubmodule (gl2BorelSubgroup ℚ) gl2IntSubgroup (gl2DiagZeroChar ℚ) = ⊥ :=
  sphericalSubmodule_eq_bot isIwasawaFactor_gl2Rat not_unramified_gl2DiagChar

/-- Degenerate rank-2 Satake parameter tuple (2, 0) with a vanishing coordinate. -/
def zeroCoordPair : Fin 2 → ℚ := ![2, 0]

/-- Degenerate rank-3 Satake parameter tuple (2, 0, 0) with two vanishing coordinates. -/
def zeroCoordTriple : Fin 3 → ℚ := ![2, 0, 0]

/-- Sharpness 2 (vanishing Satake coordinate): zeroCoordPair in rank 2 and zeroCoordTriple in
rank 3 produce the exact same linear Satake polynomial 1 - 2 X despite ranks 2 != 3. -/
theorem satakePoly_zeroCoord_eq :
    satakePoly zeroCoordPair = satakePoly zeroCoordTriple ∧
      zeroCoordPair 1 = 0 ∧ zeroCoordTriple 2 = 0 := by
  refine ⟨?_, rfl, rfl⟩
  have h2 : satakePoly zeroCoordPair = 1 - 2 * Polynomial.X := by
    unfold satakePoly zeroCoordPair
    rw [Fin.prod_univ_two]
    simp [map_ofNat]
  have h3 : satakePoly zeroCoordTriple = 1 - 2 * Polynomial.X := by
    unfold satakePoly
    rw [Fin.prod_univ_three, show zeroCoordTriple 0 = 2 from rfl,
      show zeroCoordTriple 1 = 0 from rfl, show zeroCoordTriple 2 = 0 from rfl]
    simp [map_ofNat]
  rw [h2, h3]

/-- The degenerate tuple zeroCoordPair violates the non-vanishing Satake hypothesis. -/
theorem not_all_ne_zero_coordPair : ¬ ∀ j : Fin 2, zeroCoordPair j ≠ 0 := fun hall => hall 1 rfl

/-- When a Satake coordinate vanishes in zeroCoordPair, the reciprocal root count of satakePoly
drops strictly below rank 2 down to 1. -/
theorem roots_card_zeroCoordPair : (satakePoly zeroCoordPair).roots.card = 1 := by
  have h2 : satakePoly zeroCoordPair =
      Polynomial.C (-2 : ℚ) * (Polynomial.X - Polynomial.C ((2 : ℚ)⁻¹)) := by
    have hinv : Polynomial.C (-2 : ℚ) * Polynomial.C ((2 : ℚ)⁻¹) = -1 := by
      rw [← map_mul]
      norm_num
    have hlhs : satakePoly zeroCoordPair = 1 - Polynomial.C (2 : ℚ) * Polynomial.X := by
      unfold satakePoly zeroCoordPair
      rw [Fin.prod_univ_two]
      simp
    calc satakePoly zeroCoordPair
        = -Polynomial.C (-2 : ℚ) * Polynomial.C ((2 : ℚ)⁻¹) -
            Polynomial.C (2 : ℚ) * Polynomial.X := by rw [hlhs, neg_mul, hinv, neg_neg]
      _ = Polynomial.C (-2 : ℚ) * (Polynomial.X - Polynomial.C ((2 : ℚ)⁻¹)) := by
          simp only [map_neg, map_ofNat]
          ring
  rw [h2, Polynomial.roots_C_mul _ (by norm_num : (-2 : ℚ) ≠ 0), Polynomial.roots_X_sub_C]
  rfl

/-- First non-vanishing rank-2 Satake parameter tuple (2, 5) of trace 7. -/
def tracePairLeft : Fin 2 → ℚ := ![2, 5]

/-- Second non-vanishing rank-2 Satake parameter tuple (3, 4) of matching trace 7. -/
def tracePairRight : Fin 2 → ℚ := ![3, 4]

/-- Sharpness 3 (matching degree-1 Hecke trace): tracePairLeft and tracePairRight have identical
degree-1 spherical Hecke trace 7 yet distinct central determinant characters 10 != 12. -/
theorem tracePair_same_heckeTrace :
    heckePowerSum 1 tracePairLeft = heckePowerSum 1 tracePairRight ∧
      heckeCentralDet tracePairLeft ≠ heckeCentralDet tracePairRight := by
  simp only [heckePowerSum, heckeCentralDet, tracePairLeft, tracePairRight, Fin.sum_univ_two,
    Fin.prod_univ_two]
  norm_num

/-- Matching degree-1 Hecke traces alone do not imply equality of reciprocal Satake polynomials. -/
theorem satakePoly_tracePair_ne : satakePoly tracePairLeft ≠ satakePoly tracePairRight := by
  intro heq
  have h2 : (satakePoly tracePairLeft).coeff 2 = (satakePoly tracePairRight).coeff 2 := by rw [heq]
  rw [satakePoly_coeff_elemSym, satakePoly_coeff_elemSym, heckeElemSym_top_eq_det,
    heckeElemSym_top_eq_det] at h2
  exact tracePair_same_heckeTrace.2 (by linarith)

/-- Matching degree-1 Hecke traces alone fail Weyl-orbit equivalence in rank 2. -/
theorem not_orbit_tracePair : ¬ WeylOrbitRel tracePairLeft tracePairRight :=
  fun horb => satakePoly_tracePair_ne (satakePoly_eq_of_orbit horb)

end RepresentationTheory.PAdicGroups.SphericalVectorUnique
