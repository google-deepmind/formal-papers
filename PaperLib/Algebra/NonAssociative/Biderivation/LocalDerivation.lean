module

public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import PaperLib.LinearAlgebra.HomogeneousMap
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Local Derivations, 2-Local Derivations, and Centroid–Derivation Compatibility

Foundational theory of local derivations (in the sense of Kadison and Larson–Sourour), $2$-local
derivations (in the sense of Šemrl), the centroid subalgebra $\Gamma_R(A) \subseteq
\mathrm{End}_R(A)$ and its canonical isomorphism with the center $Z(A)$ for unital associative
algebras, compatibility between centroid maps and derivations over arbitrary nonassociative
algebras, and concrete rational benchmark witnesses on $\mathbb{Q} \times \mathbb{Q}$ and
$\mathrm{TrivSqZeroExt}\,\mathbb{Q}\,(\mathrm{Fin}\,2 \to \mathbb{Q})$.

## Main definitions

- `PaperLib.NonAssocRing.IsLocalDerivation`: `R`-linear endomorphism agreeing pointwise with a
  global derivation in `TauCeti.derivationLieAlgebra R A`.
- `PaperLib.NonAssocRing.localDerivationSubmodule`: the `R`-submodule
  $\mathrm{LocDer}_R(A) \subseteq \mathrm{End}_R(A)$ of all local derivations.
- `PaperLib.NonAssocRing.IsTwoLocalDerivation`: map `Δ : A → A` (not assumed linear) agreeing on
  each pair `x, y : A` with a global derivation in `TauCeti.derivationLieAlgebra R A`.
- `PaperLib.NonAssocRing.centroidSubalgebra`: the centroid $R$-subalgebra
  $\Gamma_R(A) \subseteq \mathrm{End}_R(A)$ of a unital nonassociative $R$-algebra.
- `PaperLib.NonAssocRing.centroidAlgEquivCenter`: canonical $R$-algebra isomorphism
  $\Gamma_R(A) \simeq_R Z(A)$ for a unital associative $R$-algebra.
- `PaperLib.NonAssocRing.trivSqZeroExtDerivationOfLinear`: derivation of `TrivSqZeroExt R M`
  induced by an $R$-linear endomorphism of $M$.

## Main results

- `PaperLib.NonAssocRing.IsLocalDerivation.map_idempotent`,
  `PaperLib.NonAssocRing.derivationLieAlgebra_apply_eq_zero_of_idempotent_mem_assocCenter`,
  `PaperLib.NonAssocRing.IsLocalDerivation.map_one_eq_zero`,
  `PaperLib.NonAssocRing.isLocalDerivation_conj_iff`,
  `PaperLib.AlgEquiv.isLocalDerivation_conj_iff`: idempotent identities, vanishing on central
  nuclear idempotents and `1`, and conjugation invariance for local derivations.
- `PaperLib.NonAssocRing.IsTwoLocalDerivation.map_smul`,
  `PaperLib.NonAssocRing.IsTwoLocalDerivation.isHomogeneousMap`,
  `PaperLib.NonAssocRing.IsTwoLocalDerivation.map_mul_self`,
  `PaperLib.NonAssocRing.IsTwoLocalDerivation.map_one_eq_zero`,
  `PaperLib.NonAssocRing.isTwoLocalDerivation_conj_iff`,
  `PaperLib.AlgEquiv.isTwoLocalDerivation_conj_iff`: automatic degree-`1` homogeneity, square
  Leibniz rule, vanishing at `1`, and conjugation invariance for $2$-local derivations.
- `PaperLib.NonAssocRing.IsCentroidMap.comp_mem_derivationLieAlgebra`,
  `PaperLib.NonAssocRing.IsCentroidMap.comp_isLocalDerivation`,
  `PaperLib.NonAssocRing.IsCentroidMap.comp_isTwoLocalDerivation`,
  `PaperLib.NonAssocRing.IsCentroidMap.commutator_isCentroidMap`: closure of derivations, local
  derivations, and $2$-local derivations under post-composition by centroid maps, and closure of
  centroid maps under Lie commutators with derivations.
- `PaperLib.NonAssocRing.derivationLieAlgebra_prod_self_eq_bot`,
  `PaperLib.NonAssocRing.isLocalDerivation_rat_prod_iff_eq_zero`,
  `PaperLib.NonAssocRing.not_isLocalDerivation_id_rat_prod`,
  `PaperLib.NonAssocRing.isTwoLocalDerivation_trivSqZeroExt_of_homogeneousMap`,
  `PaperLib.NonAssocRing.exists_nonlinear_isTwoLocalDerivation_trivSqZeroExt_rat`: concrete
  rational witnesses separating endomorphisms from local derivations and $2$-local derivations from
  global derivations.

## References

- R. V. Kadison, *Local derivations*, J. Algebra **130** (1990), 494–509,
  DOI: 10.1016/0021-8693(90)90095-6.
- D. R. Larson and A. R. Sourour, *Local derivations and local automorphisms of
  $\mathcal{B}(\mathcal{X})$*, Proc. Sympos. Pure Math. **51** (1990), Part 2, 187–194,
  DOI: 10.1090/pspum/051.2/1077437.
- P. Šemrl, *Local automorphisms and derivations on $\mathcal{B}(\mathcal{H})$*,
  Proc. Amer. Math. Soc. **125** (1997), 2677–2680, DOI: 10.1090/s0002-9939-97-04073-2.
- M. Brešar, *Commuting maps: a survey*, Taiwanese J. Math. **8** (2004), 361–397,
  DOI: 10.11650/twjm/1500407660.
- M. Brešar, M. A. Chebotar, and W. S. Martindale, *Functional Identities*, Birkhäuser, Basel,
  2007, DOI: 10.1007/978-3-7643-7796-0.
- M. Brešar, *Introduction to Noncommutative Algebra*, Springer, Cham, 2014,
  DOI: 10.1007/978-3-319-08693-4.
* Hassan Oubba, *Local, 2-local derivations and biderivations on 3-parameter generalized
  quaternion*, arXiv:2511.18026 (2025) (source licensed under CC0 1.0).

## Tags

local derivation, 2-local derivation, centroid, nonassociative algebra, derivation Lie algebra
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PaperLib.NonAssocRing

open _root_.NonAssocRing

/-! ### 1. Local derivations -/

section LocalDerivation

/-- An `R`-linear endomorphism `φ : Module.End R A` of a (not necessarily associative or unital)
`R`-algebra `A` is a *local derivation* if for every `x : A` there exists a global derivation
`D ∈ TauCeti.derivationLieAlgebra R A` agreeing with `φ` at `x`. -/
def IsLocalDerivation (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (φ : Module.End R A) : Prop :=
  ∀ x : A, ∃ D ∈ TauCeti.derivationLieAlgebra R A, D x = φ x

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Definitional unfolding of `PaperLib.NonAssocRing.IsLocalDerivation`. -/
theorem isLocalDerivation_def {φ : Module.End R A} :
    IsLocalDerivation R φ ↔ ∀ x : A, ∃ D ∈ TauCeti.derivationLieAlgebra R A, D x = φ x :=
  (Iff.rfl)

/-- Pointwise realizer characterization of `PaperLib.NonAssocRing.IsLocalDerivation`. -/
@[grind =]
theorem isLocalDerivation_iff {φ : Module.End R A} :
    IsLocalDerivation R φ ↔ ∀ x : A, ∃ D ∈ TauCeti.derivationLieAlgebra R A, D x = φ x :=
  (Iff.rfl)

/-- Every derivation `D ∈ TauCeti.derivationLieAlgebra R A` is a local derivation. -/
theorem IsLocalDerivation.of_mem {D : Module.End R A}
    (hD : D ∈ TauCeti.derivationLieAlgebra R A) :
    IsLocalDerivation R D :=
  fun _ ↦ ⟨D, hD, rfl⟩

/-- The zero endomorphism is a local derivation. -/
theorem IsLocalDerivation.zero : IsLocalDerivation R (0 : Module.End R A) :=
  IsLocalDerivation.of_mem (TauCeti.derivationLieAlgebra R A).zero_mem

/-- The negation of a local derivation is a local derivation. -/
theorem IsLocalDerivation.neg {φ : Module.End R A} (hφ : IsLocalDerivation R φ) :
    IsLocalDerivation R (-φ) := fun x ↦ by
  obtain ⟨D, hD, hx⟩ := hφ x
  exact ⟨-D, (TauCeti.derivationLieAlgebra R A).neg_mem hD,
    by rw [LinearMap.neg_apply, LinearMap.neg_apply, hx]⟩

/-- An `R`-scalar multiple of a local derivation is a local derivation. -/
theorem IsLocalDerivation.smul {φ : Module.End R A} (hφ : IsLocalDerivation R φ) (r : R) :
    IsLocalDerivation R (r • φ) := fun x ↦ by
  obtain ⟨D, hD, hx⟩ := hφ x
  exact ⟨r • D, (TauCeti.derivationLieAlgebra R A).smul_mem r hD,
    by rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]⟩

/-- The sum of two local derivations is a local derivation. -/
theorem IsLocalDerivation.add {φ ψ : Module.End R A}
    (hφ : IsLocalDerivation R φ) (hψ : IsLocalDerivation R ψ) :
    IsLocalDerivation R (φ + ψ) := fun x ↦ by
  obtain ⟨D₁, hD₁, hx₁⟩ := hφ x
  obtain ⟨D₂, hD₂, hx₂⟩ := hψ x
  exact ⟨D₁ + D₂, (TauCeti.derivationLieAlgebra R A).add_mem hD₁ hD₂,
    by rw [LinearMap.add_apply, LinearMap.add_apply, hx₁, hx₂]⟩

/-- The difference of two local derivations is a local derivation. -/
theorem IsLocalDerivation.sub {φ ψ : Module.End R A}
    (hφ : IsLocalDerivation R φ) (hψ : IsLocalDerivation R ψ) :
    IsLocalDerivation R (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hφ.add hψ.neg

/-- Adding a global derivation to a local derivation yields a local derivation. -/
theorem IsLocalDerivation.add_of_mem {φ : Module.End R A} (hφ : IsLocalDerivation R φ)
    {D₀ : Module.End R A} (hD₀ : D₀ ∈ TauCeti.derivationLieAlgebra R A) :
    IsLocalDerivation R (φ + D₀) :=
  hφ.add (IsLocalDerivation.of_mem hD₀)

/-- Subtracting a global derivation from a local derivation yields a local derivation. -/
theorem IsLocalDerivation.sub_of_mem {φ : Module.End R A} (hφ : IsLocalDerivation R φ)
    {D₀ : Module.End R A} (hD₀ : D₀ ∈ TauCeti.derivationLieAlgebra R A) :
    IsLocalDerivation R (φ - D₀) :=
  hφ.sub (IsLocalDerivation.of_mem hD₀)

/-- On any idempotent `x * x = x`, a local derivation satisfies `φ x = φ x * x + x * φ x`. -/
theorem IsLocalDerivation.map_idempotent {φ : Module.End R A} (hφ : IsLocalDerivation R φ)
    {x : A} (hx : x * x = x) :
    φ x = φ x * x + x * φ x := by
  obtain ⟨D, hD, hDx⟩ := hφ x
  have hleib := TauCeti.mem_derivationLieAlgebra.mp hD x x
  rw [hx, hDx] at hleib
  exact hleib

/-- Every derivation `D ∈ TauCeti.derivationLieAlgebra R A` vanishes on any idempotent element
`x * x = x` lying in the commutative-associative center `assocCenter A`. -/
theorem derivationLieAlgebra_apply_eq_zero_of_idempotent_mem_assocCenter {D : Module.End R A}
    (hD : D ∈ TauCeti.derivationLieAlgebra R A) {x : A} (hx : x * x = x)
    (hc : x ∈ assocCenter A) :
    D x = 0 := by
  rw [mem_assocCenter_iff, mem_nucleus_iff] at hc
  obtain ⟨⟨hl, _, _⟩, hcomm⟩ := hc
  have hassoc : ∀ a b : A, x * a * b = x * (a * b) :=
    mem_leftNucleus_iff_mul_assoc.mp hl
  have hleib := TauCeti.mem_derivationLieAlgebra.mp hD x x
  rw [hx, ← hcomm (D x)] at hleib
  have hmul : x * D x = x * D x + x * D x := by
    calc
      x * D x = x * (x * D x + x * D x) := by rw [← hleib]
      _ = x * (x * D x) + x * (x * D x) := mul_add x _ _
      _ = x * D x + x * D x := by rw [← hassoc x (D x), hx]
  have hxD : x * D x = 0 := by
    have hsub := congrArg (· - x * D x) hmul.symm
    simpa only [add_sub_cancel_right, sub_self] using hsub
  rw [hleib, hxD, add_zero]

/-- Every local derivation vanishes on any idempotent lying in `assocCenter A`. -/
theorem IsLocalDerivation.apply_eq_zero_of_idempotent_mem_assocCenter {φ : Module.End R A}
    (hφ : IsLocalDerivation R φ) {x : A} (hx : x * x = x) (hc : x ∈ assocCenter A) :
    φ x = 0 := by
  obtain ⟨D, hD, hDx⟩ := hφ x
  rw [← hDx, derivationLieAlgebra_apply_eq_zero_of_idempotent_mem_assocCenter hD hx hc]

end LocalDerivation

section LocalDerivationSubmoduleAndUnital

/-- The `R`-submodule $\mathrm{LocDer}_R(A) \subseteq \mathrm{End}_R(A)$ of all local derivations
of `A` over `R`. -/
def localDerivationSubmodule (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] : Submodule R (Module.End R A) where
  carrier := {φ | IsLocalDerivation R φ}
  zero_mem' := IsLocalDerivation.zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.localDerivationSubmodule`. -/
theorem localDerivationSubmodule_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (localDerivationSubmodule R A : Set (Module.End R A)) = {φ | IsLocalDerivation R φ} :=
  (rfl)

/-- Membership characterization for `PaperLib.NonAssocRing.localDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_localDerivationSubmodule_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {φ : Module.End R A} :
    φ ∈ localDerivationSubmodule R A ↔ IsLocalDerivation R φ :=
  (Iff.rfl)

/-- `TauCeti.derivationLieAlgebra R A` is contained in
`PaperLib.NonAssocRing.localDerivationSubmodule R A`. -/
theorem derivationLieAlgebra_toSubmodule_le_localDerivationSubmodule (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (TauCeti.derivationLieAlgebra R A).toSubmodule ≤ localDerivationSubmodule R A :=
  fun _ hD ↦ IsLocalDerivation.of_mem hD

/-- In a unital nonassociative `R`-algebra, every local derivation maps `1` to `0`. -/
theorem IsLocalDerivation.map_one_eq_zero {R A : Type*} [CommRing R] [NonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {φ : Module.End R A}
    (hφ : IsLocalDerivation R φ) :
    φ 1 = 0 := by
  obtain ⟨D, hD, hD1⟩ := hφ 1
  rw [← hD1]
  exact TauCeti.derivationLieAlgebra.apply_one_eq_zero ⟨D, hD⟩

/-- Conjugation by a multiplicative `R`-linear equivalence preserves and reflects
`PaperLib.NonAssocRing.IsLocalDerivation`. -/
theorem isLocalDerivation_conj_iff {R A B : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) {φ : Module.End R A} :
    IsLocalDerivation R (e.conj φ) ↔ IsLocalDerivation R φ := by
  have he_symm : ∀ u v : B, e.symm (u * v) = e.symm u * e.symm v := fun u v ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply])
  constructor
  · intro h x
    obtain ⟨D, hD, hDx⟩ := h (e x)
    refine ⟨e.symm.lieConj D, (TauCeti.lieConj_mem_derivationLieAlgebra_iff he_symm).mpr hD, ?_⟩
    simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm] at hDx ⊢
    rw [hDx, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · intro h y
    obtain ⟨D, hD, hDy⟩ := h (e.symm y)
    refine ⟨e.lieConj D, (TauCeti.lieConj_mem_derivationLieAlgebra_iff he).mpr hD, ?_⟩
    simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, hDy]

end LocalDerivationSubmoduleAndUnital

/-! ### 2. 2-local derivations -/

section TwoLocalDerivation

/-- A map `Δ : A → A` (not assumed additive or `R`-linear) on a (not necessarily associative or
unital) `R`-algebra `A` is a *2-local derivation* over `R` if for every pair `x, y : A` there
exists a derivation `D ∈ TauCeti.derivationLieAlgebra R A` agreeing with `Δ` at both `x` and
`y`. -/
def IsTwoLocalDerivation (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (Δ : A → A) : Prop :=
  ∀ x y : A, ∃ D ∈ TauCeti.derivationLieAlgebra R A, D x = Δ x ∧ D y = Δ y

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Definitional unfolding of `PaperLib.NonAssocRing.IsTwoLocalDerivation`. -/
theorem isTwoLocalDerivation_def {Δ : A → A} :
    IsTwoLocalDerivation R Δ ↔
      ∀ x y : A, ∃ D ∈ TauCeti.derivationLieAlgebra R A, D x = Δ x ∧ D y = Δ y :=
  (Iff.rfl)

/-- Pairwise realizer characterization of `PaperLib.NonAssocRing.IsTwoLocalDerivation`. -/
@[grind =]
theorem isTwoLocalDerivation_iff {Δ : A → A} :
    IsTwoLocalDerivation R Δ ↔
      ∀ x y : A, ∃ D ∈ TauCeti.derivationLieAlgebra R A, D x = Δ x ∧ D y = Δ y :=
  (Iff.rfl)

/-- Every derivation `D ∈ TauCeti.derivationLieAlgebra R A` is a 2-local derivation. -/
theorem IsTwoLocalDerivation.of_mem {D : Module.End R A}
    (hD : D ∈ TauCeti.derivationLieAlgebra R A) :
    IsTwoLocalDerivation R ⇑D :=
  fun _ _ ↦ ⟨D, hD, rfl, rfl⟩

/-- Every `R`-linear endomorphism whose underlying map is a 2-local derivation is a local
derivation. -/
theorem IsTwoLocalDerivation.isLocalDerivation {φ : Module.End R A}
    (hφ : IsTwoLocalDerivation R ⇑φ) :
    IsLocalDerivation R φ := fun x ↦ by
  obtain ⟨D, hD, hx, _⟩ := hφ x x
  exact ⟨D, hD, hx⟩

/-- Every 2-local derivation is homogeneous of degree `1` over `R`: `Δ (r • x) = r • Δ x`. -/
theorem IsTwoLocalDerivation.map_smul {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) (r : R)
    (x : A) :
    Δ (r • x) = r • Δ x := by
  obtain ⟨D, _, hrx, hx⟩ := hΔ (r • x) x
  rw [← hrx, D.map_smul, hx]

/-- Every 2-local derivation satisfies `IsHomogeneousMap R Δ`. -/
theorem IsTwoLocalDerivation.isHomogeneousMap {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) :
    IsHomogeneousMap R Δ :=
  fun r x ↦ hΔ.map_smul r x

/-- Every 2-local derivation maps `0` to `0`. -/
theorem IsTwoLocalDerivation.map_zero {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) :
    Δ 0 = 0 :=
  hΔ.isHomogeneousMap.map_zero

/-- Every 2-local derivation preserves negation: `Δ (-x) = -Δ x`. -/
theorem IsTwoLocalDerivation.map_neg {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) (x : A) :
    Δ (-x) = -Δ x := by
  simpa using hΔ.map_smul (-1 : R) x

/-- Every 2-local derivation obeys the Leibniz rule on squares: `Δ (x * x) = Δ x * x + x * Δ x`. -/
theorem IsTwoLocalDerivation.map_mul_self {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) (x : A) :
    Δ (x * x) = Δ x * x + x * Δ x := by
  obtain ⟨D, hD, hx2, hx⟩ := hΔ (x * x) x
  rw [← hx2, TauCeti.mem_derivationLieAlgebra.mp hD x x, hx]

/-- On any idempotent `x * x = x`, a 2-local derivation satisfies `Δ x = Δ x * x + x * Δ x`. -/
theorem IsTwoLocalDerivation.map_idempotent {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ)
    {x : A} (hx : x * x = x) :
    Δ x = Δ x * x + x * Δ x := by
  simpa only [hx] using hΔ.map_mul_self x

/-- Every 2-local derivation vanishes on any idempotent lying in `assocCenter A`. -/
theorem IsTwoLocalDerivation.apply_eq_zero_of_idempotent_mem_assocCenter {Δ : A → A}
    (hΔ : IsTwoLocalDerivation R Δ) {x : A} (hx : x * x = x) (hc : x ∈ assocCenter A) :
    Δ x = 0 := by
  obtain ⟨D, hD, hDx, _⟩ := hΔ x x
  rw [← hDx, derivationLieAlgebra_apply_eq_zero_of_idempotent_mem_assocCenter hD hx hc]

/-- The zero map `0 : A → A` is a 2-local derivation. -/
theorem IsTwoLocalDerivation.zero : IsTwoLocalDerivation R (0 : A → A) :=
  IsTwoLocalDerivation.of_mem (TauCeti.derivationLieAlgebra R A).zero_mem

/-- The negation of a 2-local derivation is a 2-local derivation. -/
theorem IsTwoLocalDerivation.neg {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) :
    IsTwoLocalDerivation R (-Δ) := fun x y ↦ by
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y
  exact ⟨-D, (TauCeti.derivationLieAlgebra R A).neg_mem hD,
    by simp [hx], by simp [hy]⟩

/-- Scaling a 2-local derivation by `r : R` yields a 2-local derivation. -/
theorem IsTwoLocalDerivation.smul {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) (r : R) :
    IsTwoLocalDerivation R (r • Δ) := fun x y ↦ by
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y
  exact ⟨r • D, (TauCeti.derivationLieAlgebra R A).smul_mem r hD,
    by simp [hx], by simp [hy]⟩

/-- Adding a global derivation `D₀ ∈ TauCeti.derivationLieAlgebra R A` to a 2-local derivation
yields a 2-local derivation. -/
theorem IsTwoLocalDerivation.add_of_mem {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ)
    {D₀ : Module.End R A} (hD₀ : D₀ ∈ TauCeti.derivationLieAlgebra R A) :
    IsTwoLocalDerivation R (fun x ↦ Δ x + D₀ x) := fun x y ↦ by
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y
  exact ⟨D + D₀, (TauCeti.derivationLieAlgebra R A).add_mem hD hD₀,
    by rw [LinearMap.add_apply, hx], by rw [LinearMap.add_apply, hy]⟩

/-- Subtracting a global derivation `D₀ ∈ TauCeti.derivationLieAlgebra R A` from a 2-local
derivation yields a 2-local derivation. -/
theorem IsTwoLocalDerivation.sub_of_mem {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ)
    {D₀ : Module.End R A} (hD₀ : D₀ ∈ TauCeti.derivationLieAlgebra R A) :
    IsTwoLocalDerivation R (fun x ↦ Δ x - D₀ x) := fun x y ↦ by
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y
  exact ⟨D - D₀, (TauCeti.derivationLieAlgebra R A).sub_mem hD hD₀,
    by rw [LinearMap.sub_apply, hx], by rw [LinearMap.sub_apply, hy]⟩

end TwoLocalDerivation

section TwoLocalDerivationUnitalAndTransport

/-- In a unital nonassociative `R`-algebra, every 2-local derivation maps `1` to `0`. -/
theorem IsTwoLocalDerivation.map_one_eq_zero {R A : Type*} [CommRing R] [NonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {Δ : A → A}
    (hΔ : IsTwoLocalDerivation R Δ) :
    Δ 1 = 0 := by
  obtain ⟨D, hD, hD1, _⟩ := hΔ 1 1
  rw [← hD1]
  exact TauCeti.derivationLieAlgebra.apply_one_eq_zero ⟨D, hD⟩

/-- Conjugation by a multiplicative `R`-linear equivalence preserves and reflects
`PaperLib.NonAssocRing.IsTwoLocalDerivation`. -/
theorem isTwoLocalDerivation_conj_iff {R A B : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) {Δ : A → A} :
    IsTwoLocalDerivation R (fun b ↦ e (Δ (e.symm b))) ↔ IsTwoLocalDerivation R Δ := by
  have he_symm : ∀ u v : B, e.symm (u * v) = e.symm u * e.symm v := fun u v ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply])
  constructor
  · intro h x y
    obtain ⟨D, hD, hx, hy⟩ := h (e x) (e y)
    refine ⟨e.symm.lieConj D, (TauCeti.lieConj_mem_derivationLieAlgebra_iff he_symm).mpr hD,
      ?_, ?_⟩
    · simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_symm] at hx ⊢
      rw [hx, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    · simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_symm] at hy ⊢
      rw [hy, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · intro h b₁ b₂
    obtain ⟨D, hD, hb₁, hb₂⟩ := h (e.symm b₁) (e.symm b₂)
    refine ⟨e.lieConj D, (TauCeti.lieConj_mem_derivationLieAlgebra_iff he).mpr hD, ?_, ?_⟩
    · simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, hb₁]
    · simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, hb₂]

end TwoLocalDerivationUnitalAndTransport

end PaperLib.NonAssocRing

namespace PaperLib

section AlgEquivTransport

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- Conjugation of `φ : Module.End R A` by an `R`-algebra equivalence `e : A ≃ₐ[R] B` preserves and
reflects `PaperLib.NonAssocRing.IsLocalDerivation`. -/
theorem AlgEquiv.isLocalDerivation_conj_iff (e : A ≃ₐ[R] B) {φ : Module.End R A} :
    PaperLib.NonAssocRing.IsLocalDerivation R (e.toLinearEquiv.conj φ) ↔
      PaperLib.NonAssocRing.IsLocalDerivation R φ :=
  PaperLib.NonAssocRing.isLocalDerivation_conj_iff e.toLinearEquiv (map_mul e)

/-- Conjugation of `Δ : A → A` by an `R`-algebra equivalence `e : A ≃ₐ[R] B` preserves and reflects
`PaperLib.NonAssocRing.IsTwoLocalDerivation`. -/
theorem AlgEquiv.isTwoLocalDerivation_conj_iff (e : A ≃ₐ[R] B) {Δ : A → A} :
    PaperLib.NonAssocRing.IsTwoLocalDerivation R (fun b ↦ e (Δ (e.symm b))) ↔
      PaperLib.NonAssocRing.IsTwoLocalDerivation R Δ :=
  PaperLib.NonAssocRing.isTwoLocalDerivation_conj_iff e.toLinearEquiv (map_mul e)

end AlgEquivTransport

end PaperLib

namespace PaperLib.NonAssocRing

open _root_.NonAssocRing

/-! ### 3. Centroid subalgebra, center isomorphism, and derivation compatibility -/

section CentroidSubalgebra

/-- The *centroid subalgebra* $\Gamma_R(A) \subseteq \mathrm{End}_R(A)$ of all `R`-linear centroid
maps on a unital nonassociative `R`-algebra `A`. -/
def centroidSubalgebra (R A : Type*) [CommRing R] [NonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] : Subalgebra R (Module.End R A) where
  carrier := {φ | IsCentroidMap φ}
  mul_mem' hφ hψ := hφ.comp hψ
  one_mem' := isCentroidMap_id
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := isCentroidMap_zero
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isCentroidMap_id.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.centroidSubalgebra`. -/
theorem centroidSubalgebra_def (R A : Type*) [CommRing R] [NonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] :
    (centroidSubalgebra R A : Set (Module.End R A)) = {φ | IsCentroidMap φ} :=
  (rfl)

/-- Membership characterization for `PaperLib.NonAssocRing.centroidSubalgebra`. -/
@[simp, grind =]
theorem mem_centroidSubalgebra_iff {R A : Type*} [CommRing R] [NonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {φ : Module.End R A} :
    φ ∈ centroidSubalgebra R A ↔ IsCentroidMap φ :=
  (Iff.rfl)

/-- The underlying `R`-submodule of `PaperLib.NonAssocRing.centroidSubalgebra R A` is
`NonAssocRing.centroidSubmodule R A`. -/
theorem toSubmodule_centroidSubalgebra (R A : Type*) [CommRing R] [NonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] :
    (centroidSubalgebra R A).toSubmodule = centroidSubmodule R A :=
  Submodule.ext fun _ ↦ mem_centroidSubalgebra_iff.trans mem_centroidSubmodule_iff.symm

end CentroidSubalgebra

section CentroidAlgEquivCenter

/-- Canonical `R`-algebra isomorphism $\Gamma_R(A) \simeq_R Z(A)$ for a unital associative
`R`-algebra `A`, sending `φ` to `φ 1` with inverse `z ↦ LinearMap.mulLeft R z`. -/
def centroidAlgEquivCenter (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    centroidSubalgebra R A ≃ₐ[R] Subalgebra.center R A where
  toFun φ := ⟨(φ : Module.End R A) 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
    rw [← φ.property.apply_eq_mul_map_one x, φ.property.apply_eq_map_one_mul x]⟩
  invFun z := ⟨LinearMap.mulLeft R (z : A),
    mem_centroidSubalgebra_iff.mpr <| isCentroidMap_iff.mpr fun x y ↦ by
      have hz : ∀ u : A, u * (z : A) = (z : A) * u := Subalgebra.mem_center_iff.mp z.property
      simp only [LinearMap.mulLeft_apply]
      exact ⟨(mul_assoc (z : A) x y).symm,
        by rw [← mul_assoc (z : A) x y, ← hz x, mul_assoc x (z : A) y]⟩⟩
  left_inv φ := Subtype.ext φ.property.eq_mulLeft_map_one.symm
  right_inv z := Subtype.ext (mul_one (z : A))
  map_mul' φ ψ := Subtype.ext (φ.property.apply_eq_map_one_mul ((ψ : Module.End R A) 1))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Underlying central element of `PaperLib.NonAssocRing.centroidAlgEquivCenter R A φ`. -/
theorem centroidAlgEquivCenter_def (φ : centroidSubalgebra R A) :
    centroidAlgEquivCenter R A φ =
      ⟨(φ : Module.End R A) 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
        rw [← φ.property.apply_eq_mul_map_one x, φ.property.apply_eq_map_one_mul x]⟩ :=
  (rfl)

/-- Forward evaluation of `PaperLib.NonAssocRing.centroidAlgEquivCenter R A` in `A`. -/
@[simp, grind =]
theorem centroidAlgEquivCenter_apply (φ : centroidSubalgebra R A) :
    (centroidAlgEquivCenter R A φ : A) = (φ : Module.End R A) 1 :=
  (rfl)

/-- Inverse evaluation of `PaperLib.NonAssocRing.centroidAlgEquivCenter R A` in
`Module.End R A`. -/
@[simp, grind =]
theorem centroidAlgEquivCenter_symm_apply (z : Subalgebra.center R A) :
    ((centroidAlgEquivCenter R A).symm z : Module.End R A) = LinearMap.mulLeft R (z : A) :=
  (rfl)

/-- Pointwise evaluation of `(PaperLib.NonAssocRing.centroidAlgEquivCenter R A).symm z` on
`x : A`. -/
theorem centroidAlgEquivCenter_symm_apply_apply (z : Subalgebra.center R A) (x : A) :
    ((centroidAlgEquivCenter R A).symm z : Module.End R A) x = (z : A) * x :=
  (rfl)

end CentroidAlgEquivCenter

section CentroidDerivationCompatibility

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Post-composing a derivation `D ∈ TauCeti.derivationLieAlgebra R A` with a centroid map
`φ : Module.End R A` yields a derivation `φ.comp D ∈ TauCeti.derivationLieAlgebra R A`. -/
theorem IsCentroidMap.comp_mem_derivationLieAlgebra {φ : Module.End R A} (hφ : IsCentroidMap φ)
    {D : Module.End R A} (hD : D ∈ TauCeti.derivationLieAlgebra R A) :
    φ.comp D ∈ TauCeti.derivationLieAlgebra R A := by
  rw [TauCeti.mem_derivationLieAlgebra] at hD ⊢
  intro x y
  rw [LinearMap.comp_apply, hD x y, map_add, hφ.map_mul_right (D x) y, hφ.map_mul_left x (D y)]
  rfl

/-- Post-composing a local derivation with a centroid map yields a local derivation. -/
theorem IsCentroidMap.comp_isLocalDerivation {φ : Module.End R A} (hφ : IsCentroidMap φ)
    {ψ : Module.End R A} (hψ : IsLocalDerivation R ψ) :
    IsLocalDerivation R (φ.comp ψ) := fun x ↦ by
  obtain ⟨D, hD, hx⟩ := hψ x
  exact ⟨φ.comp D, IsCentroidMap.comp_mem_derivationLieAlgebra hφ hD, by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx]⟩

/-- Post-composing a 2-local derivation with a centroid map yields a 2-local derivation. -/
theorem IsCentroidMap.comp_isTwoLocalDerivation {φ : Module.End R A} (hφ : IsCentroidMap φ)
    {Δ : A → A} (hΔ : IsTwoLocalDerivation R Δ) :
    IsTwoLocalDerivation R (φ ∘ Δ) := fun x y ↦ by
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y
  exact ⟨φ.comp D, IsCentroidMap.comp_mem_derivationLieAlgebra hφ hD,
    by simp [hx], by simp [hy]⟩

/-- The commutator `φ.comp D - D.comp φ` of a centroid map `φ` with any derivation
`D ∈ TauCeti.derivationLieAlgebra R A` is again a centroid map. -/
theorem IsCentroidMap.commutator_isCentroidMap {φ : Module.End R A} (hφ : IsCentroidMap φ)
    {D : Module.End R A} (hD : D ∈ TauCeti.derivationLieAlgebra R A) :
    IsCentroidMap (φ.comp D - D.comp φ) := by
  rw [TauCeti.mem_derivationLieAlgebra] at hD
  rw [isCentroidMap_iff]
  intro x y
  constructor
  · calc
      (φ.comp D - D.comp φ) (x * y)
        = φ (D x * y + x * D y) - D (φ x * y) := by
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, hD x y, hφ.map_mul_right x y]
      _ = (φ (D x) * y + φ x * D y) - (D (φ x) * y + φ x * D y) := by
            rw [map_add, hφ.map_mul_right (D x) y, hφ.map_mul_right x (D y), hD (φ x) y]
      _ = (φ (D x) - D (φ x)) * y := by rw [add_sub_add_right_eq_sub, sub_mul]
      _ = (φ.comp D - D.comp φ) x * y := rfl
  · calc
      (φ.comp D - D.comp φ) (x * y)
        = φ (D x * y + x * D y) - D (x * φ y) := by
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, hD x y, hφ.map_mul_left x y]
      _ = (D x * φ y + x * φ (D y)) - (D x * φ y + x * D (φ y)) := by
            rw [map_add, hφ.map_mul_left (D x) y, hφ.map_mul_left x (D y), hD x (φ y)]
      _ = x * (φ (D y) - D (φ y)) := by rw [add_sub_add_left_eq_sub, mul_sub]
      _ = x * (φ.comp D - D.comp φ) y := rfl

end CentroidDerivationCompatibility

/-! ### 4. Concrete benchmark witnesses over `ℚ` -/

section ProductWitnesses

/-- Over every commutative ring `R`, the derivation Lie algebra of `R × R` is trivial. -/
theorem derivationLieAlgebra_prod_self_eq_bot (R : Type*) [CommRing R] :
    TauCeti.derivationLieAlgebra R (R × R) = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [LieSubalgebra.mem_bot]
  have he₁ : D (1, 0) = 0 :=
    derivationLieAlgebra_apply_eq_zero_of_idempotent_mem_assocCenter hD
      (by ext <;> simp)
      ((mem_assocCenter_iff_mem_commCenter (R := R)).mpr
        (mem_commCenter_iff.mpr fun x ↦ mul_comm _ x))
  have he₂ : D (0, 1) = 0 :=
    derivationLieAlgebra_apply_eq_zero_of_idempotent_mem_assocCenter hD
      (by ext <;> simp)
      ((mem_assocCenter_iff_mem_commCenter (R := R)).mpr
        (mem_commCenter_iff.mpr fun x ↦ mul_comm _ x))
  apply LinearMap.ext
  rintro ⟨a, b⟩
  have hab : ((a, b) : R × R) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  rw [hab, map_add, map_smul, map_smul, he₁, he₂, smul_zero, smul_zero, add_zero]
  rfl

/-- On `ℚ × ℚ`, a `ℚ`-linear endomorphism is a local derivation if and only if it is `0`. -/
theorem isLocalDerivation_rat_prod_iff_eq_zero {φ : Module.End ℚ (ℚ × ℚ)} :
    IsLocalDerivation ℚ φ ↔ φ = 0 := by
  constructor
  · intro hφ
    apply LinearMap.ext
    intro x
    obtain ⟨D, hD, hDx⟩ := hφ x
    rw [derivationLieAlgebra_prod_self_eq_bot ℚ, LieSubalgebra.mem_bot] at hD
    subst hD
    rw [← hDx]
  · rintro rfl
    exact IsLocalDerivation.zero

/-- Negative benchmark witness: `LinearMap.id` on `ℚ × ℚ` is not a local derivation. -/
theorem not_isLocalDerivation_id_rat_prod :
    ¬ IsLocalDerivation ℚ (LinearMap.id : Module.End ℚ (ℚ × ℚ)) := by
  rw [isLocalDerivation_rat_prod_iff_eq_zero]
  intro h
  have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
  exact one_ne_zero h1

end ProductWitnesses

section TrivSqZeroExtWitnesses

/-- Any `R`-linear endomorphism `L : Module.End R M` of a symmetric `R`-bimodule `M` induces an
`R`-linear endomorphism `(r, m) ↦ (0, L m)` of `TrivSqZeroExt R M`. -/
def trivSqZeroExtDerivationOfLinear {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L : Module.End R M) : Module.End R (TrivSqZeroExt R M) :=
  (TrivSqZeroExt.inrHom R M).comp (L.comp (TrivSqZeroExt.sndHom R M))

/-- Definitional unfolding of `PaperLib.NonAssocRing.trivSqZeroExtDerivationOfLinear`. -/
theorem trivSqZeroExtDerivationOfLinear_def {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (L : Module.End R M) :
    trivSqZeroExtDerivationOfLinear L =
      (TrivSqZeroExt.inrHom R M).comp (L.comp (TrivSqZeroExt.sndHom R M)) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.NonAssocRing.trivSqZeroExtDerivationOfLinear`. -/
@[simp, grind =]
theorem trivSqZeroExtDerivationOfLinear_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (L : Module.End R M) (x : TrivSqZeroExt R M) :
    trivSqZeroExtDerivationOfLinear L x = TrivSqZeroExt.inr (L x.snd) :=
  (rfl)

/-- For any commutative ring `R`, symmetric `R`-bimodule `M`, and `L : Module.End R M`, the map
`PaperLib.NonAssocRing.trivSqZeroExtDerivationOfLinear L` lies in
`TauCeti.derivationLieAlgebra R (TrivSqZeroExt R M)`. -/
theorem trivSqZeroExtDerivationOfLinear_mem_derivationLieAlgebra {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (L : Module.End R M) :
    trivSqZeroExtDerivationOfLinear L ∈
      TauCeti.derivationLieAlgebra R (TrivSqZeroExt R M) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro x y
  ext
  · simp
  · simp only [trivSqZeroExtDerivationOfLinear_apply, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
      map_add, map_smul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inr,
      zero_smul, add_zero, zero_add]
    exact add_comm _ _

/-- Over a field `F`, any degree-`1` homogeneous map `H : HomogeneousMap F M M` on a symmetric
`F`-bimodule `M` induces a 2-local derivation `x ↦ TrivSqZeroExt.inr (H x.snd)` on
`TrivSqZeroExt F M`. -/
theorem isTwoLocalDerivation_trivSqZeroExt_of_homogeneousMap {F M : Type*} [Field F]
    [AddCommGroup M] [Module F M] [Module Fᵐᵒᵖ M] [IsCentralScalar F M]
    (H : HomogeneousMap F M M) :
    IsTwoLocalDerivation F (fun x : TrivSqZeroExt F M ↦ TrivSqZeroExt.inr (H x.snd)) := by
  intro x y
  obtain ⟨L, hLx, hLy⟩ := HomogeneousMap.exists_linearMap_eq_pair H x.snd y.snd
  exact ⟨trivSqZeroExtDerivationOfLinear L,
    trivSqZeroExtDerivationOfLinear_mem_derivationLieAlgebra L,
    by simp [hLx], by simp [hLy]⟩

-- Concrete rational map on `TrivSqZeroExt ℚ (Fin 2 → ℚ)` sending `(r, (x₁, x₂))` to
-- `TrivSqZeroExt.inr ![x₁ ^ 2 / x₂, 0]` when `x₂ ≠ 0` and `0` when `x₂ = 0`.
private def ratSqZeroTwoLocalWitness (z : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    TrivSqZeroExt ℚ (Fin 2 → ℚ) :=
  if z.snd 1 ≠ 0 then
    TrivSqZeroExt.inr ![z.snd 0 ^ 2 / z.snd 1, 0]
  else
    0

private lemma ratSqZeroTwoLocalWitness_def (z : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    ratSqZeroTwoLocalWitness z =
      if z.snd 1 ≠ 0 then TrivSqZeroExt.inr ![z.snd 0 ^ 2 / z.snd 1, 0] else 0 :=
  (rfl)

private lemma ratSqZeroTwoLocalWitness_apply_of_ne_zero {z : TrivSqZeroExt ℚ (Fin 2 → ℚ)}
    (hz : z.snd 1 ≠ 0) :
    ratSqZeroTwoLocalWitness z = TrivSqZeroExt.inr ![z.snd 0 ^ 2 / z.snd 1, 0] := by
  simp [ratSqZeroTwoLocalWitness_def, hz]

private lemma ratSqZeroTwoLocalWitness_apply_of_eq_zero {z : TrivSqZeroExt ℚ (Fin 2 → ℚ)}
    (hz : z.snd 1 = 0) :
    ratSqZeroTwoLocalWitness z = 0 := by
  simp [ratSqZeroTwoLocalWitness_def, hz]

private lemma ratSqZeroTwoLocalWitness_eq_inr_rational :
    ratSqZeroTwoLocalWitness = fun z : TrivSqZeroExt ℚ (Fin 2 → ℚ) ↦
      TrivSqZeroExt.inr
        (HomogeneousMap.rational
          (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)
          (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1)
          (![1, 0] : Fin 2 → ℚ) z.snd) := by
  funext z
  by_cases hz : z.snd 1 = 0
  · have hproj : LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1 z.snd = 0 := hz
    rw [ratSqZeroTwoLocalWitness_apply_of_eq_zero hz,
      HomogeneousMap.rational_apply_of_eq_zero hproj, TrivSqZeroExt.inr_zero]
  · have hproj : LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1 z.snd ≠ 0 := hz
    rw [ratSqZeroTwoLocalWitness_apply_of_ne_zero hz,
      HomogeneousMap.rational_apply_of_ne_zero hproj]
    congr 1
    funext i
    fin_cases i
    · simp [div_eq_mul_inv]
    · simp

private lemma isTwoLocalDerivation_ratSqZeroTwoLocalWitness :
    IsTwoLocalDerivation ℚ ratSqZeroTwoLocalWitness := by
  rw [ratSqZeroTwoLocalWitness_eq_inr_rational]
  exact isTwoLocalDerivation_trivSqZeroExt_of_homogeneousMap _

private lemma not_map_add_ratSqZeroTwoLocalWitness :
    ∃ x y : TrivSqZeroExt ℚ (Fin 2 → ℚ),
      ratSqZeroTwoLocalWitness (x + y) ≠
        ratSqZeroTwoLocalWitness x + ratSqZeroTwoLocalWitness y := by
  refine ⟨TrivSqZeroExt.inr ![1, 0], TrivSqZeroExt.inr ![0, 1], ?_⟩
  have hx : ratSqZeroTwoLocalWitness (TrivSqZeroExt.inr ![1, 0]) = 0 :=
    ratSqZeroTwoLocalWitness_apply_of_eq_zero rfl
  have hy : ratSqZeroTwoLocalWitness (TrivSqZeroExt.inr ![0, 1]) = 0 := by
    rw [ratSqZeroTwoLocalWitness_apply_of_ne_zero (by simp), TrivSqZeroExt.snd_inr]
    have hv : (![(0 : ℚ) ^ 2 / 1, 0] : Fin 2 → ℚ) = 0 := by
      funext i
      fin_cases i <;> simp
    exact (congrArg TrivSqZeroExt.inr hv).trans (TrivSqZeroExt.inr_zero ℚ)
  have hxy : ratSqZeroTwoLocalWitness
      (TrivSqZeroExt.inr (![1, 0] : Fin 2 → ℚ) + TrivSqZeroExt.inr ![0, 1]) =
      TrivSqZeroExt.inr ![1, 0] := by
    rw [ratSqZeroTwoLocalWitness_apply_of_ne_zero (by simp)]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hx, hy, add_zero, hxy]
  intro h
  have h0 := congrFun (congrArg TrivSqZeroExt.snd h) 0
  exact one_ne_zero h0

private lemma forall_derivation_ne_ratSqZeroTwoLocalWitness :
    ∀ D ∈ TauCeti.derivationLieAlgebra ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ)),
      (D : TrivSqZeroExt ℚ (Fin 2 → ℚ) → TrivSqZeroExt ℚ (Fin 2 → ℚ)) ≠
        ratSqZeroTwoLocalWitness := by
  intro D _ hEq
  obtain ⟨x, y, hne⟩ := not_map_add_ratSqZeroTwoLocalWitness
  exact hne (by rw [← hEq, map_add])

/-- On `TrivSqZeroExt ℚ (Fin 2 → ℚ)`, there exists a 2-local derivation over `ℚ` that is not
additive and hence is not a global derivation. -/
theorem exists_nonlinear_isTwoLocalDerivation_trivSqZeroExt_rat :
    ∃ Δ : TrivSqZeroExt ℚ (Fin 2 → ℚ) → TrivSqZeroExt ℚ (Fin 2 → ℚ),
      IsTwoLocalDerivation ℚ Δ ∧
      (∃ x y, Δ (x + y) ≠ Δ x + Δ y) ∧
      ∀ D ∈ TauCeti.derivationLieAlgebra ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ)),
        (D : TrivSqZeroExt ℚ (Fin 2 → ℚ) → TrivSqZeroExt ℚ (Fin 2 → ℚ)) ≠ Δ :=
  ⟨ratSqZeroTwoLocalWitness, isTwoLocalDerivation_ratSqZeroTwoLocalWitness,
    not_map_add_ratSqZeroTwoLocalWitness, forall_derivation_ne_ratSqZeroTwoLocalWitness⟩

end TrivSqZeroExtWitnesses

end PaperLib.NonAssocRing

end
