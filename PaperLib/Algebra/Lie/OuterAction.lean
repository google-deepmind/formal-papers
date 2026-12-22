module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# Abelian Semidirect Lie Extensions and Outer Action Representations

This module develops two closely linked constructions in Lie algebra representation theory over an
arbitrary commutative ring `R`, built directly on Mathlib's `LieAlgebra.SemiDirectSum` and
`Derivation`:

1. **Abelian semidirect extensions**:
   - Given a Lie `R`-algebra `L` and an abelian Lie `R`-algebra `K` carrying an `L`-module
     structure, `LieModule.toLieDerivationOfIsLieAbelian R L K : L →ₗ⁅R⁆ LieDerivation R K K`
     packages the module action as a Lie homomorphism into Lie derivations.
   - On `K ⋊⁅ψ⁆ L`, we establish the simplified abelian bracket formula
     `⁅⟨r₁, X₁⟩, ⟨r₂, X₂⟩⁆ = ⟨⁅X₁, r₂⁆ - ⁅X₂, r₁⁆, ⁅X₁, X₂⁆⟩`, show that the left summand
     `inlIdeal ψ = (projr ψ).ker` is an abelian Lie ideal whose underlying subalgebra equals
     `(inl ψ).range`, and construct the canonical quotient Lie isomorphism
     `quotientInlIdealEquiv ψ : ((K ⋊⁅ψ⁆ L) ⧸ inlIdeal ψ) ≃ₗ⁅R⁆ L`.
2. **Outer action representations**:
   - `LieAlgebra.AbelianLie M` equips an additive commutative group or `R`-module `M` with the
     trivial Lie bracket `⁅x, y⁆ = 0`, preventing any clash with associative commutator brackets
     when `M` is a commutative `R`-algebra `𝒜`.
   - Given a Lie action by derivations `φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜`,
     `LieAlgebra.derivationActionHom φ` defines the corresponding Lie derivation action on
     `AbelianLie 𝒜`, forming the outer semidirect Lie algebra `LieAlgebra.OuterSemidirect φ`.
   - For any `L`-Lie-module `H` that is also an `𝒜`-module over `R`,
     `LieAlgebra.outerActionEnd H φ ⟨r, X⟩ y = r.val • y + ⁅X, y⁆` preserves Lie brackets if and
     only if the derivation Leibniz compatibility
     `∀ X a y, ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆` holds
     (`LieAlgebra.outerActionEnd_map_lie_iff`), yielding the Lie representation
     `LieAlgebra.outerActionHom φ hcompat : OuterSemidirect φ →ₗ⁅R⁆ Module.End R H`.
3. **Canonical derivation-algebra instantiation**:
   - For a commutative `R`-algebra `A`, a subalgebra `S : Subalgebra R A`, and a Lie subalgebra
     `L : LieSubalgebra R (Derivation R A A)` preserving `S`, `LieAlgebra.restrictDerivationHom`
     restricts `L` to `Derivation R S S`.
   - The derivation commutator satisfies `⁅X, a • Y⁆ = X a • Y + a • ⁅X, Y⁆`
     (`LieAlgebra.derivation_lie_smul_right`), automatically yielding canonical outer action
     representations on `Derivation R A A`, on every `S`-stable `L`-Lie-submodule `H`, and on
     every `S`-stable Lie ideal `I` of `L`.
4. **Nontrivial positive and negative witnesses**:
   - Concrete witnesses on `MvPolynomial (Fin 2) ℚ` using `MvPolynomial.pderiv` show that
     `outerActionHom` and `derivationOuterActionHom` are nontrivial Lie homomorphisms, while
     dropping the Leibniz compatibility produces an explicit bracket-preservation failure.

## Main declarations

* `LieModule.toLieDerivationOfIsLieAbelian`: Lie module action on an abelian Lie algebra as a
  Lie homomorphism into `LieDerivation R K K`.
* `LieAlgebra.SemiDirectSum.lie_eq_mk_of_isLieAbelian`,
  `LieAlgebra.SemiDirectSum.lie_mk_toLieDerivation`,
  `LieAlgebra.SemiDirectSum.inlIdeal`,
  `LieAlgebra.SemiDirectSum.quotientInlIdealEquiv`: abelian semidirect extension bracket,
  abelian ideal, and quotient isomorphism.
* `LieAlgebra.AbelianLie`, `LieAlgebra.derivationActionHom`, `LieAlgebra.OuterSemidirect`:
  abelian Lie wrapper for a commutative `R`-algebra `𝒜` and its semidirect sum with `L`.
* `LieAlgebra.outerActionEnd`, `LieAlgebra.outerActionLinearMap`,
  `LieAlgebra.outerActionEnd_map_lie_iff`, `LieAlgebra.outerActionHom`:
  outer action operator, exact Leibniz equivalence, and Lie representation.
* `LieAlgebra.derivation_lie_smul_right`, `LieAlgebra.restrictDerivationHom`,
  `LieAlgebra.derivationOuterActionHom`, `LieAlgebra.derivationSubmoduleOuterActionHom`,
  `LieAlgebra.derivationIdealOuterActionHom`: canonical derivation-algebra instantiations.
* `LieAlgebra.outerActionHom_mvPolynomial_nontrivial`,
  `LieAlgebra.derivationOuterActionHom_mvPolynomial_nontrivial`,
  `LieAlgebra.outerActionEnd_mvPolynomial_not_map_lie`: positive and negative witnesses on
  `MvPolynomial (Fin 2) ℚ`.

## References

* Bibhash Mondal, Ripan Saha, *Nijenhuis operators on Leibniz algebras*, arXiv:2306.06428 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Abelian semidirect extensions -/

namespace LieModule

section AbelianAction

variable (R L K : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing K] [LieAlgebra R K] [IsLieAbelian K]
  [LieRingModule L K] [LieModule R L K]

/-- Given a Lie `R`-module `K` over `L` whose own Lie bracket is abelian, the module action
`x ↦ (k ↦ ⁅x, k⁆)` defines a Lie algebra homomorphism `L →ₗ⁅R⁆ LieDerivation R K K`. -/
def toLieDerivationOfIsLieAbelian : L →ₗ⁅R⁆ LieDerivation R K K where
  toFun x :=
    { toLinearMap := LieModule.toEnd R L K x
      leibniz' := fun a b ↦ by
        simp only [trivial_lie_zero K K, map_zero, sub_self] }
  map_add' x y := by
    ext k
    exact add_lie x y k
  map_smul' c x := by
    ext k
    exact smul_lie c x k
  map_lie' {x y} := by
    ext k
    rw [LieDerivation.commutator_apply]
    change ⁅⁅x, y⁆, k⁆ = ⁅x, ⁅y, k⁆⁆ - ⁅y, ⁅x, k⁆⁆
    rw [leibniz_lie]
    abel

theorem toLieDerivationOfIsLieAbelian_def (x : L) :
    toLieDerivationOfIsLieAbelian R L K x =
      { toLinearMap := LieModule.toEnd R L K x
        leibniz' := fun a b ↦ by simp only [trivial_lie_zero K K, map_zero, sub_self] } :=
  rfl

@[simp, grind =]
theorem toLieDerivationOfIsLieAbelian_apply (x : L) (k : K) :
    toLieDerivationOfIsLieAbelian R L K x k = ⁅x, k⁆ :=
  rfl

@[simp, grind =]
theorem toLieDerivationOfIsLieAbelian_toLinearMap (x : L) :
    (toLieDerivationOfIsLieAbelian R L K x : K →ₗ[R] K) = LieModule.toEnd R L K x :=
  rfl

end AbelianAction

end LieModule

namespace LieAlgebra

namespace SemiDirectSum

section General

variable {R K L : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [LieRing L] [LieAlgebra R L]
variable (ψ : L →ₗ⁅R⁆ LieDerivation R K K)

/-- The bracket of a right-factor element with a left-factor element in `K ⋊⁅ψ⁆ L` applies the
twisting derivation `ψ`. -/
theorem lie_inr_inl (x : L) (k : K) :
    ⁅inr ψ x, inl ψ k⁆ = inl ψ (ψ x k) := by
  ext <;> simp

/-- The bracket of a left-factor element with a right-factor element in `K ⋊⁅ψ⁆ L` is the
negation of the twisting derivation action. -/
theorem lie_inl_inr (k : K) (x : L) :
    ⁅inl ψ k, inr ψ x⁆ = -inl ψ (ψ x k) := by
  ext <;> simp

/-- The left summand of `K ⋊⁅ψ⁆ L` viewed as a Lie ideal, namely the kernel of the canonical
projection `projr ψ`. -/
def inlIdeal : LieIdeal R (K ⋊⁅ψ⁆ L) :=
  (projr ψ).ker

theorem inlIdeal_def : inlIdeal ψ = (projr ψ).ker :=
  rfl

@[simp, grind =]
theorem mem_inlIdeal_iff {z : K ⋊⁅ψ⁆ L} : z ∈ inlIdeal ψ ↔ z.right = 0 :=
  Iff.rfl

/-- The underlying Lie subalgebra of `(projr ψ).ker` coincides with `(inl ψ).range`. -/
theorem ker_projr_toLieSubalgebra_eq_range_inl :
    ((projr ψ).ker : LieSubalgebra R (K ⋊⁅ψ⁆ L)) = (inl ψ).range :=
  (IsExtension.exact (i := inl ψ) (p := projr ψ)).symm

/-- The underlying Lie subalgebra of `inlIdeal ψ` coincides with `(inl ψ).range`. -/
theorem inlIdeal_toLieSubalgebra_eq_range_inl :
    (inlIdeal ψ : LieSubalgebra R (K ⋊⁅ψ⁆ L)) = (inl ψ).range :=
  ker_projr_toLieSubalgebra_eq_range_inl ψ

/-- Membership in `inlIdeal ψ` is equivalent to membership in `(inl ψ).range`. -/
theorem mem_inlIdeal_iff_mem_range_inl {z : K ⋊⁅ψ⁆ L} :
    z ∈ inlIdeal ψ ↔ z ∈ (inl ψ).range := by
  rw [← inlIdeal_toLieSubalgebra_eq_range_inl ψ]
  rfl

/-- Canonical Lie algebra isomorphism `((K ⋊⁅ψ⁆ L) ⧸ inlIdeal ψ) ≃ₗ⁅R⁆ L` induced by the
surjective projection `projr ψ`. -/
noncomputable def quotientInlIdealEquiv :
    ((K ⋊⁅ψ⁆ L) ⧸ inlIdeal ψ) ≃ₗ⁅R⁆ L :=
  LieHom.quotKerEquivOfSurjective (projr ψ) (projr_surjective ψ)

theorem quotientInlIdealEquiv_def :
    quotientInlIdealEquiv ψ = LieHom.quotKerEquivOfSurjective (projr ψ) (projr_surjective ψ) :=
  rfl

@[simp, grind =]
theorem quotientInlIdealEquiv_mk (x : K ⋊⁅ψ⁆ L) :
    quotientInlIdealEquiv ψ (LieSubmodule.Quotient.mk (N := inlIdeal ψ) x) = x.right :=
  LieHom.quotKerEquivOfSurjective_apply_mk (projr ψ) (projr_surjective ψ) x

@[simp, grind =]
theorem quotientInlIdealEquiv_symm_apply (y : L) :
    (quotientInlIdealEquiv ψ).symm y =
      LieSubmodule.Quotient.mk (N := inlIdeal ψ) (inr ψ y) :=
  LieHom.quotKerEquivOfSurjective_symm_apply (projr ψ) (projr_surjective ψ) (inr ψ y)

end General

section Abelian

variable {R K L : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [IsLieAbelian K]
  [LieRing L] [LieAlgebra R L]
variable (ψ : L →ₗ⁅R⁆ LieDerivation R K K)

/-- Simplified Lie bracket formula on `K ⋊⁅ψ⁆ L` when `K` is an abelian Lie algebra. -/
theorem lie_eq_mk_of_isLieAbelian (x y : K ⋊⁅ψ⁆ L) :
    ⁅x, y⁆ = ⟨ψ x.right y.left - ψ y.right x.left, ⁅x.right, y.right⁆⟩ := by
  ext
  · change ⁅x.left, y.left⁆ + ψ x.right y.left - ψ y.right x.left = _
    rw [trivial_lie_zero K K, zero_add]
  · rfl

/-- Two left-factor elements in `K ⋊⁅ψ⁆ L` commute when `K` is abelian. -/
theorem lie_inl_inl_of_isLieAbelian (k₁ k₂ : K) :
    ⁅inl ψ k₁, inl ψ k₂⁆ = 0 := by
  rw [lie_eq_mk_of_isLieAbelian]
  ext <;> simp

/-- When `K` is abelian, `(inl ψ).range` is an abelian Lie subalgebra of `K ⋊⁅ψ⁆ L`. -/
instance instIsLieAbelianRangeInl : IsLieAbelian (inl ψ).range where
  trivial x y := by
    rcases x with ⟨_, ⟨k₁, rfl⟩⟩
    rcases y with ⟨_, ⟨k₂, rfl⟩⟩
    exact Subtype.ext (lie_inl_inl_of_isLieAbelian ψ k₁ k₂)

/-- When `K` is abelian, `(projr ψ).ker` is an abelian Lie ideal of `K ⋊⁅ψ⁆ L`. -/
instance instIsLieAbelianKerProjr : IsLieAbelian (projr ψ).ker where
  trivial x y := by
    apply Subtype.ext
    have hx : x.val.right = 0 := x.property
    have hy : y.val.right = 0 := y.property
    change ⁅x.val, y.val⁆ = 0
    rw [lie_eq_mk_of_isLieAbelian, hx, hy]
    ext <;> simp

/-- When `K` is abelian, `inlIdeal ψ` is an abelian Lie ideal of `K ⋊⁅ψ⁆ L`. -/
instance instIsLieAbelianInlIdeal : IsLieAbelian (inlIdeal ψ) :=
  instIsLieAbelianKerProjr ψ

/-- Exact abelian semidirect bracket formula for the extension constructed from a Lie `L`-module
action on an abelian Lie algebra `K`. -/
theorem lie_mk_toLieDerivation [LieRingModule L K] [LieModule R L K]
    (r₁ r₂ : K) (X₁ X₂ : L) :
    ⁅(⟨r₁, X₁⟩ : K ⋊⁅LieModule.toLieDerivationOfIsLieAbelian R L K⁆ L),
      (⟨r₂, X₂⟩ : K ⋊⁅LieModule.toLieDerivationOfIsLieAbelian R L K⁆ L)⁆ =
      ⟨⁅X₁, r₂⁆ - ⁅X₂, r₁⁆, ⁅X₁, X₂⁆⟩ :=
  lie_eq_mk_of_isLieAbelian (LieModule.toLieDerivationOfIsLieAbelian R L K) ⟨r₁, X₁⟩ ⟨r₂, X₂⟩

end Abelian

end SemiDirectSum

/-! ### 2. Abelian Lie wrapper and outer action representation -/

/-- Type wrapper equipping an additive commutative group or `R`-module `M` with the trivial
(abelian) Lie bracket `⁅x, y⁆ = 0`, preventing any clash with associative commutator brackets
when `M` is also a ring or algebra. -/
@[ext]
structure AbelianLie (M : Type*) where
  /-- The underlying element of `M`. -/
  val : M

namespace AbelianLie

/-- Canonical bijection `M ≃ AbelianLie M`. -/
def equiv (M : Type*) : M ≃ AbelianLie M where
  toFun := mk
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {M : Type*} (m : M) : equiv M m = ⟨m⟩ :=
  rfl

@[simp, grind =]
theorem equiv_symm_apply {M : Type*} (x : AbelianLie M) : (equiv M).symm x = x.val :=
  rfl

section AddCommGroup

variable {M : Type*} [AddCommGroup M]

/-- Additive commutative group structure on `AbelianLie M` transported from `M`. -/
instance instAddCommGroup : AddCommGroup (AbelianLie M) :=
  (equiv M).symm.addCommGroup

@[simp, grind =]
theorem val_zero : (0 : AbelianLie M).val = 0 :=
  rfl

@[simp, grind =]
theorem val_add (x y : AbelianLie M) : (x + y).val = x.val + y.val :=
  rfl

@[simp, grind =]
theorem val_neg (x : AbelianLie M) : (-x).val = -x.val :=
  rfl

@[simp, grind =]
theorem val_sub (x y : AbelianLie M) : (x - y).val = x.val - y.val :=
  rfl

/-- Trivial (zero) Lie bracket on `AbelianLie M`. -/
instance instBracket : Bracket (AbelianLie M) (AbelianLie M) :=
  ⟨fun _ _ ↦ 0⟩

@[simp, grind =]
theorem lie_eq_zero (x y : AbelianLie M) : ⁅x, y⁆ = 0 :=
  rfl

/-- Abelian `LieRing` structure on `AbelianLie M`. -/
instance instLieRing : LieRing (AbelianLie M) where
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- `AbelianLie M` is an abelian Lie ring. -/
instance instIsLieAbelian : IsLieAbelian (AbelianLie M) :=
  ⟨fun _ _ ↦ rfl⟩

variable {R : Type*} [CommRing R] [Module R M]

/-- `R`-module structure on `AbelianLie M` transported from `M`. -/
instance instModule : Module R (AbelianLie M) :=
  ({ (equiv M).symm with map_add' _ _ := rfl : AbelianLie M ≃+ M }).module R

@[simp, grind =]
theorem val_smul (c : R) (x : AbelianLie M) : (c • x).val = c • x.val :=
  rfl

/-- Abelian `LieAlgebra R` structure on `AbelianLie M`. -/
instance instLieAlgebra : LieAlgebra R (AbelianLie M) where
  lie_smul c _ _ := (smul_zero c).symm

end AddCommGroup

section LinearEquiv

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Canonical `R`-linear equivalence `M ≃ₗ[R] AbelianLie M`. -/
def linearEquiv : M ≃ₗ[R] AbelianLie M where
  toEquiv := equiv M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem linearEquiv_apply (m : M) : linearEquiv R M m = ⟨m⟩ :=
  rfl

@[simp, grind =]
theorem linearEquiv_symm_apply (x : AbelianLie M) : (linearEquiv R M).symm x = x.val :=
  rfl

end LinearEquiv

end AbelianLie

section OuterSemidirect

variable {R 𝒜 L : Type*} [CommRing R] [CommRing 𝒜] [Algebra R 𝒜] [LieRing L] [LieAlgebra R L]

/-- Lift a Lie algebra action by derivations `φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜` to a Lie algebra
homomorphism into Lie derivations of the abelian Lie algebra `AbelianLie 𝒜`. -/
def derivationActionHom (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) :
    L →ₗ⁅R⁆ LieDerivation R (AbelianLie 𝒜) (AbelianLie 𝒜) where
  toFun X :=
    { toLinearMap :=
        { toFun r := ⟨φ X r.val⟩
          map_add' r₁ r₂ := by
            apply AbelianLie.ext
            exact (φ X).map_add r₁.val r₂.val
          map_smul' c r := by
            apply AbelianLie.ext
            exact (φ X).map_smul c r.val }
      leibniz' := fun _ _ ↦ by
        apply AbelianLie.ext
        simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, map_zero, sub_self] }
  map_add' X Y := by
    ext r
    change (φ (X + Y)) r.val = φ X r.val + φ Y r.val
    rw [map_add]
    exact add_apply (φ X) (φ Y) r.val
  map_smul' c X := by
    ext r
    change (φ (c • X)) r.val = c • φ X r.val
    rw [map_smul]
    exact smul_apply (φ X) c r.val
  map_lie' {X Y} := by
    ext r
    rw [LieDerivation.commutator_apply]
    change (φ ⁅X, Y⁆ r.val) = φ X (φ Y r.val) - φ Y (φ X r.val)
    rw [LieHom.map_lie, Derivation.commutator_apply]

theorem derivationActionHom_def (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (X : L) (r : AbelianLie 𝒜) :
    derivationActionHom φ X r = ⟨φ X r.val⟩ :=
  rfl

@[simp, grind =]
theorem derivationActionHom_apply_apply (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (X : L)
    (r : AbelianLie 𝒜) :
    derivationActionHom φ X r = ⟨φ X r.val⟩ :=
  rfl

theorem derivationActionHom_apply_val (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (X : L)
    (r : AbelianLie 𝒜) :
    (derivationActionHom φ X r).val = φ X r.val :=
  rfl

/-- The outer semidirect Lie algebra `AbelianLie 𝒜 ⋊⁅derivationActionHom φ⁆ L` formed from a
commutative `R`-algebra `𝒜` acted on by `L` via derivations `φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜`. -/
abbrev OuterSemidirect (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) : Type _ :=
  SemiDirectSum (AbelianLie 𝒜) L (derivationActionHom φ)

/-- Exact Lie bracket formula in `OuterSemidirect φ`:
`⁅⟨r₁, X₁⟩, ⟨r₂, X₂⟩⁆ = ⟨⟨φ X₁ r₂.val - φ X₂ r₁.val⟩, ⁅X₁, X₂⁆⟩`. -/
theorem outerSemidirect_lie_mk (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜)
    (r₁ r₂ : AbelianLie 𝒜) (X₁ X₂ : L) :
    ⁅(⟨r₁, X₁⟩ : OuterSemidirect φ), (⟨r₂, X₂⟩ : OuterSemidirect φ)⁆ =
      ⟨⟨φ X₁ r₂.val - φ X₂ r₁.val⟩, ⁅X₁, X₂⁆⟩ := by
  rw [SemiDirectSum.lie_eq_mk_of_isLieAbelian]
  rfl

end OuterSemidirect

section OuterAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R 𝒜 L : Type*} [CommRing R] [CommRing 𝒜] [Algebra R 𝒜]
  [LieRing L] [LieAlgebra R L]
variable (H : Type*) [AddCommGroup H] [Module R H] [LieRingModule L H] [LieModule R L H]
  [Module 𝒜 H] [IsScalarTower R 𝒜 H]

/-- For `u = ⟨r, X⟩` in `OuterSemidirect φ`, the `R`-linear endomorphism of `H` given by
`y ↦ r.val • y + ⁅X, y⁆`. -/
def outerActionEnd (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (u : OuterSemidirect φ) :
    Module.End R H where
  toFun y := u.left.val • y + ⁅u.right, y⁆
  map_add' y₁ y₂ := by
    rw [smul_add, lie_add]
    abel
  map_smul' c y := by
    simp only [RingHom.id_apply, smul_add, lie_smul]
    congr 1
    rw [← algebraMap_smul 𝒜 c y, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]

theorem outerActionEnd_def (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (u : OuterSemidirect φ) (y : H) :
    outerActionEnd H φ u y = u.left.val • y + ⁅u.right, y⁆ :=
  rfl

@[simp, grind =]
theorem outerActionEnd_apply (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (u : OuterSemidirect φ) (y : H) :
    outerActionEnd H φ u y = u.left.val • y + ⁅u.right, y⁆ :=
  rfl

/-- The outer action operator `u ↦ (y ↦ u.left.val • y + ⁅u.right, y⁆)` as an `R`-linear map
`OuterSemidirect φ →ₗ[R] Module.End R H`. -/
def outerActionLinearMap (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) :
    OuterSemidirect φ →ₗ[R] Module.End R H where
  toFun := outerActionEnd H φ
  map_add' u v := by
    ext y
    simp only [outerActionEnd_apply, LinearMap.add_apply, SemiDirectSum.add_eq_mk,
      AbelianLie.val_add, add_smul, add_lie]
    abel
  map_smul' c u := by
    ext y
    simp only [outerActionEnd_apply, RingHom.id_apply, LinearMap.smul_apply,
      SemiDirectSum.smul_eq_mk, AbelianLie.val_smul, smul_add, smul_assoc, smul_lie]

theorem outerActionLinearMap_def (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (u : OuterSemidirect φ) :
    outerActionLinearMap H φ u = outerActionEnd H φ u :=
  rfl

@[simp, grind =]
theorem outerActionLinearMap_apply (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) (u : OuterSemidirect φ)
    (y : H) :
    outerActionLinearMap H φ u y = u.left.val • y + ⁅u.right, y⁆ :=
  rfl

/-- **Exact characterization of the outer action representation**: `outerActionEnd H φ` preserves
Lie brackets on `OuterSemidirect φ` if and only if the `L`-action and `𝒜`-module structure on `H`
satisfy the derivation Leibniz compatibility
`∀ X a y, ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆`. -/
theorem outerActionEnd_map_lie_iff (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜) :
    (∀ u v : OuterSemidirect φ,
      outerActionEnd H φ ⁅u, v⁆ = ⁅outerActionEnd H φ u, outerActionEnd H φ v⁆) ↔
    (∀ (X : L) (a : 𝒜) (y : H), ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆) := by
  constructor
  · intro h X a y
    have hbr := LinearMap.congr_fun
      (h (SemiDirectSum.inr (derivationActionHom φ) X)
        (SemiDirectSum.inl (derivationActionHom φ) ⟨a⟩)) y
    have hlhs :
        outerActionEnd H φ
          ⁅SemiDirectSum.inr (derivationActionHom φ) X,
            SemiDirectSum.inl (derivationActionHom φ) ⟨a⟩⁆ y = φ X a • y := by
      rw [SemiDirectSum.lie_inr_inl, outerActionEnd_apply]
      simp
    have hrhs :
        ⁅outerActionEnd H φ (SemiDirectSum.inr (derivationActionHom φ) X),
          outerActionEnd H φ (SemiDirectSum.inl (derivationActionHom φ) ⟨a⟩)⁆ y =
          ⁅X, a • y⁆ - a • ⁅X, y⁆ := by
      change outerActionEnd H φ (SemiDirectSum.inr (derivationActionHom φ) X)
          (outerActionEnd H φ (SemiDirectSum.inl (derivationActionHom φ) ⟨a⟩) y) -
        outerActionEnd H φ (SemiDirectSum.inl (derivationActionHom φ) ⟨a⟩)
          (outerActionEnd H φ (SemiDirectSum.inr (derivationActionHom φ) X) y) = _
      simp
    rw [hlhs, hrhs] at hbr
    exact eq_add_of_sub_eq hbr.symm
  · intro hcompat u v
    ext y
    change (⁅u, v⁆.left.val • y + ⁅⁅u, v⁆.right, y⁆) =
      outerActionEnd H φ u (outerActionEnd H φ v y) -
      outerActionEnd H φ v (outerActionEnd H φ u y)
    have hleft : ⁅u, v⁆.left.val = φ u.right v.left.val - φ v.right u.left.val := by
      rw [SemiDirectSum.lie_eq_mk_of_isLieAbelian]
      rfl
    have hright : ⁅u, v⁆.right = ⁅u.right, v.right⁆ := rfl
    rw [hleft, hright, sub_smul]
    simp only [outerActionEnd_apply, smul_add, lie_add, hcompat, smul_smul,
      mul_comm v.left.val u.left.val]
    have hjac : ⁅u.right, ⁅v.right, y⁆⁆ = ⁅⁅u.right, v.right⁆, y⁆ + ⁅v.right, ⁅u.right, y⁆⁆ :=
      leibniz_lie u.right v.right y
    rw [hjac]
    abel

/-- Failure of the derivation Leibniz compatibility implies that `outerActionEnd H φ` fails to
preserve the Lie bracket on `OuterSemidirect φ`. -/
theorem exists_outerActionEnd_bracket_ne_of_not_leibniz (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜)
    (hnot : ¬ ∀ (X : L) (a : 𝒜) (y : H), ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆) :
    ∃ u v : OuterSemidirect φ,
      outerActionEnd H φ ⁅u, v⁆ ≠ ⁅outerActionEnd H φ u, outerActionEnd H φ v⁆ := by
  by_contra hall
  push Not at hall
  exact hnot ((outerActionEnd_map_lie_iff H φ).mp hall)

variable {H}

/-- **Outer action representation**: under the derivation Leibniz compatibility
`∀ X a y, ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆`, the map
`⟨r, X⟩ ↦ (y ↦ r.val • y + ⁅X, y⁆)` is a Lie algebra representation
`OuterSemidirect φ →ₗ⁅R⁆ Module.End R H`. -/
def outerActionHom (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜)
    (hcompat : ∀ (X : L) (a : 𝒜) (y : H), ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆) :
    OuterSemidirect φ →ₗ⁅R⁆ Module.End R H where
  toLinearMap := outerActionLinearMap H φ
  map_lie' {u v} := (outerActionEnd_map_lie_iff H φ).mpr hcompat u v

theorem outerActionHom_def (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜)
    (hcompat : ∀ (X : L) (a : 𝒜) (y : H), ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆)
    (u : OuterSemidirect φ) :
    outerActionHom φ hcompat u = outerActionEnd H φ u :=
  rfl

@[simp, grind =]
theorem outerActionHom_apply (φ : L →ₗ⁅R⁆ Derivation R 𝒜 𝒜)
    (hcompat : ∀ (X : L) (a : 𝒜) (y : H), ⁅X, a • y⁆ = φ X a • y + a • ⁅X, y⁆)
    (u : OuterSemidirect φ) (y : H) :
    outerActionHom φ hcompat u y = u.left.val • y + ⁅u.right, y⁆ :=
  rfl

end OuterAction

/-! ### 3. Canonical derivation-algebra instantiation -/

section DerivationInstantiation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- In `Derivation R A A`, the commutator with an `A`-scaled derivation satisfies the Leibniz rule
`⁅X, a • Y⁆ = X a • Y + a • ⁅X, Y⁆`. -/
theorem derivation_lie_smul_right (X Y : Derivation R A A) (a : A) :
    ⁅X, a • Y⁆ = X a • Y + a • ⁅X, Y⁆ := by
  ext b
  rw [Derivation.commutator_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    Derivation.commutator_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [mul_sub, mul_comm (Y b) (X a)]
  abel

/-- Restriction of a Lie subalgebra `L` of `R`-derivations of `A` preserving a subalgebra
`S : Subalgebra R A` to a Lie algebra homomorphism `L →ₗ⁅R⁆ Derivation R S S`. -/
def restrictDerivationHom (S : Subalgebra R A) (L : LieSubalgebra R (Derivation R A A))
    (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S) :
    L →ₗ⁅R⁆ Derivation R S S where
  toFun X :=
    { toFun s := ⟨X.val s.val, hLS X.val X.property s.val s.property⟩
      map_add' s₁ s₂ := Subtype.ext (X.val.map_add s₁.val s₂.val)
      map_smul' c s := Subtype.ext (X.val.map_smul c s.val)
      map_one_eq_zero' := Subtype.ext X.val.map_one_eq_zero
      leibniz' s₁ s₂ := Subtype.ext (X.val.leibniz s₁.val s₂.val) }
  map_add' X Y := by
    ext s
    exact add_apply X.val Y.val s.val
  map_smul' c X := by
    ext s
    exact smul_apply X.val c s.val
  map_lie' {X Y} := by
    ext s
    rw [Derivation.commutator_apply]
    exact Derivation.commutator_apply s.val

theorem restrictDerivationHom_def (S : Subalgebra R A) (L : LieSubalgebra R (Derivation R A A))
    (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S) (X : L) (s : S) :
    restrictDerivationHom S L hLS X s = ⟨X.val s.val, hLS X.val X.property s.val s.property⟩ :=
  rfl

@[simp, grind =]
theorem restrictDerivationHom_apply_val (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (X : L) (s : S) :
    (restrictDerivationHom S L hLS X s : A) = X.val s.val :=
  rfl

/-- Leibniz compatibility for the `L`-action and `S`-scaling on `Derivation R A A`. -/
theorem derivation_lie_smul_subalgebra (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (X : L) (s : S) (Y : Derivation R A A) :
    ⁅X, s • Y⁆ = (restrictDerivationHom S L hLS X s) • Y + s • ⁅X, Y⁆ :=
  derivation_lie_smul_right X.val Y s.val

/-- Canonical outer action representation of `OuterSemidirect (restrictDerivationHom S L hLS)` on
`Derivation R A A`. -/
def derivationOuterActionHom (S : Subalgebra R A) (L : LieSubalgebra R (Derivation R A A))
    (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S) :
    OuterSemidirect (restrictDerivationHom S L hLS) →ₗ⁅R⁆ Module.End R (Derivation R A A) :=
  outerActionHom (restrictDerivationHom S L hLS) (derivation_lie_smul_subalgebra S L hLS)

theorem derivationOuterActionHom_def (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S) :
    derivationOuterActionHom S L hLS =
      outerActionHom (restrictDerivationHom S L hLS) (derivation_lie_smul_subalgebra S L hLS) :=
  rfl

@[simp, grind =]
theorem derivationOuterActionHom_apply (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (u : OuterSemidirect (restrictDerivationHom S L hLS)) (Y : Derivation R A A) :
    derivationOuterActionHom S L hLS u Y = u.left.val.val • Y + ⁅u.right.val, Y⁆ :=
  rfl

/-- Automatic Leibniz compatibility on any `S`-stable `L`-Lie-submodule `H` of
`Derivation R A A`. -/
theorem derivationSubmodule_leibniz (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (H : LieSubmodule R L (Derivation R A A)) (hSH : ∀ s ∈ S, ∀ y ∈ H, s • y ∈ H)
    (X : L) (s : S) (y : H) :
    ⁅X, (⟨s.val • y.val, hSH s.val s.property y.val y.property⟩ : H)⁆ =
      ⟨(restrictDerivationHom S L hLS X s).val • y.val,
        hSH _ (restrictDerivationHom S L hLS X s).property y.val y.property⟩ +
      ⟨s.val • ⁅X, y⁆.val, hSH s.val s.property ⁅X, y⁆.val ⁅X, y⁆.property⟩ :=
  Subtype.ext (derivation_lie_smul_right X.val y.val s.val)

/-- Canonical outer action representation of `OuterSemidirect (restrictDerivationHom S L hLS)` on
any `L`-Lie-submodule `H` of `Derivation R A A` closed under scalar multiplication by `S`. -/
def derivationSubmoduleOuterActionHom (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (H : LieSubmodule R L (Derivation R A A)) (hSH : ∀ s ∈ S, ∀ y ∈ H, s • y ∈ H) :
    OuterSemidirect (restrictDerivationHom S L hLS) →ₗ⁅R⁆ Module.End R H where
  toFun u :=
    { toFun y :=
        ⟨u.left.val.val • y.val, hSH _ u.left.val.property y.val y.property⟩ + ⁅u.right, y⁆
      map_add' y₁ y₂ := Subtype.ext <| by
        exact (derivationOuterActionHom S L hLS u).map_add y₁.val y₂.val
      map_smul' c y := Subtype.ext <| by
        exact (derivationOuterActionHom S L hLS u).map_smul c y.val }
  map_add' u v := LinearMap.ext fun y ↦ Subtype.ext <|
    LinearMap.congr_fun ((derivationOuterActionHom S L hLS).map_add u v) y.val
  map_smul' c u := LinearMap.ext fun y ↦ Subtype.ext <|
    LinearMap.congr_fun ((derivationOuterActionHom S L hLS).map_smul c u) y.val
  map_lie' {u v} := LinearMap.ext fun y ↦ Subtype.ext <|
    LinearMap.congr_fun ((derivationOuterActionHom S L hLS).map_lie u v) y.val

theorem derivationSubmoduleOuterActionHom_def (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (H : LieSubmodule R L (Derivation R A A)) (hSH : ∀ s ∈ S, ∀ y ∈ H, s • y ∈ H)
    (u : OuterSemidirect (restrictDerivationHom S L hLS)) (y : H) :
    derivationSubmoduleOuterActionHom S L hLS H hSH u y =
      ⟨u.left.val.val • y.val, hSH _ u.left.val.property y.val y.property⟩ + ⁅u.right, y⁆ :=
  rfl

@[simp, grind =]
theorem derivationSubmoduleOuterActionHom_apply_val (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (H : LieSubmodule R L (Derivation R A A)) (hSH : ∀ s ∈ S, ∀ y ∈ H, s • y ∈ H)
    (u : OuterSemidirect (restrictDerivationHom S L hLS)) (y : H) :
    (derivationSubmoduleOuterActionHom S L hLS H hSH u y : Derivation R A A) =
      u.left.val.val • y.val + ⁅u.right.val, y.val⁆ :=
  rfl

/-- Automatic Leibniz compatibility on any `S`-stable Lie ideal `I` of `L`. -/
theorem derivationIdeal_leibniz (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (I : LieIdeal R L)
    (hSI : ∀ s ∈ S, ∀ y ∈ I, ∃ hL : s • y.val ∈ L, (⟨s • y.val, hL⟩ : L) ∈ I)
    (X : L) (s : S) (y : I) :
    ⁅X, (⟨⟨s.val • y.val.val, (hSI s.val s.property y.val y.property).1⟩,
        (hSI s.val s.property y.val y.property).2⟩ : I)⁆ =
      ⟨⟨(restrictDerivationHom S L hLS X s).val • y.val.val,
          (hSI _ (restrictDerivationHom S L hLS X s).property y.val y.property).1⟩,
        (hSI _ (restrictDerivationHom S L hLS X s).property y.val y.property).2⟩ +
      ⟨⟨s.val • ⁅X, y⁆.val.val, (hSI s.val s.property ⁅X, y⁆.val ⁅X, y⁆.property).1⟩,
        (hSI s.val s.property ⁅X, y⁆.val ⁅X, y⁆.property).2⟩ :=
  Subtype.ext (Subtype.ext (derivation_lie_smul_right X.val y.val.val s.val))

/-- Canonical outer action representation of `OuterSemidirect (restrictDerivationHom S L hLS)` on
any Lie ideal `I` of `L` closed under scalar multiplication by `S`. -/
def derivationIdealOuterActionHom (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (I : LieIdeal R L)
    (hSI : ∀ s ∈ S, ∀ y ∈ I, ∃ hL : s • y.val ∈ L, (⟨s • y.val, hL⟩ : L) ∈ I) :
    OuterSemidirect (restrictDerivationHom S L hLS) →ₗ⁅R⁆ Module.End R I where
  toFun u :=
    { toFun y :=
        ⟨⟨u.left.val.val • y.val.val, (hSI _ u.left.val.property y.val y.property).1⟩,
          (hSI _ u.left.val.property y.val y.property).2⟩ + ⁅u.right, y⁆
      map_add' y₁ y₂ := Subtype.ext <| Subtype.ext <| by
        exact (derivationOuterActionHom S L hLS u).map_add y₁.val.val y₂.val.val
      map_smul' c y := Subtype.ext <| Subtype.ext <| by
        exact (derivationOuterActionHom S L hLS u).map_smul c y.val.val }
  map_add' u v := LinearMap.ext fun y ↦ Subtype.ext <| Subtype.ext <|
    LinearMap.congr_fun ((derivationOuterActionHom S L hLS).map_add u v) y.val.val
  map_smul' c u := LinearMap.ext fun y ↦ Subtype.ext <| Subtype.ext <|
    LinearMap.congr_fun ((derivationOuterActionHom S L hLS).map_smul c u) y.val.val
  map_lie' {u v} := LinearMap.ext fun y ↦ Subtype.ext <| Subtype.ext <|
    LinearMap.congr_fun ((derivationOuterActionHom S L hLS).map_lie u v) y.val.val

theorem derivationIdealOuterActionHom_def (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (I : LieIdeal R L)
    (hSI : ∀ s ∈ S, ∀ y ∈ I, ∃ hL : s • y.val ∈ L, (⟨s • y.val, hL⟩ : L) ∈ I)
    (u : OuterSemidirect (restrictDerivationHom S L hLS)) (y : I) :
    derivationIdealOuterActionHom S L hLS I hSI u y =
      ⟨⟨u.left.val.val • y.val.val, (hSI _ u.left.val.property y.val y.property).1⟩,
        (hSI _ u.left.val.property y.val y.property).2⟩ + ⁅u.right, y⁆ :=
  rfl

@[simp, grind =]
theorem derivationIdealOuterActionHom_apply_val (S : Subalgebra R A)
    (L : LieSubalgebra R (Derivation R A A)) (hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S)
    (I : LieIdeal R L)
    (hSI : ∀ s ∈ S, ∀ y ∈ I, ∃ hL : s • y.val ∈ L, (⟨s • y.val, hL⟩ : L) ∈ I)
    (u : OuterSemidirect (restrictDerivationHom S L hLS)) (y : I) :
    ((derivationIdealOuterActionHom S L hLS I hSI u y : L) : Derivation R A A) =
      u.left.val.val • y.val.val + ⁅u.right.val, y.val.val⁆ :=
  rfl

end DerivationInstantiation

/-! ### 4. Positive and negative nontrivial witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Positive witness**: on `MvPolynomial (Fin 2) ℚ` with `pderiv`, `outerActionHom` is a
nontrivial Lie algebra homomorphism sending a concrete bracket `⁅u, v⁆` to a nonzero
endomorphism. -/
theorem outerActionHom_mvPolynomial_nontrivial :
    let φ : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) →ₗ⁅ℚ⁆
        Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) := LieHom.id
    let hcompat : ∀ (X : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
        (a : MvPolynomial (Fin 2) ℚ)
        (Y : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)),
        ⁅X, a • Y⁆ = φ X a • Y + a • ⁅X, Y⁆ :=
      fun X a Y ↦ derivation_lie_smul_right X Y a
    ∃ u v : OuterSemidirect φ,
      outerActionHom (H := Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
        φ hcompat ⁅u, v⁆ ≠ 0 := by
  intro φ hcompat
  let u : OuterSemidirect φ := SemiDirectSum.inr (derivationActionHom φ) (MvPolynomial.pderiv 0)
  let v : OuterSemidirect φ := SemiDirectSum.inl (derivationActionHom φ) ⟨MvPolynomial.X 0⟩
  refine ⟨u, v, fun h0 ↦ ?_⟩
  have heval := congrArg
    (fun f : Module.End ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ↦
      f (MvPolynomial.pderiv 1) (MvPolynomial.X 1)) h0
  have h1 :
      outerActionHom (H := Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
        φ hcompat ⁅u, v⁆ (MvPolynomial.pderiv 1) (MvPolynomial.X 1) = 1 := by
    have huv : ⁅u, v⁆ =
        SemiDirectSum.inl (derivationActionHom φ) ⟨MvPolynomial.pderiv 0 (MvPolynomial.X 0)⟩ :=
      SemiDirectSum.lie_inr_inl (derivationActionHom φ) (MvPolynomial.pderiv 0) ⟨MvPolynomial.X 0⟩
    rw [huv, outerActionHom_apply]
    simp only [SemiDirectSum.inl_eq_mk, zero_lie, add_zero, smul_apply, smul_eq_mul,
      MvPolynomial.pderiv_X_self, mul_one]
  rw [h1] at heval
  exact one_ne_zero heval

/-- **Positive witness (canonical derivation instantiation)**: `derivationOuterActionHom` for the
full algebra `S = ⊤` and full derivation Lie algebra `L = ⊤` of `MvPolynomial (Fin 2) ℚ` sends a
concrete bracket `⁅u, v⁆` to a nonzero endomorphism. -/
theorem derivationOuterActionHom_mvPolynomial_nontrivial :
    let S : Subalgebra ℚ (MvPolynomial (Fin 2) ℚ) := ⊤
    let L : LieSubalgebra ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) := ⊤
    let hLS : ∀ X ∈ L, ∀ s ∈ S, X s ∈ S := fun _ _ _ _ ↦ trivial
    ∃ u v : OuterSemidirect (restrictDerivationHom S L hLS),
      derivationOuterActionHom S L hLS ⁅u, v⁆ ≠ 0 := by
  intro S L hLS
  let u : OuterSemidirect (restrictDerivationHom S L hLS) :=
    SemiDirectSum.inr (derivationActionHom (restrictDerivationHom S L hLS))
      ⟨MvPolynomial.pderiv 0, trivial⟩
  let v : OuterSemidirect (restrictDerivationHom S L hLS) :=
    SemiDirectSum.inl (derivationActionHom (restrictDerivationHom S L hLS))
      ⟨⟨MvPolynomial.X 0, trivial⟩⟩
  refine ⟨u, v, fun h0 ↦ ?_⟩
  have heval := congrArg
    (fun f : Module.End ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ↦
      f (MvPolynomial.pderiv 1) (MvPolynomial.X 1)) h0
  have h1 :
      derivationOuterActionHom S L hLS ⁅u, v⁆ (MvPolynomial.pderiv 1) (MvPolynomial.X 1) = 1 := by
    have huv : ⁅u, v⁆ =
        SemiDirectSum.inl (derivationActionHom (restrictDerivationHom S L hLS))
          ⟨⟨MvPolynomial.pderiv 0 (MvPolynomial.X 0), trivial⟩⟩ :=
      SemiDirectSum.lie_inr_inl (derivationActionHom (restrictDerivationHom S L hLS))
        ⟨MvPolynomial.pderiv 0, trivial⟩ ⟨⟨MvPolynomial.X 0, trivial⟩⟩
    rw [huv, derivationOuterActionHom_apply]
    simp only [SemiDirectSum.inl_eq_mk, ZeroMemClass.coe_zero, MvPolynomial.pderiv_X_self]
    rw [one_smul, zero_lie, add_zero, MvPolynomial.pderiv_X_self]
  rw [h1] at heval
  exact one_ne_zero heval

/-- **Negative witness**: on the nontrivial module `MvPolynomial (Fin 2) ℚ` acted on by
`Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)` via evaluation (`⁅X, y⁆ = X y`),
replacing the tautological derivation action `φ = id` by the incompatible zero homomorphism
`φ = 0` breaks the Leibniz compatibility and causes `outerActionEnd` to fail to preserve Lie
brackets. -/
theorem outerActionEnd_mvPolynomial_not_map_lie :
    let φ : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) →ₗ⁅ℚ⁆
        Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) := 0
    ∃ u v : OuterSemidirect φ,
      outerActionEnd (MvPolynomial (Fin 2) ℚ) φ ⁅u, v⁆ ≠
        ⁅outerActionEnd (MvPolynomial (Fin 2) ℚ) φ u,
          outerActionEnd (MvPolynomial (Fin 2) ℚ) φ v⁆ := by
  intro φ
  refine exists_outerActionEnd_bracket_ne_of_not_leibniz (MvPolynomial (Fin 2) ℚ) φ
    fun hcompat ↦ ?_
  have h := hcompat (MvPolynomial.pderiv 0) (MvPolynomial.X 0) (1 : MvPolynomial (Fin 2) ℚ)
  simp only [Derivation.bracket_eq_fun, smul_eq_mul, mul_one, zero_apply,
    MvPolynomial.pderiv_one, mul_zero, add_zero, MvPolynomial.pderiv_X_self, φ] at h
  exact one_ne_zero h

end Witnesses

end LieAlgebra
