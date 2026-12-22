module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

import TauCeti.LinearAlgebra.Charpoly.Dual
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Closed-Point Residue Degrees, Deligne Punctual Weights, and Weight Orthogonality

This module formalizes closed-point residue degrees over a base field together with Deligne's
$\iota$-punctual Frobenius weight predicates, their functorial calculus, short-exact
two-out-of-three closure, distinct-weight morphism orthogonality, and concrete algebraic-geometric
and operator-theoretic witnesses:

1. **Closed-point residue degrees (`AlgebraicGeometry.closedPointDegree`)**: for a scheme morphism
   `a₀ : X₀ ⟶ Spec (.of F₀)` over a field `F₀` and `x : X₀`, defines `closedPointDegree a₀ x` as
   `Module.finrank F₀ (X₀.residueField x)` along `(Spec.preimage (X₀.fromSpecResidueField x ≫ a₀))`,
   identifies it with `a₀.residueDegree x`, establishes `RingHom.Finite` (hence `Module.Free` and
   `Module.Finite`) and `1 ≤ closedPointDegree` at closed points when `[LocallyOfFiniteType a₀]`,
   and proves `closedPointDegree (f ≫ a₀) y = closedPointDegree a₀ (f y) * f.residueDegree y`.
2. **Deligne $\iota$-punctual weight predicates and calculus (`Module.End.IsIotaPunctuallyPure`,
   `Module.End.HasIotaWeightsLE`, `Module.End.HasIotaWeightsGE`)**: defines punctual purity and
   upper/lower weight bounds relative to `ι : E →+* ℂ`, base parameter `q : ℕ`, and degree `d : ℕ`,
   and proves intertwining `LinearEquiv` invariance, weight monotonicity, strict weight uniqueness,
   Tate-twist weight shifts by `-2 * r`, pullback-power invariance over `[IsAlgClosed E]`, and
   contragredient weight reversal on finite-dimensional spaces.
3. **Short-exact closure and Deligne weight orthogonality**: proves that eigenvalues across a short
   exact sequence `0 → V₁ → V₂ → V₃ → 0` of finite-dimensional `E`-vector spaces satisfy
   `HasEigenvalue F₂ α ↔ HasEigenvalue F₁ α ∨ HasEigenvalue F₃ α` (yielding two-out-of-three
   closure for pure, `≤ w`, and `≥ w` predicates), and deduces that over `[IsAlgClosed E]` with
   `1 < q`, `1 ≤ d`, and `[FiniteDimensional E V₁]`, every intertwining linear map `φ : V₁ →ₗ[E] V₂`
   vanishes between distinct pure weights or when lower weight strictly exceeds upper weight
   (`w₂ < w₁`).
4. **Nontrivial witnesses**: exhibits residue degree `2` at the closed point of
   `Spec (.of (AdjoinRoot (X ^ 2 + X + 1 : Polynomial (ZMod 2)))) ⟶ Spec (.of (ZMod 2))`, and shows
   that the unipotent `2 × 2` Jordan block on `ℂ × ℂ` is punctually pure of weight `0` and not
   semisimple, admits no nonzero intertwining map with `(2 : ℂ) • id`, and admits nonzero
   intertwining maps with weight-`0` identity operators.

## Main declarations

* `AlgebraicGeometry.closedPointDegree`, `AlgebraicGeometry.closedPointDegree_eq_residueDegree`,
  `AlgebraicGeometry.one_le_closedPointDegree_of_mem_closedPoints`,
  `AlgebraicGeometry.closedPointDegree_comp`
* `Module.End.IsIotaPunctuallyPure`, `Module.End.HasIotaWeightsLE`,
  `Module.End.HasIotaWeightsGE`, `Module.End.isIotaPunctuallyPure_iff_le_and_ge`,
  `Module.End.IsIotaPunctuallyPure.weight_unique`
* `Module.End.isIotaPunctuallyPure_zpow_smul_iff`, `Module.End.hasIotaWeightsLE_zpow_smul_iff`,
  `Module.End.hasIotaWeightsGE_zpow_smul_iff`, `Module.End.isIotaPunctuallyPure_pow_iff`,
  `Module.End.isIotaPunctuallyPure_dualMap_symm_iff`,
  `Module.End.hasIotaWeightsGE_dualMap_symm_iff`
* `Module.End.hasEigenvalue_shortExact_iff`, `Module.End.isIotaPunctuallyPure_shortExact_iff`,
  `Module.End.hasIotaWeightsLE_shortExact_iff`, `Module.End.hasIotaWeightsGE_shortExact_iff`,
  `Module.End.eq_zero_of_hasIotaWeightsGE_of_hasIotaWeightsLE_of_lt`,
  `Module.End.eq_zero_of_isIotaPunctuallyPure_of_ne`
* `AlgebraicGeometry.quadraticIrreducibleZMod2`,
  `AlgebraicGeometry.closedPointDegree_adjoinRoot_quadraticIrreducibleZMod2`,
  `Module.End.unipotentJordanBlock`, `Module.End.isIotaPunctuallyPure_unipotentJordanBlock`,
  `Module.End.not_isSemisimple_unipotentJordanBlock`

## References

* Davesh Maulik, Junliang Shen, *Cohomological $\chi$-independence for moduli of one-dimensional
  sheaves and moduli of Higgs bundles*, arXiv:2012.06627 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### Closed-point residue degrees over a base field -/

namespace AlgebraicGeometry

open CategoryTheory

universe u

section ClosedPointDegree

variable {F₀ : Type u} [Field F₀] {X₀ Y₀ : Scheme.{u}}

/-- For a scheme `a₀ : X₀ ⟶ Spec (.of F₀)` over a field `F₀` and a point `x : X₀`, the residue
degree $\deg_{F_0}(x) = [\kappa(x) : F_0] \in \mathbb{N}$, defined as `Module.finrank` of
`X₀.residueField x` over `F₀` along `(Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom`
(taking value `0` when the residue-field extension is infinite). -/
noncomputable def closedPointDegree (a₀ : X₀ ⟶ Spec (.of F₀)) (x : X₀) : ℕ :=
  let alg : Algebra F₀ (X₀.residueField x) :=
    (Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom.toAlgebra
  @Module.finrank F₀ (X₀.residueField x) _ _ alg.toModule

/-- Unfolded definition of `AlgebraicGeometry.closedPointDegree`. -/
theorem closedPointDegree_def (a₀ : X₀ ⟶ Spec (.of F₀)) (x : X₀) :
    closedPointDegree a₀ x =
      (let alg : Algebra F₀ (X₀.residueField x) :=
        (Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom.toAlgebra
      @Module.finrank F₀ (X₀.residueField x) _ _ alg.toModule) := rfl

private lemma preimage_fromSpecResidueField_comp_eq (a₀ : X₀ ⟶ Spec (.of F₀)) (x : X₀) :
    Spec.preimage (X₀.fromSpecResidueField x ≫ a₀) =
      (Scheme.ΓSpecIso (.of F₀)).inv ≫ a₀.appTop ≫ X₀.Γevaluation x := by
  apply Spec.map_injective
  have h1 : X₀.fromSpecResidueField x ≫ X₀.toSpecΓ = Spec.map (X₀.Γevaluation x) := by
    rw [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
    rfl
  rw [Spec.map_preimage, ← Category.comp_id (X₀.fromSpecResidueField x ≫ a₀),
    ← toSpecΓ_SpecMap_ΓSpecIso_inv (.of F₀), Category.assoc, ← Category.assoc a₀,
    Scheme.toSpecΓ_naturality]
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← Spec.map_comp_assoc, ← Spec.map_comp]

/-- `closedPointDegree a₀ x` coincides with Mathlib's morphism residue degree `a₀.residueDegree x`.
-/
@[simp, grind =]
theorem closedPointDegree_eq_residueDegree (a₀ : X₀ ⟶ Spec (.of F₀)) (x : X₀) :
    closedPointDegree a₀ x = a₀.residueDegree x := by
  rw [closedPointDegree_def, a₀.residueDegree_eq_finrank x]
  have hhom : (Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom =
      (X₀.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of F₀)).inv ≫ a₀.appTop).hom := by
    rw [preimage_fromSpecResidueField_comp_eq]
    rfl
  rw [hhom]

/-- `closedPointDegree a₀ x` is strictly positive if and only if the residue field `κ(x)` is a
finite algebra over `F₀` along `(Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom`. -/
theorem closedPointDegree_pos_iff (a₀ : X₀ ⟶ Spec (.of F₀)) (x : X₀) :
    0 < closedPointDegree a₀ x ↔
      (Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom.Finite := by
  rw [closedPointDegree_eq_residueDegree, a₀.residueDegree_pos_iff x]
  have hfac : Spec.preimage (X₀.fromSpecResidueField x ≫ a₀) =
      (Scheme.Spec.residueFieldIsoOfField (a₀ x)).inv ≫ a₀.residueFieldMap x := by
    rw [preimage_fromSpecResidueField_comp_eq, a₀.residueFieldIsoOfField_inv_residueFieldMap]
  let e : (CommRingCat.of F₀) ≃+* (Spec (.of F₀)).residueField (a₀ x) :=
    (Scheme.Spec.residueFieldIsoOfField (a₀ x)).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.Spec.residueFieldIsoOfField (a₀ x)).inv.hom = e.toRingHom := rfl
  have hcomp : (Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom =
      (a₀.residueFieldMap x).hom.comp e.toRingHom := by
    rw [hfac, CommRingCat.hom_comp, he]
  rw [hcomp]
  exact ⟨fun hf ↦ RingHom.Finite.comp hf (RingHom.Finite.of_surjective _ e.surjective),
    fun hf ↦ by
      have he_inv : (a₀.residueFieldMap x).hom =
          ((a₀.residueFieldMap x).hom.comp e.toRingHom).comp e.symm.toRingHom := by
        ext c
        simp
      rw [he_inv]
      exact RingHom.Finite.comp hf (RingHom.Finite.of_surjective _ e.symm.surjective)⟩

/-- At any closed point `x ∈ closedPoints X₀` of a scheme `a₀ : X₀ ⟶ Spec (.of F₀)` locally of
finite type over a field `F₀`, the residue field `κ(x)` is both free and finite as an `F₀`-module
along `(Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom`, guarding `Module.finrank`. -/
theorem finite_preimage_fromSpecResidueField_of_mem_closedPoints (a₀ : X₀ ⟶ Spec (.of F₀))
    [LocallyOfFiniteType a₀] {x : X₀} (hx : x ∈ closedPoints X₀) :
    (Spec.preimage (X₀.fromSpecResidueField x ≫ a₀)).hom.Finite := by
  rw [← closedPointDegree_pos_iff, closedPointDegree_eq_residueDegree, Nat.pos_iff_ne_zero]
  exact a₀.residueDegree_ne_zero_of_isClosed (mem_closedPoints_iff.mp hx)

/-- Every closed point `x ∈ closedPoints X₀` of a scheme locally of finite type over `F₀` has
residue degree `1 ≤ closedPointDegree a₀ x`. -/
theorem one_le_closedPointDegree_of_mem_closedPoints (a₀ : X₀ ⟶ Spec (.of F₀))
    [LocallyOfFiniteType a₀] {x : X₀} (hx : x ∈ closedPoints X₀) :
    1 ≤ closedPointDegree a₀ x :=
  Nat.one_le_iff_ne_zero.mpr <| by
    rw [closedPointDegree_eq_residueDegree]
    exact a₀.residueDegree_ne_zero_of_isClosed (mem_closedPoints_iff.mp hx)

/-- Multiplicative tower law for `closedPointDegree` along any `F₀`-morphism `f : Y₀ ⟶ X₀`:
$\deg_{F_0}(y) = \deg_{F_0}(f(y)) \cdot [\kappa(y) : \kappa(f(y))]$. -/
theorem closedPointDegree_comp (a₀ : X₀ ⟶ Spec (.of F₀)) (f : Y₀ ⟶ X₀) (y : Y₀) :
    closedPointDegree (f ≫ a₀) y = closedPointDegree a₀ (f y) * f.residueDegree y := by
  rw [closedPointDegree_eq_residueDegree, Scheme.Hom.residueDegree_comp,
    closedPointDegree_eq_residueDegree]

/-- The residue degree of the identity structure morphism `𝟙 (Spec (.of F₀))` is `1`. -/
theorem closedPointDegree_id (x : Spec (.of F₀)) :
    closedPointDegree (𝟙 (Spec (.of F₀))) x = 1 := by
  simp

end ClosedPointDegree

end AlgebraicGeometry

/-! ### Deligne $\iota$-punctual weight predicates and functorial calculus -/

namespace Module.End

section WeightDefs

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- An `E`-linear endomorphism `F : V →ₗ[E] V` is **$\iota$-punctually pure of weight `w`** at base
parameter `q` and degree `d` relative to `ι : E →+* ℂ` if every eigenvalue `α : E` of `F` satisfies
`‖ι α‖ = (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)`. -/
def IsIotaPunctuallyPure (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) : Prop :=
  ∀ α : E, HasEigenvalue F α → ‖ι α‖ = (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)

/-- Unfolded definition of `Module.End.IsIotaPunctuallyPure`. -/
theorem isIotaPunctuallyPure_def (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q d w F =
      (∀ α : E, HasEigenvalue F α → ‖ι α‖ = (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)) := rfl

/-- `IsIotaPunctuallyPure ι q d w F` holds if and only if every eigenvalue `α : E` of `F` satisfies
`‖ι α‖ = (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)`. -/
@[grind =]
theorem isIotaPunctuallyPure_iff (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q d w F ↔
      ∀ α : E, HasEigenvalue F α → ‖ι α‖ = (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := Iff.rfl

/-- An `E`-linear endomorphism `F : V →ₗ[E] V` has **$\iota$-punctual weights `≤ w`** at `(q, d)`
if every eigenvalue `α : E` of `F` satisfies `‖ι α‖ ≤ (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)`. -/
def HasIotaWeightsLE (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) : Prop :=
  ∀ α : E, HasEigenvalue F α → ‖ι α‖ ≤ (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)

/-- Unfolded definition of `Module.End.HasIotaWeightsLE`. -/
theorem hasIotaWeightsLE_def (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsLE ι q d w F =
      (∀ α : E, HasEigenvalue F α → ‖ι α‖ ≤ (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)) := rfl

/-- `HasIotaWeightsLE ι q d w F` holds if and only if every eigenvalue `α : E` of `F` satisfies
`‖ι α‖ ≤ (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)`. -/
@[grind =]
theorem hasIotaWeightsLE_iff (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsLE ι q d w F ↔
      ∀ α : E, HasEigenvalue F α → ‖ι α‖ ≤ (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := Iff.rfl

/-- An `E`-linear endomorphism `F : V →ₗ[E] V` has **$\iota$-punctual weights `≥ w`** at `(q, d)`
if every eigenvalue `α : E` of `F` satisfies `(q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) ≤ ‖ι α‖`. -/
def HasIotaWeightsGE (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) : Prop :=
  ∀ α : E, HasEigenvalue F α → (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) ≤ ‖ι α‖

/-- Unfolded definition of `Module.End.HasIotaWeightsGE`. -/
theorem hasIotaWeightsGE_def (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsGE ι q d w F =
      (∀ α : E, HasEigenvalue F α → (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) ≤ ‖ι α‖) := rfl

/-- `HasIotaWeightsGE ι q d w F` holds if and only if every eigenvalue `α : E` of `F` satisfies
`(q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) ≤ ‖ι α‖`. -/
@[grind =]
theorem hasIotaWeightsGE_iff (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsGE ι q d w F ↔
      ∀ α : E, HasEigenvalue F α → (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) ≤ ‖ι α‖ := Iff.rfl

/-- Punctual purity of weight `w` is equivalent to having both punctual weights `≤ w` and punctual
weights `≥ w`. -/
theorem isIotaPunctuallyPure_iff_le_and_ge (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q d w F ↔
      HasIotaWeightsLE ι q d w F ∧ HasIotaWeightsGE ι q d w F :=
  ⟨fun h ↦ ⟨fun α hα ↦ (h α hα).le, fun α hα ↦ (h α hα).ge⟩,
    fun ⟨hle, hge⟩ α hα ↦ le_antisymm (hle α hα) (hge α hα)⟩

/-- Every $\iota$-punctually pure endomorphism of weight `w` has punctual weights `≤ w`. -/
theorem IsIotaPunctuallyPure.hasIotaWeightsLE {ι : E →+* ℂ} {q d : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (h : IsIotaPunctuallyPure ι q d w F) : HasIotaWeightsLE ι q d w F :=
  (isIotaPunctuallyPure_iff_le_and_ge ι q d w F).mp h |>.1

/-- Every $\iota$-punctually pure endomorphism of weight `w` has punctual weights `≥ w`. -/
theorem IsIotaPunctuallyPure.hasIotaWeightsGE {ι : E →+* ℂ} {q d : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (h : IsIotaPunctuallyPure ι q d w F) : HasIotaWeightsGE ι q d w F :=
  (isIotaPunctuallyPure_iff_le_and_ge ι q d w F).mp h |>.2

end WeightDefs

section IntertwiningEquiv

variable {E V₁ V₂ : Type*} [Field E] [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂]

private lemma hasEigenvalue_iff_exists {V : Type*} [AddCommGroup V] [Module E V]
    (F : V →ₗ[E] V) (α : E) :
    HasEigenvalue F α ↔ ∃ v : V, v ≠ 0 ∧ F v = α • v := by
  rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, mem_eigenspace_iff.mp hv⟩,
    fun ⟨v, hne, hv⟩ ↦ ⟨v, mem_eigenspace_iff.mpr hv, hne⟩⟩

/-- Intertwining linear equivalences preserve eigenvalues. -/
theorem hasEigenvalue_iff_of_linearEquiv (e : V₁ ≃ₗ[E] V₂) {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (he : e.toLinearMap.comp F₁ = F₂.comp e.toLinearMap) (α : E) :
    HasEigenvalue F₁ α ↔ HasEigenvalue F₂ α := by
  rw [hasEigenvalue_iff_exists, hasEigenvalue_iff_exists]
  constructor
  · rintro ⟨v, hv, hFv⟩
    refine ⟨e v, fun h0 ↦ hv (e.injective (h0.trans (map_zero e).symm)), ?_⟩
    have happ := LinearMap.congr_fun he v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at happ
    rw [← happ, hFv, map_smul]
  · rintro ⟨w, hw, hFw⟩
    refine ⟨e.symm w, fun h0 ↦ hw (e.symm.injective (h0.trans (map_zero e.symm).symm)), ?_⟩
    apply e.injective
    have happ := LinearMap.congr_fun he (e.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at happ
    rw [happ, hFw, map_smul, LinearEquiv.apply_symm_apply]

/-- Intertwining linear equivalences preserve $\iota$-punctual purity. -/
theorem isIotaPunctuallyPure_iff_of_linearEquiv (e : V₁ ≃ₗ[E] V₂) (ι : E →+* ℂ) (q d : ℕ) (w : ℤ)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (he : e.toLinearMap.comp F₁ = F₂.comp e.toLinearMap) :
    IsIotaPunctuallyPure ι q d w F₁ ↔ IsIotaPunctuallyPure ι q d w F₂ :=
  forall_congr' fun α ↦ imp_congr_left (hasEigenvalue_iff_of_linearEquiv e he α)

/-- Intertwining linear equivalences preserve upper punctual weight bounds `≤ w`. -/
theorem hasIotaWeightsLE_iff_of_linearEquiv (e : V₁ ≃ₗ[E] V₂) (ι : E →+* ℂ) (q d : ℕ) (w : ℤ)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (he : e.toLinearMap.comp F₁ = F₂.comp e.toLinearMap) :
    HasIotaWeightsLE ι q d w F₁ ↔ HasIotaWeightsLE ι q d w F₂ :=
  forall_congr' fun α ↦ imp_congr_left (hasEigenvalue_iff_of_linearEquiv e he α)

/-- Intertwining linear equivalences preserve lower punctual weight bounds `≥ w`. -/
theorem hasIotaWeightsGE_iff_of_linearEquiv (e : V₁ ≃ₗ[E] V₂) (ι : E →+* ℂ) (q d : ℕ) (w : ℤ)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (he : e.toLinearMap.comp F₁ = F₂.comp e.toLinearMap) :
    HasIotaWeightsGE ι q d w F₁ ↔ HasIotaWeightsGE ι q d w F₂ :=
  forall_congr' fun α ↦ imp_congr_left (hasEigenvalue_iff_of_linearEquiv e he α)

end IntertwiningEquiv

section WeightCalculus

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- Upper punctual weight bounds are monotone in the weight `w` when `1 ≤ q`. -/
theorem HasIotaWeightsLE.mono {ι : E →+* ℂ} {q d : ℕ} {w₁ w₂ : ℤ} {F : V →ₗ[E] V}
    (hq : 1 ≤ q) (hw : w₁ ≤ w₂) (h : HasIotaWeightsLE ι q d w₁ F) :
    HasIotaWeightsLE ι q d w₂ F := by
  intro α hα
  refine (h α hα).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Int.cast_mono hw) (Nat.cast_nonneg d)) (by positivity)

/-- Lower punctual weight bounds are antitone in the weight `w` when `1 ≤ q`. -/
theorem HasIotaWeightsGE.anti {ι : E →+* ℂ} {q d : ℕ} {w₁ w₂ : ℤ} {F : V →ₗ[E] V}
    (hq : 1 ≤ q) (hw : w₁ ≤ w₂) (h : HasIotaWeightsGE ι q d w₂ F) :
    HasIotaWeightsGE ι q d w₁ F := by
  intro α hα
  refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) ?_).trans (h α hα)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Int.cast_mono hw) (Nat.cast_nonneg d)) (by positivity)

/-- **Strict weight uniqueness**: when `1 < q`, `1 ≤ d`, and `F` admits at least one eigenvalue in
`E`, `F` can be $\iota$-punctually pure of at most one integer weight `w`. -/
theorem IsIotaPunctuallyPure.weight_unique {ι : E →+* ℂ} {q d : ℕ} {w₁ w₂ : ℤ} {F : V →ₗ[E] V}
    (hq : 1 < q) (hd : 1 ≤ d) (heig : ∃ α : E, HasEigenvalue F α)
    (h₁ : IsIotaPunctuallyPure ι q d w₁ F) (h₂ : IsIotaPunctuallyPure ι q d w₂ F) :
    w₁ = w₂ := by
  obtain ⟨α, hα⟩ := heig
  have hpow : (q : ℝ) ^ ((d : ℝ) * (w₁ : ℝ) / 2) = (q : ℝ) ^ ((d : ℝ) * (w₂ : ℝ) / 2) :=
    (h₁ α hα).symm.trans (h₂ α hα)
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hexp := Real.rpow_right_inj (by positivity) hq'.ne' |>.mp hpow
  have hd' : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hw_real : (w₁ : ℝ) = w₂ := mul_left_cancel₀ hd' (by linarith)
  exact_mod_cast hw_real

private lemma hasEigenvalue_smul_iff {c : E} (hc : c ≠ 0) (F : V →ₗ[E] V) (β : E) :
    HasEigenvalue (c • F) β ↔ HasEigenvalue F (c⁻¹ * β) := by
  rw [hasEigenvalue_iff_exists, hasEigenvalue_iff_exists]
  refine ⟨fun ⟨v, hv, hFv⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hFv⟩ ↦ ⟨v, hv, ?_⟩⟩
  · rw [LinearMap.smul_apply] at hFv
    calc F v = c⁻¹ • (c • F v) := by rw [inv_smul_smul₀ hc]
      _ = c⁻¹ • (β • v) := by rw [hFv]
      _ = (c⁻¹ * β) • v := smul_smul _ _ _
  · rw [LinearMap.smul_apply, hFv, smul_smul, mul_inv_cancel_left₀ hc]

private lemma tate_twist_scaling {ι : E →+* ℂ} {q d : ℕ} {q_E : E} (hq : 1 ≤ q)
    (hq_E : ι q_E = q) (w r : ℤ) :
    q_E ^ (-(r * (d : ℤ))) ≠ 0 ∧
      0 < (q : ℝ) ^ ((-(r * (d : ℤ)) : ℤ) : ℝ) ∧
      ‖ι (q_E ^ (-(r * (d : ℤ))))‖ = (q : ℝ) ^ ((-(r * (d : ℤ)) : ℤ) : ℝ) ∧
      (q : ℝ) ^ ((d : ℝ) * ((w - 2 * r : ℤ) : ℝ) / 2) =
        (q : ℝ) ^ ((-(r * (d : ℤ)) : ℤ) : ℝ) * (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hqE_ne : q_E ≠ 0 := fun h0 ↦ by
    have hcast : ((q : ℂ)) = 0 := by rw [← hq_E, h0, map_zero]
    exact hq_pos.ne' (by exact_mod_cast hcast)
  refine ⟨zpow_ne_zero _ hqE_ne, Real.rpow_pos_of_pos hq_pos _, ?_, ?_⟩
  · rw [map_zpow₀, hq_E, norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast]
  · rw [← Real.rpow_add hq_pos]
    congr 1
    push_cast
    ring

/-- **Tate twist weight shift (`≤ w`)**: rescaling `F` by `q_E ^ (-(r * d))` shifts punctual
weights `≤ w` to `≤ w - 2 * r`. -/
theorem hasIotaWeightsLE_zpow_smul_iff {ι : E →+* ℂ} {q d : ℕ} {q_E : E}
    (hq : 1 ≤ q) (hq_E : ι q_E = q) (w r : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsLE ι q d (w - 2 * r) ((q_E ^ (-(r * (d : ℤ)))) • F) ↔
      HasIotaWeightsLE ι q d w F := by
  obtain ⟨hc_ne, hpos, hc_norm, hpow⟩ := tate_twist_scaling hq hq_E w r
  constructor
  · intro h α hα
    have hβ : HasEigenvalue ((q_E ^ (-(r * (d : ℤ)))) • F) (q_E ^ (-(r * (d : ℤ))) * α) := by
      rw [hasEigenvalue_smul_iff hc_ne, inv_mul_cancel_left₀ hc_ne]
      exact hα
    have hval := h _ hβ
    rw [map_mul, norm_mul, hc_norm, hpow] at hval
    exact le_of_mul_le_mul_left hval hpos
  · intro h β hβ
    have hα : HasEigenvalue F ((q_E ^ (-(r * (d : ℤ))))⁻¹ * β) :=
      (hasEigenvalue_smul_iff hc_ne F β).mp hβ
    have hmul : β = q_E ^ (-(r * (d : ℤ))) * ((q_E ^ (-(r * (d : ℤ))))⁻¹ * β) :=
      (mul_inv_cancel_left₀ hc_ne β).symm
    rw [hmul, map_mul, norm_mul, hc_norm, hpow]
    exact mul_le_mul_of_nonneg_left (h _ hα) hpos.le

/-- **Tate twist weight shift (`≥ w`)**: rescaling `F` by `q_E ^ (-(r * d))` shifts punctual
weights `≥ w` to `≥ w - 2 * r`. -/
theorem hasIotaWeightsGE_zpow_smul_iff {ι : E →+* ℂ} {q d : ℕ} {q_E : E}
    (hq : 1 ≤ q) (hq_E : ι q_E = q) (w r : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsGE ι q d (w - 2 * r) ((q_E ^ (-(r * (d : ℤ)))) • F) ↔
      HasIotaWeightsGE ι q d w F := by
  obtain ⟨hc_ne, hpos, hc_norm, hpow⟩ := tate_twist_scaling hq hq_E w r
  constructor
  · intro h α hα
    have hβ : HasEigenvalue ((q_E ^ (-(r * (d : ℤ)))) • F) (q_E ^ (-(r * (d : ℤ))) * α) := by
      rw [hasEigenvalue_smul_iff hc_ne, inv_mul_cancel_left₀ hc_ne]
      exact hα
    have hval := h _ hβ
    rw [map_mul, norm_mul, hc_norm, hpow] at hval
    exact le_of_mul_le_mul_left hval hpos
  · intro h β hβ
    have hα : HasEigenvalue F ((q_E ^ (-(r * (d : ℤ))))⁻¹ * β) :=
      (hasEigenvalue_smul_iff hc_ne F β).mp hβ
    have hmul : β = q_E ^ (-(r * (d : ℤ))) * ((q_E ^ (-(r * (d : ℤ))))⁻¹ * β) :=
      (mul_inv_cancel_left₀ hc_ne β).symm
    rw [hmul, map_mul, norm_mul, hc_norm, hpow]
    exact mul_le_mul_of_nonneg_left (h _ hα) hpos.le

/-- **Tate twist weight shift (pure)**: given `q_E : E` with `ι q_E = q` and `1 ≤ q`, rescaling `F`
by `q_E ^ (-(r * d))` shifts punctual purity of weight `w` to weight `w - 2 * r`. -/
theorem isIotaPunctuallyPure_zpow_smul_iff {ι : E →+* ℂ} {q d : ℕ} {q_E : E}
    (hq : 1 ≤ q) (hq_E : ι q_E = q) (w r : ℤ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q d (w - 2 * r) ((q_E ^ (-(r * (d : ℤ)))) • F) ↔
      IsIotaPunctuallyPure ι q d w F := by
  rw [isIotaPunctuallyPure_iff_le_and_ge, isIotaPunctuallyPure_iff_le_and_ge,
    hasIotaWeightsLE_zpow_smul_iff hq hq_E w r F, hasIotaWeightsGE_zpow_smul_iff hq hq_E w r F]

end WeightCalculus

section PullbackPowers

open Polynomial

variable {E V : Type*} [Field E] [IsAlgClosed E] [AddCommGroup V] [Module E V]

omit [IsAlgClosed E] in
private lemma exists_eigenvector_of_list_prod {l : List E} {F : Module.End E V} {v : V}
    (hv : v ≠ 0) (h : (l.map fun c ↦ F - algebraMap E (Module.End E V) c).prod v = 0) :
    ∃ c ∈ l, ∃ w : V, w ≠ 0 ∧ F w = c • w := by
  induction l generalizing v with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h
    exact absurd h hv
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h
    set u := (t.map fun c ↦ F - algebraMap E (Module.End E V) c).prod v
    by_cases hu : u = 0
    · obtain ⟨c, hc, w, hw, hFw⟩ := ih hv hu
      exact ⟨c, List.mem_cons_of_mem a hc, w, hw, hFw⟩
    · refine ⟨a, List.mem_cons_self, u, hu, ?_⟩
      simpa [sub_eq_zero, algebraMap_end_apply] using h

/-- Over an algebraically closed field `E`, for `1 ≤ m`, the eigenvalues of `F ^ m` on any
`E`-vector space `V` are precisely the `m`-th powers of eigenvalues of `F`. -/
theorem hasEigenvalue_pow_iff {F : V →ₗ[E] V} {m : ℕ} (hm : 1 ≤ m) (β : E) :
    HasEigenvalue (F ^ m) β ↔ ∃ α : E, α ^ m = β ∧ HasEigenvalue F α := by
  constructor
  · intro hβ
    obtain ⟨v, hv_ne, hv_eq⟩ := (hasEigenvalue_iff_exists (F ^ m) β).mp hβ
    have hm0 : m ≠ 0 := by omega
    have hmon : (X ^ m - C β : E[X]).Monic := monic_X_pow_sub_C β hm0
    have hsplit : (X ^ m - C β : E[X]).Splits := IsAlgClosed.splits _
    set l : List E := (X ^ m - C β : E[X]).roots.toList
    have hprod : (X ^ m - C β : E[X]) = (l.map fun a : E ↦ X - C a).prod := by
      have h1 := hsplit.eq_prod_roots_of_monic hmon
      rw [← Multiset.coe_toList (X ^ m - C β : E[X]).roots, Multiset.map_coe,
        Multiset.prod_coe] at h1
      exact h1
    have haeval : (aeval (F : Module.End E V) (X ^ m - C β)) v = 0 := by
      simp [map_sub, map_pow, hv_eq, sub_self, algebraMap_end_apply]
    rw [hprod, map_list_prod] at haeval
    simp only [List.map_map, Function.comp_def, map_sub, aeval_X, aeval_C] at haeval
    obtain ⟨α, hα_mem, w, hw_ne, hFw⟩ := exists_eigenvector_of_list_prod hv_ne haeval
    have hα_roots : α ∈ (X ^ m - C β : E[X]).roots := Multiset.mem_toList.mp hα_mem
    have hroot : (X ^ m - C β : E[X]).IsRoot α := (mem_roots hmon.ne_zero).mp hα_roots
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot
    exact ⟨α, hroot, (hasEigenvalue_iff_exists F α).mpr ⟨w, hw_ne, hFw⟩⟩
  · rintro ⟨α, rfl, hα⟩
    obtain ⟨v, hv_ne, hv_eq⟩ := (hasEigenvalue_iff_exists F α).mp hα
    refine (hasEigenvalue_iff_exists (F ^ m) (α ^ m)).mpr ⟨v, hv_ne, ?_⟩
    clear hm hv_ne
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, map_smul, hv_eq, smul_smul, mul_comm]

omit [Field E] [IsAlgClosed E] [AddCommGroup V] [Module E V] in
private lemma rpow_mul_deg_eq (q d m : ℕ) (w : ℤ) :
    (q : ℝ) ^ (((m * d : ℕ) : ℝ) * (w : ℝ) / 2) =
      ((q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  push_cast
  ring

/-- **Pullback power invariance (`≤ w`)**: over `[IsAlgClosed E]` with `1 ≤ m`, `F ^ m` has
punctual weights `≤ w` at `(q, m * d)` iff `F` does at `(q, d)`. -/
theorem hasIotaWeightsLE_pow_iff {ι : E →+* ℂ} {q d m : ℕ} (hm : 1 ≤ m)
    (w : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsLE ι q (m * d) w (F ^ m) ↔ HasIotaWeightsLE ι q d w F := by
  have hm_pos : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  constructor
  · intro h α hα
    have hβ := h (α ^ m) ((hasEigenvalue_pow_iff hm _).mpr ⟨α, rfl, hα⟩)
    rw [map_pow, norm_pow, rpow_mul_deg_eq] at hβ
    have hrpow : (‖ι α‖ : ℝ) ^ (m : ℝ) ≤ ((q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)) ^ (m : ℝ) := by
      simpa only [Real.rpow_natCast] using hβ
    exact (Real.rpow_le_rpow_iff (norm_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg q) _) hm_pos).mp hrpow
  · intro h β hβ
    obtain ⟨α, rfl, hα⟩ := (hasEigenvalue_pow_iff hm β).mp hβ
    rw [map_pow, norm_pow, rpow_mul_deg_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h α hα) m

/-- **Pullback power invariance (`≥ w`)**: over `[IsAlgClosed E]` with `1 ≤ m`, `F ^ m` has
punctual weights `≥ w` at `(q, m * d)` iff `F` does at `(q, d)`. -/
theorem hasIotaWeightsGE_pow_iff {ι : E →+* ℂ} {q d m : ℕ} (hm : 1 ≤ m)
    (w : ℤ) (F : V →ₗ[E] V) :
    HasIotaWeightsGE ι q (m * d) w (F ^ m) ↔ HasIotaWeightsGE ι q d w F := by
  have hm_pos : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  constructor
  · intro h α hα
    have hβ := h (α ^ m) ((hasEigenvalue_pow_iff hm _).mpr ⟨α, rfl, hα⟩)
    rw [map_pow, norm_pow, rpow_mul_deg_eq] at hβ
    have hrpow : ((q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2)) ^ (m : ℝ) ≤ (‖ι α‖ : ℝ) ^ (m : ℝ) := by
      simpa only [Real.rpow_natCast] using hβ
    exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg q) _)
      (norm_nonneg _) hm_pos).mp hrpow
  · intro h β hβ
    obtain ⟨α, rfl, hα⟩ := (hasEigenvalue_pow_iff hm β).mp hβ
    rw [map_pow, norm_pow, rpow_mul_deg_eq]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q) _) (h α hα) m

/-- **Pullback power invariance (pure)**: over `[IsAlgClosed E]` with `1 ≤ m`, `F ^ m` is
$\iota$-punctually pure of weight `w` at `(q, m * d)` iff `F` is at `(q, d)`. -/
theorem isIotaPunctuallyPure_pow_iff {ι : E →+* ℂ} {q d m : ℕ} (hm : 1 ≤ m)
    (w : ℤ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q (m * d) w (F ^ m) ↔ IsIotaPunctuallyPure ι q d w F := by
  rw [isIotaPunctuallyPure_iff_le_and_ge, isIotaPunctuallyPure_iff_le_and_ge,
    hasIotaWeightsLE_pow_iff hm w F, hasIotaWeightsGE_pow_iff hm w F]

end PullbackPowers

section ContragredientDual

private lemma hasEigenvalue_iff_not_injective {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] (g : W →ₗ[E] W) (α : E) :
    HasEigenvalue g α ↔ ¬ Function.Injective (g - α • (LinearMap.id : W →ₗ[E] W)) := by
  have hsub : (g : Module.End E W) - α • (1 : Module.End E W) =
      g - α • (LinearMap.id : W →ₗ[E] W) := rfl
  rw [hasEigenvalue_iff, eigenspace_def, hsub, ne_eq, LinearMap.ker_eq_bot]

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- For a linear equivalence `F : V ≃ₗ[E] V` on a finite-dimensional `E`-vector space `V`, the
eigenvalues of the contragredient `(F.symm).toLinearMap.dualMap` are precisely the inverses `α⁻¹`
of eigenvalues `α ≠ 0` of `F.toLinearMap`. -/
theorem hasEigenvalue_dualMap_symm_iff (F : V ≃ₗ[E] V) (β : E) :
    HasEigenvalue F.symm.toLinearMap.dualMap β ↔
      ∃ α : E, α ≠ 0 ∧ β = α⁻¹ ∧ HasEigenvalue F.toLinearMap α := by
  rw [hasEigenvalue_dualMap_iff, hasEigenvalue_iff_exists]
  constructor
  · rintro ⟨v, hv_ne, hFv⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hFv
      exact hv_ne (F.symm.injective (hFv.trans (map_zero F.symm).symm))
    refine ⟨β⁻¹, inv_ne_zero hβ0, (inv_inv β).symm, ?_⟩
    refine (hasEigenvalue_iff_exists F.toLinearMap β⁻¹).mpr ⟨v, hv_ne, ?_⟩
    apply F.symm.injective
    change F.symm (F v) = F.symm (β⁻¹ • v)
    rw [F.symm_apply_apply, map_smul]
    change v = β⁻¹ • F.symm.toLinearMap v
    rw [hFv, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
  · rintro ⟨α, hα0, rfl, hα⟩
    obtain ⟨v, hv_ne, hFv⟩ := (hasEigenvalue_iff_exists F.toLinearMap α).mp hα
    refine ⟨v, hv_ne, ?_⟩
    apply F.injective
    change F (F.symm v) = F (α⁻¹ • v)
    rw [F.apply_symm_apply, map_smul]
    change v = α⁻¹ • F.toLinearMap v
    rw [hFv, smul_smul, inv_mul_cancel₀ hα0, one_smul]

omit [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V] in
private lemma rpow_neg_weight_eq (q d : ℕ) (w : ℤ) :
    (q : ℝ) ^ ((d : ℝ) * ((-w : ℤ) : ℝ) / 2) =
      ((q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2))⁻¹ := by
  rw [← Real.rpow_neg (Nat.cast_nonneg q)]
  congr 1
  push_cast
  ring

omit [FiniteDimensional E V] in
private lemma eigenvalue_ne_zero_of_linearEquiv (F : V ≃ₗ[E] V) {α : E}
    (hα : HasEigenvalue F.toLinearMap α) : α ≠ 0 := by
  rintro rfl
  obtain ⟨v, hv_ne, hFv⟩ := (hasEigenvalue_iff_exists F.toLinearMap 0).mp hα
  rw [zero_smul] at hFv
  exact hv_ne (F.injective (hFv.trans (map_zero F).symm))

/-- **Contragredient weight exchange (`≥ -w` vs `≤ w`)**: on a finite-dimensional `E`-vector space
`V` with `1 ≤ q`, `(F.symm).toLinearMap.dualMap` has punctual weights `≥ -w` iff `F.toLinearMap`
has punctual weights `≤ w`. -/
theorem hasIotaWeightsGE_dualMap_symm_iff {ι : E →+* ℂ} {q d : ℕ} (hq : 1 ≤ q)
    (w : ℤ) (F : V ≃ₗ[E] V) :
    HasIotaWeightsGE ι q d (-w) F.symm.toLinearMap.dualMap ↔
      HasIotaWeightsLE ι q d w F.toLinearMap := by
  have hq_pos : (0 : ℝ) < q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
  constructor
  · intro h α hα
    have hα0 := eigenvalue_ne_zero_of_linearEquiv F hα
    have hβ := h α⁻¹ ((hasEigenvalue_dualMap_symm_iff F α⁻¹).mpr ⟨α, hα0, rfl, hα⟩)
    rw [map_inv₀, norm_inv, rpow_neg_weight_eq] at hβ
    exact (inv_le_inv₀ hrpow_pos (norm_pos_iff.mpr ((map_ne_zero ι).mpr hα0))).mp hβ
  · intro h β hβ
    obtain ⟨α, hα0, rfl, hα⟩ := (hasEigenvalue_dualMap_symm_iff F β).mp hβ
    rw [map_inv₀, norm_inv, rpow_neg_weight_eq]
    exact (inv_le_inv₀ hrpow_pos (norm_pos_iff.mpr ((map_ne_zero ι).mpr hα0))).mpr (h α hα)

/-- **Contragredient weight exchange (`≤ -w` vs `≥ w`)**: on a finite-dimensional `E`-vector space
`V` with `1 ≤ q`, `(F.symm).toLinearMap.dualMap` has punctual weights `≤ -w` iff `F.toLinearMap`
has punctual weights `≥ w`. -/
theorem hasIotaWeightsLE_dualMap_symm_iff {ι : E →+* ℂ} {q d : ℕ} (hq : 1 ≤ q)
    (w : ℤ) (F : V ≃ₗ[E] V) :
    HasIotaWeightsLE ι q d (-w) F.symm.toLinearMap.dualMap ↔
      HasIotaWeightsGE ι q d w F.toLinearMap := by
  have hq_pos : (0 : ℝ) < q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
  constructor
  · intro h α hα
    have hα0 := eigenvalue_ne_zero_of_linearEquiv F hα
    have hβ := h α⁻¹ ((hasEigenvalue_dualMap_symm_iff F α⁻¹).mpr ⟨α, hα0, rfl, hα⟩)
    rw [map_inv₀, norm_inv, rpow_neg_weight_eq] at hβ
    exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero ι).mpr hα0)) hrpow_pos).mp hβ
  · intro h β hβ
    obtain ⟨α, hα0, rfl, hα⟩ := (hasEigenvalue_dualMap_symm_iff F β).mp hβ
    rw [map_inv₀, norm_inv, rpow_neg_weight_eq]
    exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero ι).mpr hα0)) hrpow_pos).mpr (h α hα)

/-- **Contragredient weight reversal (pure)**: on a finite-dimensional `E`-vector space `V` with
`1 ≤ q`, `(F.symm).toLinearMap.dualMap` is $\iota$-punctually pure of weight `-w` iff
`F.toLinearMap` is $\iota$-punctually pure of weight `w`. -/
theorem isIotaPunctuallyPure_dualMap_symm_iff {ι : E →+* ℂ} {q d : ℕ} (hq : 1 ≤ q)
    (w : ℤ) (F : V ≃ₗ[E] V) :
    IsIotaPunctuallyPure ι q d (-w) F.symm.toLinearMap.dualMap ↔
      IsIotaPunctuallyPure ι q d w F.toLinearMap := by
  rw [isIotaPunctuallyPure_iff_le_and_ge, isIotaPunctuallyPure_iff_le_and_ge,
    hasIotaWeightsLE_dualMap_symm_iff hq w F, hasIotaWeightsGE_dualMap_symm_iff hq w F, and_comm]

end ContragredientDual

/-! ### Short-exact two-out-of-three closure and Deligne weight orthogonality -/

section ShortExact

variable {E V₁ V₂ V₃ : Type*} [Field E]
  [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
  [AddCommGroup V₃] [Module E V₃] [FiniteDimensional E V₃]

/-- Across a short exact sequence `0 → V₁ →[i] V₂ →[p] V₃ → 0` of finite-dimensional `E`-vector
spaces with `i.comp F₁ = F₂.comp i` and `p.comp F₂ = F₃.comp p`, the eigenvalues of `F₂` are
precisely the union of the eigenvalues of `F₁` and `F₃`. -/
theorem hasEigenvalue_shortExact_iff {i : V₁ →ₗ[E] V₂} {p : V₂ →ₗ[E] V₃}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂} {F₃ : V₃ →ₗ[E] V₃}
    (hiF : i.comp F₁ = F₂.comp i) (hpF : p.comp F₂ = F₃.comp p) (α : E) :
    HasEigenvalue F₂ α ↔ HasEigenvalue F₁ α ∨ HasEigenvalue F₃ α := by
  rw [hasEigenvalue_iff_not_injective, hasEigenvalue_iff_not_injective,
    hasEigenvalue_iff_not_injective, ← not_and_or]
  refine not_congr ?_
  set g₁ := F₁ - α • LinearMap.id
  set g₂ := F₂ - α • LinearMap.id
  set g₃ := F₃ - α • LinearMap.id
  have hig : ∀ x, i (g₁ x) = g₂ (i x) := fun x ↦ by
    have h := LinearMap.congr_fun hiF x
    simp only [LinearMap.comp_apply] at h
    simp [g₁, g₂, map_sub, map_smul, h]
  have hpg : ∀ y, p (g₂ y) = g₃ (p y) := fun y ↦ by
    have h := LinearMap.congr_fun hpF y
    simp only [LinearMap.comp_apply] at h
    simp [g₂, g₃, map_sub, map_smul, h]
  constructor
  · intro hg₂
    have hg₁ : Function.Injective g₁ :=
      (injective_iff_map_eq_zero g₁).mpr fun x hx ↦
        (injective_iff_map_eq_zero i).mp hi x
          ((injective_iff_map_eq_zero g₂).mp hg₂ (i x) (by rw [← hig, hx, map_zero]))
    have hg₂_surj : Function.Surjective g₂ := LinearMap.injective_iff_surjective.mp hg₂
    have hg₃_surj : Function.Surjective g₃ := fun z ↦ by
      obtain ⟨y, rfl⟩ := hp z
      obtain ⟨y', rfl⟩ := hg₂_surj y
      exact ⟨p y', (hpg y').symm⟩
    exact ⟨hg₁, LinearMap.injective_iff_surjective.mpr hg₃_surj⟩
  · rintro ⟨hg₁, hg₃⟩
    refine (injective_iff_map_eq_zero g₂).mpr fun y hy ↦ ?_
    have hpy : p y = 0 :=
      (injective_iff_map_eq_zero g₃).mp hg₃ (p y) (by rw [← hpg, hy, map_zero])
    have hy_mem : y ∈ LinearMap.range i := by
      rw [hexact]
      exact LinearMap.mem_ker.mpr hpy
    obtain ⟨x, rfl⟩ := hy_mem
    have hgx : g₁ x = 0 :=
      (injective_iff_map_eq_zero i).mp hi (g₁ x) (by rw [hig, hy])
    have hx0 : x = 0 := (injective_iff_map_eq_zero g₁).mp hg₁ x hgx
    rw [hx0, map_zero]

/-- **Short-exact two-out-of-three closure (pure)**: across a short exact sequence of
finite-dimensional `E`-vector spaces, `F₂` is $\iota$-punctually pure of weight `w` iff both `F₁`
and `F₃` are. -/
theorem isIotaPunctuallyPure_shortExact_iff {i : V₁ →ₗ[E] V₂} {p : V₂ →ₗ[E] V₃}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂} {F₃ : V₃ →ₗ[E] V₃}
    (hiF : i.comp F₁ = F₂.comp i) (hpF : p.comp F₂ = F₃.comp p)
    (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) :
    IsIotaPunctuallyPure ι q d w F₂ ↔
      IsIotaPunctuallyPure ι q d w F₁ ∧ IsIotaPunctuallyPure ι q d w F₃ := by
  simp only [isIotaPunctuallyPure_iff,
    hasEigenvalue_shortExact_iff hi hp hexact hiF hpF, or_imp, forall_and]

/-- **Short-exact two-out-of-three closure (`≤ w`)**: across a short exact sequence of
finite-dimensional `E`-vector spaces, `F₂` has punctual weights `≤ w` iff both `F₁` and `F₃` do. -/
theorem hasIotaWeightsLE_shortExact_iff {i : V₁ →ₗ[E] V₂} {p : V₂ →ₗ[E] V₃}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂} {F₃ : V₃ →ₗ[E] V₃}
    (hiF : i.comp F₁ = F₂.comp i) (hpF : p.comp F₂ = F₃.comp p)
    (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) :
    HasIotaWeightsLE ι q d w F₂ ↔
      HasIotaWeightsLE ι q d w F₁ ∧ HasIotaWeightsLE ι q d w F₃ := by
  simp only [hasIotaWeightsLE_iff,
    hasEigenvalue_shortExact_iff hi hp hexact hiF hpF, or_imp, forall_and]

/-- **Short-exact two-out-of-three closure (`≥ w`)**: across a short exact sequence of
finite-dimensional `E`-vector spaces, `F₂` has punctual weights `≥ w` iff both `F₁` and `F₃` do. -/
theorem hasIotaWeightsGE_shortExact_iff {i : V₁ →ₗ[E] V₂} {p : V₂ →ₗ[E] V₃}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂} {F₃ : V₃ →ₗ[E] V₃}
    (hiF : i.comp F₁ = F₂.comp i) (hpF : p.comp F₂ = F₃.comp p)
    (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) :
    HasIotaWeightsGE ι q d w F₂ ↔
      HasIotaWeightsGE ι q d w F₁ ∧ HasIotaWeightsGE ι q d w F₃ := by
  simp only [hasIotaWeightsGE_iff,
    hasEigenvalue_shortExact_iff hi hp hexact hiF hpF, or_imp, forall_and]

end ShortExact

section WeightOrthogonality

variable {E V₁ V₂ : Type*} [Field E] [IsAlgClosed E]
  [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
  [AddCommGroup V₂] [Module E V₂]

private lemma exists_common_eigenvalue_of_ne_zero {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    {φ : V₁ →ₗ[E] V₂} (hφ : φ.comp F₁ = F₂.comp φ) (hne : φ ≠ 0) :
    ∃ α : E, HasEigenvalue F₁ α ∧ HasEigenvalue F₂ α := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : V₁, φ v ≠ 0 := by
    by_contra! hall
    exact hne (LinearMap.ext hall)
  set K : Submodule E V₁ := LinearMap.ker φ
  set W : Submodule E V₂ := LinearMap.range φ
  have hK_inv : ∀ x ∈ K, F₁ x ∈ K := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := LinearMap.congr_fun hφ x
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]
  have hW_inv : ∀ y ∈ W, F₂ y ∈ W := by
    rintro y ⟨x, rfl⟩
    refine ⟨F₁ x, ?_⟩
    have h := LinearMap.congr_fun hφ x
    simpa only [LinearMap.comp_apply] using h
  have : Nontrivial W := ⟨⟨0, W.zero_mem⟩, ⟨φ v₀, LinearMap.mem_range_self φ v₀⟩,
    fun h0 ↦ hv₀ (congrArg Subtype.val h0).symm⟩
  let FW : Module.End E W := F₂.restrict hW_inv
  obtain ⟨α, hαW⟩ := exists_eigenvalue FW
  obtain ⟨⟨w, _⟩, hw_ne, hFW⟩ := (hasEigenvalue_iff_exists FW α).mp hαW
  have hα_F₂ : HasEigenvalue F₂ α :=
    (hasEigenvalue_iff_exists F₂ α).mpr
      ⟨w, fun h0 ↦ hw_ne (Subtype.ext h0), congrArg Subtype.val hFW⟩
  let FK_quot : (V₁ ⧸ K) →ₗ[E] (V₁ ⧸ K) := K.mapQ K F₁ hK_inv
  have hequiv : φ.quotKerEquivRange.toLinearMap.comp FK_quot =
      FW.comp φ.quotKerEquivRange.toLinearMap := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    apply Subtype.ext
    have h := LinearMap.congr_fun hφ x
    simp only [LinearMap.comp_apply, FK_quot, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_apply_mk, FW, LinearMap.restrict_apply] at h ⊢
    exact h
  have hα_quot : HasEigenvalue FK_quot α :=
    (hasEigenvalue_iff_of_linearEquiv φ.quotKerEquivRange hequiv α).mpr hαW
  let FK : K →ₗ[E] K := F₁.restrict hK_inv
  have hiF : K.subtype.comp FK = F₁.comp K.subtype := LinearMap.ext fun _ ↦ rfl
  have hpF : K.mkQ.comp F₁ = FK_quot.comp K.mkQ := LinearMap.ext fun _ ↦ rfl
  have hα_F₁ : HasEigenvalue F₁ α :=
    (hasEigenvalue_shortExact_iff K.injective_subtype K.mkQ_surjective
      (LinearMap.exact_subtype_mkQ K).linearMap_ker_eq.symm hiF hpF α).mpr (Or.inr hα_quot)
  exact ⟨α, hα_F₁, hα_F₂⟩

/-- **Deligne Weight Orthogonality (bounded weights)**: over an algebraically closed field `E` with
`1 < q`, `1 ≤ d`, and `[FiniteDimensional E V₁]`, if `F₁` has punctual weights `≥ w₁`, `F₂` has
punctual weights `≤ w₂`, and `w₂ < w₁`, then every intertwining linear map `φ : V₁ →ₗ[E] V₂`
(`φ.comp F₁ = F₂.comp φ`) vanishes. -/
theorem eq_zero_of_hasIotaWeightsGE_of_hasIotaWeightsLE_of_lt {ι : E →+* ℂ} {q d : ℕ}
    (hq : 1 < q) (hd : 1 ≤ d) {w₁ w₂ : ℤ} (hw : w₂ < w₁)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (h₁ : HasIotaWeightsGE ι q d w₁ F₁) (h₂ : HasIotaWeightsLE ι q d w₂ F₂)
    {φ : V₁ →ₗ[E] V₂} (hφ : φ.comp F₁ = F₂.comp φ) :
    φ = 0 := by
  by_contra hne
  obtain ⟨α, hα₁, hα₂⟩ := exists_common_eigenvalue_of_ne_zero hφ hne
  have hle : (q : ℝ) ^ ((d : ℝ) * (w₁ : ℝ) / 2) ≤ (q : ℝ) ^ ((d : ℝ) * (w₂ : ℝ) / 2) :=
    (h₁ α hα₁).trans (h₂ α hα₂)
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hd_pos : (0 : ℝ) < d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlt : (q : ℝ) ^ ((d : ℝ) * (w₂ : ℝ) / 2) < (q : ℝ) ^ ((d : ℝ) * (w₁ : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt hq'
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Int.cast_lt.mpr hw) hd_pos) (by positivity))
  exact not_lt_of_ge hle hlt

/-- **Deligne Weight Orthogonality (distinct pure weights)**: over an algebraically closed field
`E` with `1 < q`, `1 ≤ d`, and `[FiniteDimensional E V₁]`, if `F₁` is $\iota$-punctually pure of
weight `w₁`, `F₂` is $\iota$-punctually pure of weight `w₂`, and `w₁ ≠ w₂`, then every intertwining
linear map `φ : V₁ →ₗ[E] V₂` (`φ.comp F₁ = F₂.comp φ`) vanishes. -/
theorem eq_zero_of_isIotaPunctuallyPure_of_ne {ι : E →+* ℂ} {q d : ℕ}
    (hq : 1 < q) (hd : 1 ≤ d) {w₁ w₂ : ℤ} (hw : w₁ ≠ w₂)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (h₁ : IsIotaPunctuallyPure ι q d w₁ F₁) (h₂ : IsIotaPunctuallyPure ι q d w₂ F₂)
    {φ : V₁ →ₗ[E] V₂} (hφ : φ.comp F₁ = F₂.comp φ) :
    φ = 0 := by
  by_contra hne
  obtain ⟨α, hα₁, hα₂⟩ := exists_common_eigenvalue_of_ne_zero hφ hne
  have hpow : (q : ℝ) ^ ((d : ℝ) * (w₁ : ℝ) / 2) = (q : ℝ) ^ ((d : ℝ) * (w₂ : ℝ) / 2) :=
    (h₁ α hα₁).symm.trans (h₂ α hα₂)
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hexp := Real.rpow_right_inj (by positivity) hq'.ne' |>.mp hpow
  have hd' : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hw_real : (w₁ : ℝ) = w₂ := mul_left_cancel₀ hd' (by linarith)
  exact hw (by exact_mod_cast hw_real)

end WeightOrthogonality

end Module.End

/-! ### Quadratic closed-point and unipotent Jordan weight witnesses -/

namespace AlgebraicGeometry

open Polynomial CategoryTheory

/-- The irreducible quadratic polynomial $X^2 + X + 1 \in \mathbb{F}_2[X]$. -/
noncomputable def quadraticIrreducibleZMod2 : Polynomial (ZMod 2) := X ^ 2 + X + 1

/-- Unfolded definition of `AlgebraicGeometry.quadraticIrreducibleZMod2`. -/
theorem quadraticIrreducibleZMod2_def :
    quadraticIrreducibleZMod2 = (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := rfl

/-- $X^2 + X + 1$ is monic of degree $2$ over `ZMod 2`. -/
theorem monic_quadraticIrreducibleZMod2 : quadraticIrreducibleZMod2.Monic := by
  rw [quadraticIrreducibleZMod2_def, add_assoc]
  exact monic_X_pow_add (by compute_degree!)

/-- `quadraticIrreducibleZMod2` has `natDegree` equal to `2`. -/
@[simp, grind =]
theorem natDegree_quadraticIrreducibleZMod2 : quadraticIrreducibleZMod2.natDegree = 2 := by
  rw [quadraticIrreducibleZMod2_def]
  compute_degree!

/-- $X^2 + X + 1$ is irreducible over `ZMod 2`. -/
theorem irreducible_quadraticIrreducibleZMod2 : Irreducible quadraticIrreducibleZMod2 := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_quadraticIrreducibleZMod2]
    decide
  · intro x
    rw [quadraticIrreducibleZMod2_def, IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

private lemma finrank_eq_of_ringEquiv_comp {k A B : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (e : A ≃+* B)
    (he : algebraMap k B = e.toRingHom.comp (algebraMap k A)) :
    Module.finrank k B = Module.finrank k A :=
  (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl k) e (by rw [he]; ext; simp)).symm

/-- Every point of `Spec (.of (AdjoinRoot quadraticIrreducibleZMod2))` over `Spec (.of (ZMod 2))`
is a closed point of residue degree `2`. -/
theorem closedPointDegree_adjoinRoot_quadraticIrreducibleZMod2
    (x₀ : Spec (.of (AdjoinRoot quadraticIrreducibleZMod2))) :
    x₀ ∈ closedPoints (Spec (.of (AdjoinRoot quadraticIrreducibleZMod2))) ∧
      closedPointDegree
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (AdjoinRoot quadraticIrreducibleZMod2))))
        x₀ = 2 := by
  have : Fact (Irreducible quadraticIrreducibleZMod2) := ⟨irreducible_quadraticIrreducibleZMod2⟩
  let A₀ := AdjoinRoot quadraticIrreducibleZMod2
  let f : Spec (.of A₀) ⟶ Spec (.of (ZMod 2)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) A₀))
  have hx_closed : x₀ ∈ closedPoints (Spec (.of A₀)) := by
    rw [closedPoints_eq_univ]
    trivial
  refine ⟨hx_closed, ?_⟩
  rw [closedPointDegree_def]
  let eIso : CommRingCat.of A₀ ≅ (Spec (.of A₀)).residueField x₀ :=
    (Scheme.Spec.residueFieldIsoOfField x₀).symm
  let eA : A₀ ≃+* ((Spec (.of A₀)).residueField x₀) := eIso.commRingCatIsoToRingEquiv
  have hpre : Spec.preimage ((Spec (.of A₀)).fromSpecResidueField x₀ ≫ f) =
      CommRingCat.ofHom (algebraMap (ZMod 2) A₀) ≫ eIso.hom := by
    have hid := preimage_fromSpecResidueField_comp_eq (𝟙 (Spec (.of A₀))) x₀
    rw [Category.comp_id, Scheme.Hom.id_appTop, Category.id_comp] at hid
    have heIso : eIso.hom = (Scheme.ΓSpecIso (.of A₀)).inv ≫ (Spec (.of A₀)).Γevaluation x₀ :=
      Scheme.Spec.residueFieldIsoOfField_inv x₀
    rw [Spec.preimage_comp, show f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) A₀)) from rfl,
      Spec.preimage_map, hid, heIso]
  let algRes : Algebra (ZMod 2) ((Spec (.of A₀)).residueField x₀) :=
    (Spec.preimage ((Spec (.of A₀)).fromSpecResidueField x₀ ≫ f)).hom.toAlgebra
  have hcomp : @algebraMap (ZMod 2) ((Spec (.of A₀)).residueField x₀) _ _ algRes =
      eA.toRingHom.comp (algebraMap (ZMod 2) A₀) := by
    change (Spec.preimage ((Spec (.of A₀)).fromSpecResidueField x₀ ≫ f)).hom = _
    rw [hpre]
    rfl
  have hfin : @Module.finrank (ZMod 2) ((Spec (.of A₀)).residueField x₀) _ _ algRes.toModule =
      Module.finrank (ZMod 2) A₀ :=
    @finrank_eq_of_ringEquiv_comp (ZMod 2) A₀ ((Spec (.of A₀)).residueField x₀) _ _ _ _ algRes
      eA hcomp
  rw [hfin, Module.finrank_eq_card_basis
    (AdjoinRoot.powerBasisAux monic_quadraticIrreducibleZMod2.ne_zero), Fintype.card_fin,
    natDegree_quadraticIrreducibleZMod2]

/-- Explicit existential closed-point witness of residue degree `2` over `ZMod 2`. -/
theorem exists_closedPoint_closedPointDegree_eq_two :
    ∃ x₀ ∈ closedPoints (Spec (.of (AdjoinRoot quadraticIrreducibleZMod2))),
      closedPointDegree
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (AdjoinRoot quadraticIrreducibleZMod2))))
        x₀ = 2 := by
  have : Fact (Irreducible quadraticIrreducibleZMod2) := ⟨irreducible_quadraticIrreducibleZMod2⟩
  exact ⟨IsLocalRing.closedPoint (AdjoinRoot quadraticIrreducibleZMod2),
    closedPointDegree_adjoinRoot_quadraticIrreducibleZMod2 _⟩

end AlgebraicGeometry

namespace Module.End

/-- The unipotent `2 × 2` Jordan block on `ℂ × ℂ` sending `(z₁, z₂) ↦ (z₁ + z₂, z₂)`. -/
noncomputable def unipotentJordanBlock : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun z := (z.1 + z.2, z.2)
  map_add' x y := by ext <;> simp [add_left_comm, add_assoc]
  map_smul' c x := by ext <;> simp [mul_add]

/-- Unfolded definition of `Module.End.unipotentJordanBlock`. -/
theorem unipotentJordanBlock_def :
    unipotentJordanBlock =
      { toFun := fun z : ℂ × ℂ ↦ (z.1 + z.2, z.2)
        map_add' := fun x y ↦ by ext <;> simp [add_left_comm, add_assoc]
        map_smul' := fun c x ↦ by ext <;> simp [mul_add] } := rfl

/-- Evaluation formula `unipotentJordanBlock z = (z.1 + z.2, z.2)`. -/
@[simp, grind =]
theorem unipotentJordanBlock_apply (z : ℂ × ℂ) :
    unipotentJordanBlock z = (z.1 + z.2, z.2) := rfl

/-- The sole eigenvalue of `unipotentJordanBlock` on `ℂ × ℂ` is `1`. -/
theorem hasEigenvalue_unipotentJordanBlock_iff (α : ℂ) :
    HasEigenvalue unipotentJordanBlock α ↔ α = 1 := by
  rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨⟨z₁, z₂⟩, hz_mem, hz_ne⟩
    rw [mem_eigenspace_iff, unipotentJordanBlock_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul,
      Prod.mk.injEq] at hz_mem
    rcases hz_mem with ⟨h1, h2⟩
    by_cases hz₂ : z₂ = 0
    · rw [hz₂, add_zero] at h1
      have hz₁ : z₁ ≠ 0 := fun h0 ↦ hz_ne (Prod.ext h0 hz₂)
      exact mul_right_cancel₀ hz₁ (h1.symm.trans (one_mul z₁).symm)
    · exact mul_right_cancel₀ hz₂ (h2.symm.trans (one_mul z₂).symm)
  · rintro rfl
    refine ⟨(1, 0), ?_, by simp⟩
    rw [mem_eigenspace_iff, unipotentJordanBlock_apply]
    simp

/-- Over `ℂ` (`ι = RingHom.id ℂ`, `q = 2`, `d = 1`), `unipotentJordanBlock` is $\iota$-punctually
pure of weight `0`. -/
theorem isIotaPunctuallyPure_unipotentJordanBlock :
    IsIotaPunctuallyPure (RingHom.id ℂ) 2 1 0 unipotentJordanBlock := by
  intro α hα
  rw [(hasEigenvalue_unipotentJordanBlock_iff α).mp hα]
  simp

/-- Negative witness: `unipotentJordanBlock` is not $\iota$-punctually pure of weight `2` at
`(q = 2, d = 1)`, nor does it have weights `≤ -2` or `≥ 2`. -/
theorem not_isIotaPunctuallyPure_two_unipotentJordanBlock :
    ¬ IsIotaPunctuallyPure (RingHom.id ℂ) 2 1 2 unipotentJordanBlock ∧
      ¬ HasIotaWeightsLE (RingHom.id ℂ) 2 1 (-2) unipotentJordanBlock ∧
      ¬ HasIotaWeightsGE (RingHom.id ℂ) 2 1 2 unipotentJordanBlock := by
  have heig : HasEigenvalue unipotentJordanBlock 1 :=
    (hasEigenvalue_unipotentJordanBlock_iff 1).mpr rfl
  refine ⟨fun hp ↦ ?_, fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have h := hp 1 heig
    norm_num at h
  · have h := hle 1 heig
    norm_num at h
  · have h := hge 1 heig
    norm_num at h

/-- `unipotentJordanBlock` is not semisimple (`¬ IsSemisimple unipotentJordanBlock`), demonstrating
that Deligne punctual purity does not require semisimplicity. -/
theorem not_isSemisimple_unipotentJordanBlock :
    ¬ IsSemisimple unipotentJordanBlock := by
  intro hss
  have hgen := hss.isFinitelySemisimple.genEigenspace_eq_eigenspace 1 (k := 2) (by decide)
  have hmem2 : ((0 : ℂ), (1 : ℂ)) ∈ genEigenspace unipotentJordanBlock 1 (2 : ℕ) := by
    rw [mem_genEigenspace_nat]
    ext <;> simp [sq]
  change ((0 : ℂ), (1 : ℂ)) ∈ genEigenspace unipotentJordanBlock 1 (2 : ℕ∞) at hmem2
  rw [hgen, mem_eigenspace_iff] at hmem2
  have hfst := congrArg Prod.fst hmem2
  norm_num at hfst

private lemma eq_of_hasEigenvalue_smul_id {c α : ℂ}
    (hα : HasEigenvalue (c • (LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))) α) : α = c := by
  obtain ⟨v, hv_ne, hFv⟩ :=
    (hasEigenvalue_iff_exists (c • (LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))) α).mp hα
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hFv
  have hsub : (c - α) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hFv
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)).symm

/-- Scalar multiplication `(2 : ℂ) • LinearMap.id` on `ℂ × ℂ` is $\iota$-punctually pure of weight
`2` at `(q = 2, d = 1)`. -/
theorem isIotaPunctuallyPure_two_smul_id :
    IsIotaPunctuallyPure (RingHom.id ℂ) 2 1 2
      ((2 : ℂ) • (LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))) := by
  intro α hα; rw [eq_of_hasEigenvalue_smul_id hα]; norm_num

/-- Every `ℂ`-linear map intertwining `unipotentJordanBlock` (weight `0`) and `(2 : ℂ) • id`
(weight `2`) vanishes in either direction. -/
theorem eq_zero_of_intertwine_unipotentJordanBlock_two_smul_id
    (φ : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (hφ : φ.comp unipotentJordanBlock = ((2 : ℂ) • LinearMap.id).comp φ ∨
      φ.comp ((2 : ℂ) • LinearMap.id) = unipotentJordanBlock.comp φ) :
    φ = 0 := by
  rcases hφ with h1 | h2
  · exact eq_zero_of_isIotaPunctuallyPure_of_ne (by decide) (by decide) (by decide)
      isIotaPunctuallyPure_unipotentJordanBlock isIotaPunctuallyPure_two_smul_id h1
  · exact eq_zero_of_isIotaPunctuallyPure_of_ne (by decide) (by decide) (by decide)
      isIotaPunctuallyPure_two_smul_id isIotaPunctuallyPure_unipotentJordanBlock h2

/-- Both the first-coordinate embedding `LinearMap.inl ℂ ℂ ℂ : ℂ →ₗ[ℂ] ℂ × ℂ` (`z ↦ (z, 0)`) and
the projection `(z₁, z₂) ↦ (z₁, 0)` on `ℂ × ℂ` are nonzero linear maps intertwining weight-`0`
identity operators with `unipotentJordanBlock`. -/
theorem intertwine_inl_id_unipotentJordanBlock :
    (LinearMap.inl ℂ ℂ ℂ ≠ 0 ∧
      (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.id : ℂ →ₗ[ℂ] ℂ) =
        unipotentJordanBlock.comp (LinearMap.inl ℂ ℂ ℂ)) ∧
    ∃ ψ : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ), ψ ≠ 0 ∧
      IsIotaPunctuallyPure (RingHom.id ℂ) 2 1 0 ((1 : ℂ) • (LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ)) ∧
      ψ.comp ((1 : ℂ) • LinearMap.id) = unipotentJordanBlock.comp ψ := by
  refine ⟨⟨?_, ?_⟩, (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ), ?_, ?_, ?_⟩
  · intro h0
    have h := LinearMap.congr_fun h0 1
    simp at h
  · apply LinearMap.ext
    intro z
    simp
  · intro h0
    have h := LinearMap.congr_fun h0 (1, 0)
    simp at h
  · intro α hα; rw [eq_of_hasEigenvalue_smul_id hα]; simp
  · apply LinearMap.ext
    rintro ⟨z₁, z₂⟩
    simp

end Module.End
