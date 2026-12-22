/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthogonal Submodule Decompositions and Operator Splittings

This module develops submodule orthogonality, internal orthogonal direct-sum decompositions,
basis-partition decompositions, component projections and invariant endomorphism splittings,
isometry equivalence of decompositions, and concrete asymmetric bilinear witnesses on `Fin 3 → ℝ`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `LinearMap.BilinForm.IsOrthoSubmodules`: elementwise submodule orthogonality
  `∀ u ∈ U, ∀ w ∈ W, B u w = 0` without assuming symmetry or reflexivity.
* `LinearMap.BilinForm.IsOrthogonalDirectSum`: internal direct-sum decomposition
  `DirectSum.IsInternal U` with pairwise `B`-orthogonal summands.
* `LinearMap.BilinForm.componentProj`: canonical `R`-linear projection onto the `i`-th summand of
  an internal direct-sum decomposition over an arbitrary index type.
* `LinearMap.BilinForm.componentEnd`: `i`-th component endomorphism `f ∘ₗ componentProj hU i`.
* `LinearMap.BilinForm.AreEquivalentDecompositions`: equivalence of indexed submodule
  decompositions under self-isometries `B.IsometryEquiv B` and index bijections.
* `LinearMap.BilinForm.asymFinThreeBilin`: concrete asymmetric, non-reflexive bilinear form on
  `Fin 3 → ℝ`.

## Main results

* `LinearMap.BilinForm.isOrthoSubmodules_iff_le_orthogonal`,
  `LinearMap.BilinForm.isOrthoSubmodules_bot_left`,
  `LinearMap.BilinForm.isOrthoSubmodules_bot_right`,
  `LinearMap.BilinForm.isOrthoSubmodules_span_iff`,
  `LinearMap.BilinForm.Isometry.isOrthoSubmodules_map`,
  `LinearMap.BilinForm.IsometryEquiv.isOrthoSubmodules_map_iff`:
  lattice, generator, and isometric functoriality characterizations of submodule orthogonality.
* `LinearMap.BilinForm.isOrthogonalDirectSum_cond_iff`,
  `LinearMap.BilinForm.IsOrthogonalDirectSum.map`:
  two-term `Bool` characterization requiring orthogonality in both orders, and transport under
  self-isometries.
* `LinearMap.BilinForm.isInternal_span_partition`,
  `LinearMap.BilinForm.isOrthogonalDirectSum_span_partition`:
  arbitrary-index basis-partition internal and orthogonal direct-sum decompositions.
* `LinearMap.BilinForm.componentProj_apply_of_mem`,
  `LinearMap.BilinForm.componentProj_apply_of_mem_ne`,
  `LinearMap.BilinForm.componentProj_apply_of_mem_iSup_ne`,
  `LinearMap.BilinForm.finsum_componentProj_apply`,
  `LinearMap.BilinForm.componentEnd_apply_of_mem`,
  `LinearMap.BilinForm.componentEnd_mem_of_invariant`,
  `LinearMap.BilinForm.componentEnd_apply_of_mem_ne`,
  `LinearMap.BilinForm.componentEnd_apply_of_mem_iSup_ne`,
  `LinearMap.BilinForm.hasFiniteSupport_componentEnd`,
  `LinearMap.BilinForm.finsum_componentEnd_apply`,
  `LinearMap.BilinForm.sum_componentEnd_of_fintype`:
  component projections, invariant summand preservation, and finite-support / finite-index operator
  reconstructions.
* `LinearMap.BilinForm.areEquivalentDecompositions_refl`,
  `LinearMap.BilinForm.areEquivalentDecompositions_symm`,
  `LinearMap.BilinForm.areEquivalentDecompositions_trans`,
  `LinearMap.BilinForm.IsOrthogonalDirectSum.of_areEquivalentDecompositions`:
  equivalence relation properties and preservation of `IsOrthogonalDirectSum`.
* `LinearMap.BilinForm.asymFinThree_positive_witness`,
  `LinearMap.BilinForm.asymFinThree_negative_witnesses`:
  concrete positive and negative witnesses exhibiting chirality, failure of one-sided
  orthogonality, invariant splitting, and non-equivalence of `(2, 1)` and `(3, 0)` decompositions.

## References

* N. Bourbaki, *Algèbre. Chapitre IX*, Springer, Berlin, 2007, ISBN 978-3-540-35338-6.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer, New York, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften 270,
  Springer-Verlag, Berlin, 1985, doi:10.1007/978-3-642-69971-9.
* Hani Abdelwahab, Elisabete Barreiro, Antonio J. Calderón, José M. Sánchez, *Decompositions of
  linear operators on pre-euclidean spaces by means of graphs*, arXiv:2401.12916 (2024) (source
  licensed under CC BY 4.0).

## Tags

bilinear form, orthogonal direct sum, submodule orthogonality, operator splitting, asymmetric form
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule
open scoped DirectSum

/-! ### Part 1: Submodule Orthogonality -/

section OrthoSubmodules

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two submodules `U` and `W` of a bilinear space `(M, B)` are *orthogonal*
(`B.IsOrthoSubmodules U W`) when `B u w = 0` for all `u ∈ U` and `w ∈ W`. -/
@[expose] def IsOrthoSubmodules (B : BilinForm R M) (U W : Submodule R M) : Prop :=
  ∀ u ∈ U, ∀ w ∈ W, B u w = 0

/-- Definitional equality unfolding `LinearMap.BilinForm.IsOrthoSubmodules`. -/
theorem isOrthoSubmodules_def (B : BilinForm R M) (U W : Submodule R M) :
    B.IsOrthoSubmodules U W = ∀ u ∈ U, ∀ w ∈ W, B u w = 0 :=
  rfl

/-- Characterization of `LinearMap.BilinForm.IsOrthoSubmodules` via elementwise vanishing. -/
@[simp, grind =]
theorem isOrthoSubmodules_iff (B : BilinForm R M) (U W : Submodule R M) :
    B.IsOrthoSubmodules U W ↔ ∀ u ∈ U, ∀ w ∈ W, B u w = 0 :=
  Iff.rfl

/-- Submodule orthogonality `B.IsOrthoSubmodules U W` holds if and only if `W` lies in the right
orthogonal complement `B.orthogonal U`. -/
theorem isOrthoSubmodules_iff_le_orthogonal (B : BilinForm R M) (U W : Submodule R M) :
    B.IsOrthoSubmodules U W ↔ W ≤ B.orthogonal U :=
  ⟨fun h _ hw _ hu ↦ h _ hu _ hw, fun h _ hu _ hw ↦ h hw _ hu⟩

/-- The zero submodule `⊥` is orthogonal on the left to every submodule. -/
theorem isOrthoSubmodules_bot_left (B : BilinForm R M) (W : Submodule R M) :
    B.IsOrthoSubmodules ⊥ W := by
  simp

/-- The zero submodule `⊥` is orthogonal on the right to every submodule. -/
theorem isOrthoSubmodules_bot_right (B : BilinForm R M) (U : Submodule R M) :
    B.IsOrthoSubmodules U ⊥ := by
  simp

/-- Two spanned submodules `Submodule.span R s` and `Submodule.span R t` are `B`-orthogonal if
and only if `B u w = 0` for all generators `u ∈ s` and `w ∈ t`. -/
theorem isOrthoSubmodules_span_iff (B : BilinForm R M) (s t : Set M) :
    B.IsOrthoSubmodules (Submodule.span R s) (Submodule.span R t) ↔
      ∀ u ∈ s, ∀ w ∈ t, B u w = 0 := by
  rw [isOrthoSubmodules_iff_le_orthogonal, Submodule.span_le]
  refine ⟨fun h u hu w hw ↦ h hw u (Submodule.subset_span hu), fun h w hw u hu ↦ ?_⟩
  have hker : Submodule.span R s ≤ LinearMap.ker (B.flip w) :=
    Submodule.span_le.mpr fun u hu' ↦ h u hu' w hw
  exact hker hu

end OrthoSubmodules

section OrthoSubmodulesMap

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]

/-- An isometric linear map preserves orthogonality of submodules. -/
theorem Isometry.isOrthoSubmodules_map {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂}
    (f : B₁ →bᵢ B₂) {U W : Submodule R M₁} (h : B₁.IsOrthoSubmodules U W) :
    B₂.IsOrthoSubmodules (U.map f.toLinearMap) (W.map f.toLinearMap) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  simp only [Isometry.coe_toLinearMap, Isometry.map_app]
  exact h u hu w hw

/-- An isometric equivalence preserves and reflects orthogonality of submodules. -/
theorem IsometryEquiv.isOrthoSubmodules_map_iff {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂}
    (f : B₁.IsometryEquiv B₂) (U W : Submodule R M₁) :
    B₂.IsOrthoSubmodules (U.map f.toLinearMap) (W.map f.toLinearMap) ↔
      B₁.IsOrthoSubmodules U W := by
  refine ⟨fun h u hu w hw ↦ ?_, fun h ↦ ?_⟩
  · simpa using h (f u) (Submodule.mem_map_of_mem hu) (f w) (Submodule.mem_map_of_mem hw)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    simpa using h u hu w hw

end OrthoSubmodulesMap

/-! ### Part 2: Orthogonal Direct-Sum Decompositions -/

section OrthogonalDirectSum

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An indexed family `U : ι → Submodule R M` is an *orthogonal direct-sum decomposition* of
`(M, B)` if `M` is the internal direct sum of `U` and `U i` and `U j` are `B`-orthogonal
whenever `i ≠ j`. -/
@[expose] def IsOrthogonalDirectSum (B : BilinForm R M) {ι : Type*} [DecidableEq ι]
    (U : ι → Submodule R M) : Prop :=
  DirectSum.IsInternal U ∧ Pairwise (fun i j ↦ B.IsOrthoSubmodules (U i) (U j))

/-- Definitional equality unfolding `LinearMap.BilinForm.IsOrthogonalDirectSum`. -/
theorem isOrthogonalDirectSum_def (B : BilinForm R M) {ι : Type*} [DecidableEq ι]
    (U : ι → Submodule R M) :
    B.IsOrthogonalDirectSum U =
      (DirectSum.IsInternal U ∧ Pairwise (fun i j ↦ B.IsOrthoSubmodules (U i) (U j))) :=
  rfl

/-- Characterization of `LinearMap.BilinForm.IsOrthogonalDirectSum` via `DirectSum.IsInternal`
and pairwise submodule orthogonality. -/
@[simp, grind =]
theorem isOrthogonalDirectSum_iff (B : BilinForm R M) {ι : Type*} [DecidableEq ι]
    (U : ι → Submodule R M) :
    B.IsOrthogonalDirectSum U ↔
      DirectSum.IsInternal U ∧ Pairwise (fun i j ↦ B.IsOrthoSubmodules (U i) (U j)) :=
  Iff.rfl

private theorem isInternal_map_of_linearEquiv {ι : Type*} [DecidableEq ι]
    {U : ι → Submodule R M} (hU : DirectSum.IsInternal U) (e : M ≃ₗ[R] M) :
    DirectSum.IsInternal (fun i ↦ (U i).map e.toLinearMap) := by
  let u : ∀ i, U i ≃ₗ[R] (U i).map e.toLinearMap := fun i ↦ e.submoduleMap (U i)
  let E : (⨁ i, U i) ≃ₗ[R] ⨁ i, (U i).map e.toLinearMap := DirectSum.congrLinearEquiv u
  have hcomp :
      ∀ z, DirectSum.coeLinearMap (fun i ↦ (U i).map e.toLinearMap) (E z) =
        e (DirectSum.coeLinearMap U z) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      have hof : E (DirectSum.of (fun i ↦ U i) i x) =
          DirectSum.of (fun i ↦ (U i).map e.toLinearMap) i (u i x) :=
        DirectSum.map_of (fun i ↦ (u i).toAddEquiv.toAddMonoidHom) i x
      rw [hof, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
      rfl
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  exact (Function.Bijective.of_comp_iff
    (DirectSum.coeLinearMap (fun i ↦ (U i).map e.toLinearMap)) E.bijective).mp
    (by rw [show (DirectSum.coeLinearMap (fun i ↦ (U i).map e.toLinearMap) ∘ E) =
      (e ∘ DirectSum.coeLinearMap U) from funext hcomp]; exact e.bijective.comp hU)

/-- A self-isometry of `(M, B)` maps an orthogonal direct-sum decomposition to an orthogonal
direct-sum decomposition. -/
theorem IsOrthogonalDirectSum.map {B : BilinForm R M} {ι : Type*} [DecidableEq ι]
    {U : ι → Submodule R M} (hU : B.IsOrthogonalDirectSum U) (φ : B.IsometryEquiv B) :
    B.IsOrthogonalDirectSum (fun i ↦ (U i).map φ.toLinearMap) := by
  refine ⟨isInternal_map_of_linearEquiv hU.1 φ.toLinearEquiv, fun i j hij ↦ ?_⟩
  exact (φ.isOrthoSubmodules_map_iff (U i) (U j)).mpr (hU.2 hij)

end OrthogonalDirectSum

section OrthogonalDirectSumRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A two-term family `fun b : Bool ↦ cond b U₁ U₂` over a commutative ring is an orthogonal
direct-sum decomposition if and only if `U₁` and `U₂` are complementary submodules and mutually
`B`-orthogonal in both orders. -/
theorem isOrthogonalDirectSum_cond_iff (B : BilinForm R M) (U₁ U₂ : Submodule R M) :
    B.IsOrthogonalDirectSum (fun b : Bool ↦ cond b U₁ U₂) ↔
      IsCompl U₁ U₂ ∧ B.IsOrthoSubmodules U₁ U₂ ∧ B.IsOrthoSubmodules U₂ U₁ := by
  rw [isOrthogonalDirectSum_iff,
    DirectSum.isInternal_submodule_iff_isCompl _ (by decide : true ≠ false)
      (by ext b; cases b <;> simp)]
  dsimp only [cond]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨h (i := true) (j := false) (by decide), h (i := false) (j := true) (by decide)⟩, ?_⟩
  rintro ⟨h12, h21⟩ (_ | _) (_ | _) hij
  · exact absurd rfl hij
  · exact h21
  · exact h12
  · exact absurd rfl hij

end OrthogonalDirectSumRing

/-! ### Part 3: Basis-Partition Decompositions -/

section BasisPartition

/-- Partitioning a basis `b : Basis I R M` along any index map `p : I → Q` (with no finiteness
assumption on `I` or `Q`) yields an internal direct-sum decomposition of `M` into the spans of
the fiber subfamilies `b '' {i | p i = q}`. -/
theorem isInternal_span_partition {R M I Q : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DecidableEq Q] (b : Basis I R M) (p : I → Q) :
    DirectSum.IsInternal (fun q : Q ↦ Submodule.span R (b '' {i | p i = q})) := by
  let U : Q → Submodule R M := fun q ↦ Submodule.span R (b '' {i | p i = q})
  let v : I → ⨁ q : Q, U q := fun i ↦
    DirectSum.lof R Q (fun q ↦ U q) (p i) ⟨b i, Submodule.subset_span ⟨i, rfl, rfl⟩⟩
  let ψ : M →ₗ[R] ⨁ q : Q, U q := (Finsupp.linearCombination R v).comp b.repr.toLinearMap
  have hψb : ∀ i : I, ψ (b i) = v i := fun i ↦ by
    simp [ψ]
  have hleft : DirectSum.coeLinearMap U ∘ₗ ψ = LinearMap.id := by
    refine b.ext fun i ↦ ?_
    rw [LinearMap.comp_apply, hψb, LinearMap.id_apply]
    exact DirectSum.coeLinearMap_lof U (p i) _
  have hright : ψ ∘ₗ DirectSum.coeLinearMap U = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun q ↦ ?_
    have hcomp :
        (ψ ∘ₗ DirectSum.coeLinearMap U) ∘ₗ DirectSum.lof R Q (fun q ↦ U q) q =
          ψ ∘ₗ (U q).subtype := by
      ext ⟨x, hx⟩
      simp
    rw [hcomp, LinearMap.id_comp]
    refine (Submodule.linearMap_eq_iff_of_eq_span
      (ψ ∘ₗ (U q).subtype) (DirectSum.lof R Q (fun q ↦ U q) q) rfl).mpr ?_
    rintro ⟨_, ⟨i, hi, rfl⟩⟩
    change p i = q at hi
    subst hi
    exact hψb i
  refine ⟨fun y₁ y₂ hy ↦ ?_, fun x ↦ ⟨ψ x, DFunLike.congr_fun hleft x⟩⟩
  calc
    y₁ = ψ (DirectSum.coeAddMonoidHom U y₁) := (DFunLike.congr_fun hright y₁).symm
    _ = ψ (DirectSum.coeAddMonoidHom U y₂) := congrArg ψ hy
    _ = y₂ := DFunLike.congr_fun hright y₂

/-- Partitioning a basis `b : Basis I R M` along `p : I → Q` whose distinct fibers are
`B`-orthogonal yields an orthogonal direct-sum decomposition of `(M, B)` over arbitrary index
types `I` and `Q`. -/
theorem isOrthogonalDirectSum_span_partition {R M I Q : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [DecidableEq Q] (B : BilinForm R M) (b : Basis I R M) (p : I → Q)
    (hortho : ∀ ⦃i j : I⦄, p i ≠ p j → B (b i) (b j) = 0) :
    B.IsOrthogonalDirectSum (fun q : Q ↦ Submodule.span R (b '' {i | p i = q})) := by
  refine ⟨isInternal_span_partition b p, fun q₁ q₂ hq ↦ ?_⟩
  dsimp only
  rw [isOrthoSubmodules_span_iff]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  change p i = q₁ at hi
  change p j = q₂ at hj
  exact hortho (by rw [hi, hj]; exact hq)

end BasisPartition

/-! ### Part 4: Component Projections and Invariant Endomorphism Splittings -/

section ComponentSplitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [DecidableEq ι]

/-- Canonical `R`-linear projection `M →ₗ[R] M` onto the `i`-th summand `U i` of an internal
direct-sum decomposition `hU : DirectSum.IsInternal U`. -/
@[expose] noncomputable def componentProj {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (i : ι) : M →ₗ[R] M :=
  (U i).subtype ∘ₗ
    DirectSum.component R ι (fun j ↦ U j) i ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU).symm.toLinearMap

/-- Definitional specification of `LinearMap.BilinForm.componentProj`. -/
theorem componentProj_def {U : ι → Submodule R M} (hU : DirectSum.IsInternal U) (i : ι) :
    componentProj hU i =
      (U i).subtype ∘ₗ
        DirectSum.component R ι (fun j ↦ U j) i ∘ₗ
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU).symm.toLinearMap :=
  rfl

/-- Pointwise evaluation formula for `LinearMap.BilinForm.componentProj`. -/
theorem componentProj_apply {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (i : ι) (x : M) :
    componentProj hU i x =
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU).symm x i : M) :=
  rfl

/-- Every value `componentProj hU i x` lies in the `i`-th summand `U i`. -/
theorem componentProj_mem {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (i : ι) (x : M) :
    componentProj hU i x ∈ U i :=
  Subtype.coe_prop _

/-- `componentProj hU i` fixes every element of `U i`. -/
@[simp]
theorem componentProj_apply_of_mem {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    {i : ι} {x : M} (hx : x ∈ U i) :
    componentProj hU i x = x := by
  rw [componentProj_apply, hU.ofBijective_coeLinearMap_of_mem hx]

/-- `componentProj hU i` vanishes on every summand `U j` with `j ≠ i`. -/
theorem componentProj_apply_of_mem_ne {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    {i j : ι} (hji : j ≠ i) {x : M} (hx : x ∈ U j) :
    componentProj hU i x = 0 := by
  rw [componentProj_apply, hU.ofBijective_coeLinearMap_of_mem_ne hji hx, ZeroMemClass.coe_zero]

/-- `componentProj hU i` vanishes on the supremum `⨆ (j) (_ : j ≠ i), U j` of all complementary
summands. -/
theorem componentProj_apply_of_mem_iSup_ne {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    {i : ι} {x : M} (hx : x ∈ (⨆ (j) (_ : j ≠ i), U j)) :
    componentProj hU i x = 0 := by
  have hle : (⨆ (j) (_ : j ≠ i), U j) ≤ LinearMap.ker (componentProj hU i) :=
    iSup₂_le fun j hji _ hy ↦ componentProj_apply_of_mem_ne hU hji hy
  exact hle hx

/-- For every `x : M`, the family `i ↦ componentProj hU i x` has finite support. -/
theorem hasFiniteSupport_componentProj {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (x : M) :
    Function.HasFiniteSupport (fun i ↦ componentProj hU i x) := by
  simpa [componentProj_apply] using
    DirectSum.hasFiniteSupport U ((LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU).symm x)

/-- Pointwise finite-sum reconstruction `(∑ᶠ i, componentProj hU i x) = x` over an arbitrary
index type `ι`. -/
@[simp]
theorem finsum_componentProj_apply {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (x : M) :
    (∑ᶠ i, componentProj hU i x) = x := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU
  let y : ⨁ i, U i := e.symm x
  have hsub : Function.support (fun i ↦ componentProj hU i x) ⊆ (y.support : Set ι) := by
    intro i hi
    rw [Function.mem_support, componentProj_apply] at hi
    rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
    exact fun hy0 ↦ hi (congrArg Subtype.val hy0)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hsum :
      (∑ i ∈ y.support, componentProj hU i x) =
        DirectSum.coeAddMonoidHom U (∑ i ∈ y.support, DirectSum.of (fun i ↦ U i) i (y i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [DirectSum.coeAddMonoidHom_of]
    rfl
  rw [hsum, DirectSum.sum_support_of]
  exact e.apply_symm_apply x

/-- The `i`-th component endomorphism `f ∘ₗ componentProj hU i` associated with an endomorphism
`f : M →ₗ[R] M` and an internal direct-sum decomposition `hU : DirectSum.IsInternal U`. -/
@[expose] noncomputable def componentEnd {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) (i : ι) : M →ₗ[R] M :=
  f ∘ₗ componentProj hU i

/-- Definitional specification of `LinearMap.BilinForm.componentEnd`. -/
theorem componentEnd_def {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) (i : ι) :
    componentEnd hU f i = f ∘ₗ componentProj hU i :=
  rfl

/-- Pointwise evaluation formula for `LinearMap.BilinForm.componentEnd`. -/
theorem componentEnd_apply {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) (i : ι) (x : M) :
    componentEnd hU f i x = f (componentProj hU i x) :=
  rfl

/-- On elements of `U i`, `componentEnd hU f i` agrees with `f`. -/
@[simp]
theorem componentEnd_apply_of_mem {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) {i : ι} {x : M} (hx : x ∈ U i) :
    componentEnd hU f i x = f x := by
  rw [componentEnd_apply, componentProj_apply_of_mem hU hx]

/-- If `U i` is `f`-invariant, then `componentEnd hU f i` maps every `x : M` into `U i`. -/
theorem componentEnd_mem_of_invariant {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) {i : ι} (hf : ∀ x ∈ U i, f x ∈ U i) (x : M) :
    componentEnd hU f i x ∈ U i :=
  hf _ (componentProj_mem hU i x)

/-- On elements of `U j` with `j ≠ i`, `componentEnd hU f i` vanishes. -/
theorem componentEnd_apply_of_mem_ne {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) {i j : ι} (hji : j ≠ i) {x : M} (hx : x ∈ U j) :
    componentEnd hU f i x = 0 := by
  rw [componentEnd_apply, componentProj_apply_of_mem_ne hU hji hx, map_zero]

/-- On elements of `⨆ (j) (_ : j ≠ i), U j`, `componentEnd hU f i` vanishes. -/
theorem componentEnd_apply_of_mem_iSup_ne {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) {i : ι} {x : M} (hx : x ∈ (⨆ (j) (_ : j ≠ i), U j)) :
    componentEnd hU f i x = 0 := by
  rw [componentEnd_apply, componentProj_apply_of_mem_iSup_ne hU hx, map_zero]

/-- For every `x : M`, the family `i ↦ componentEnd hU f i x` has finite support. -/
theorem hasFiniteSupport_componentEnd {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) (x : M) :
    Function.HasFiniteSupport (fun i ↦ componentEnd hU f i x) :=
  (hasFiniteSupport_componentProj hU x).subset
    (Function.support_comp_subset (map_zero f) (fun i ↦ componentProj hU i x))

/-- Pointwise finite-sum decomposition `(∑ᶠ i, componentEnd hU f i x) = f x` over an arbitrary
index type `ι`. -/
@[simp]
theorem finsum_componentEnd_apply {U : ι → Submodule R M} (hU : DirectSum.IsInternal U)
    (f : M →ₗ[R] M) (x : M) :
    (∑ᶠ i, componentEnd hU f i x) = f x := by
  calc
    (∑ᶠ i, componentEnd hU f i x)
        = ∑ᶠ i, f.toAddMonoidHom (componentProj hU i x) := rfl
    _ = f.toAddMonoidHom (∑ᶠ i, componentProj hU i x) :=
        (map_finsum f.toAddMonoidHom (hasFiniteSupport_componentProj hU x)).symm
    _ = f x := by rw [finsum_componentProj_apply]; rfl

/-- Over a finite index type `[Fintype ι]`, `f` equals the finite sum of its component
endomorphisms `componentEnd hU f i`. -/
@[simp]
theorem sum_componentEnd_of_fintype [Fintype ι] {U : ι → Submodule R M}
    (hU : DirectSum.IsInternal U) (f : M →ₗ[R] M) :
    (∑ i, componentEnd hU f i) = f := by
  ext x
  rw [LinearMap.sum_apply, ← finsum_eq_sum_of_fintype, finsum_componentEnd_apply]

end ComponentSplitting

/-! ### Part 5: Equivalence of Orthogonal Direct-Sum Decompositions -/

section EquivalentDecompositions

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two indexed submodule decompositions `U : ι → Submodule R M` and `U' : κ → Submodule R M` of
`(M, B)` are *equivalent* (`B.AreEquivalentDecompositions U U'`) if there exist a self-isometry
`φ : B.IsometryEquiv B` and an index bijection `σ : ι ≃ κ` such that
`(U i).map φ.toLinearMap = U' (σ i)` for every `i : ι`. -/
@[expose] def AreEquivalentDecompositions (B : BilinForm R M) {ι κ : Type*}
    (U : ι → Submodule R M) (U' : κ → Submodule R M) : Prop :=
  ∃ (φ : B.IsometryEquiv B) (σ : ι ≃ κ), ∀ i : ι, (U i).map φ.toLinearMap = U' (σ i)

/-- Definitional equality unfolding `LinearMap.BilinForm.AreEquivalentDecompositions`. -/
theorem areEquivalentDecompositions_def (B : BilinForm R M) {ι κ : Type*}
    (U : ι → Submodule R M) (U' : κ → Submodule R M) :
    B.AreEquivalentDecompositions U U' =
      ∃ (φ : B.IsometryEquiv B) (σ : ι ≃ κ), ∀ i : ι, (U i).map φ.toLinearMap = U' (σ i) :=
  rfl

/-- Characterization of `LinearMap.BilinForm.AreEquivalentDecompositions`. -/
@[simp, grind =]
theorem areEquivalentDecompositions_iff (B : BilinForm R M) {ι κ : Type*}
    (U : ι → Submodule R M) (U' : κ → Submodule R M) :
    B.AreEquivalentDecompositions U U' ↔
      ∃ (φ : B.IsometryEquiv B) (σ : ι ≃ κ), ∀ i : ι, (U i).map φ.toLinearMap = U' (σ i) :=
  Iff.rfl

/-- Equivalence of decompositions is reflexive. -/
@[refl]
theorem areEquivalentDecompositions_refl (B : BilinForm R M) {ι : Type*}
    (U : ι → Submodule R M) :
    B.AreEquivalentDecompositions U U :=
  ⟨IsometryEquiv.refl B, Equiv.refl ι, fun i ↦ Submodule.map_id (U i)⟩

/-- Equivalence of decompositions is symmetric. -/
@[symm]
theorem areEquivalentDecompositions_symm {B : BilinForm R M} {ι κ : Type*}
    {U : ι → Submodule R M} {U' : κ → Submodule R M}
    (h : B.AreEquivalentDecompositions U U') :
    B.AreEquivalentDecompositions U' U := by
  rcases h with ⟨φ, σ, hφ⟩
  refine ⟨φ.symm, σ.symm, fun k ↦ ?_⟩
  have hk : U' k = (U (σ.symm k)).map φ.toLinearMap := by
    rw [hφ (σ.symm k), σ.apply_symm_apply]
  rw [hk, ← Submodule.map_comp]
  have hid : φ.symm.toLinearMap.comp φ.toLinearMap = LinearMap.id := by
    ext x
    exact φ.symm_apply_apply x
  rw [hid, Submodule.map_id]

/-- Equivalence of decompositions is transitive. -/
@[trans]
theorem areEquivalentDecompositions_trans {B : BilinForm R M} {ι κ μ : Type*}
    {U : ι → Submodule R M} {U' : κ → Submodule R M} {U'' : μ → Submodule R M}
    (h₁ : B.AreEquivalentDecompositions U U') (h₂ : B.AreEquivalentDecompositions U' U'') :
    B.AreEquivalentDecompositions U U'' := by
  rcases h₁ with ⟨φ₁, σ₁, hφ₁⟩
  rcases h₂ with ⟨φ₂, σ₂, hφ₂⟩
  refine ⟨φ₁.trans φ₂, σ₁.trans σ₂, fun i ↦ ?_⟩
  have hcomp : (φ₁.trans φ₂).toLinearMap = φ₂.toLinearMap.comp φ₁.toLinearMap := rfl
  rw [hcomp, Submodule.map_comp, hφ₁ i, hφ₂ (σ₁ i), Equiv.trans_apply]

/-- Equivalence of decompositions preserves `IsOrthogonalDirectSum` across arbitrary index
equivalences. -/
theorem IsOrthogonalDirectSum.of_areEquivalentDecompositions {B : BilinForm R M}
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {U : ι → Submodule R M} {U' : κ → Submodule R M}
    (hU : B.IsOrthogonalDirectSum U) (heq : B.AreEquivalentDecompositions U U') :
    B.IsOrthogonalDirectSum U' := by
  rcases heq with ⟨φ, σ, hφ⟩
  have hmap := hU.map φ
  let V : ι → Submodule R M := fun i ↦ (U i).map φ.toLinearMap
  have hU'_eq : ∀ k, U' k = V (σ.symm k) := fun k ↦
    ((hφ (σ.symm k)).trans (congrArg U' (σ.apply_symm_apply k))).symm
  refine ⟨?_, fun k₁ k₂ hk ↦ ?_⟩
  · let u : ∀ k, V (σ.symm k) ≃ₗ[R] U' k :=
      fun k ↦ LinearEquiv.ofEq (V (σ.symm k)) (U' k) (hU'_eq k).symm
    let eIdx : (⨁ i, V i) ≃+ ⨁ k, V (σ.symm k) := DirectSum.equivCongrLeft σ
    let E : (⨁ i, V i) ≃+ ⨁ k, U' k :=
      eIdx.trans (DirectSum.congrAddEquiv fun k ↦ (u k).toAddEquiv)
    have hcomp :
        (DirectSum.coeAddMonoidHom U').comp E.toAddMonoidHom = DirectSum.coeAddMonoidHom V := by
      refine DirectSum.addHom_ext fun i ⟨x, hx⟩ ↦ ?_
      have hrec : ∀ {i₁ i₂ : ι} (_ : i₁ = i₂) (z₁ : V i₁) (z₂ : V i₂),
          (z₁ : M) = z₂ → DirectSum.of (fun i ↦ V i) i₁ z₁ = DirectSum.of (fun i ↦ V i) i₂ z₂ := by
        rintro i₁ _ rfl z₁ z₂ hz
        rw [Subtype.ext hz]
      have hi : i = σ.symm (σ i) := (σ.symm_apply_apply i).symm
      let y : V (σ.symm (σ i)) := ⟨x, hi ▸ hx⟩
      have hof : DirectSum.of (fun i ↦ V i) i ⟨x, hx⟩ =
          DirectSum.of (fun i ↦ V i) (σ.symm (σ i)) y :=
        hrec hi ⟨x, hx⟩ y rfl
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hof]
      dsimp only [E, eIdx, AddEquiv.trans_apply]
      rw [DirectSum.equivCongrLeft_of]
      have hcongr :
          DirectSum.congrAddEquiv (fun k ↦ (u k).toAddEquiv)
            (DirectSum.of (fun k ↦ V (σ.symm k)) (σ i) y) =
          DirectSum.of (fun k ↦ U' k) (σ i) (u (σ i) y) :=
        DirectSum.map_of (fun k ↦ (u k).toAddEquiv.toAddMonoidHom) (σ i) y
      rw [hcongr, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    exact (Function.Bijective.of_comp_iff (DirectSum.coeAddMonoidHom U') E.bijective).mp
      (by
        rw [show (DirectSum.coeAddMonoidHom U' ∘ E) = DirectSum.coeAddMonoidHom V from
          funext (DFunLike.congr_fun hcomp)]
        exact hmap.1)
  · dsimp only
    rw [hU'_eq k₁, hU'_eq k₂]
    exact hmap.2 (fun h ↦ hk (σ.symm.injective h))

end EquivalentDecompositions

/-! ### Part 6: Concrete Asymmetric Bilinear Form Witnesses on `Fin 3 → ℝ` -/

section AsymmetricWitnesses

/-- Concrete asymmetric real bilinear form on `Fin 3 → ℝ` given by
`B₀ x y = x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + x 1 * y 1 + x 2 * y 2`. -/
@[expose] def asymFinThreeBilin : BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y : Fin 3 → ℝ ↦ x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + x 1 * y 1 + x 2 * y 2)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional specification of `LinearMap.BilinForm.asymFinThreeBilin`. -/
theorem asymFinThreeBilin_def :
    asymFinThreeBilin =
      LinearMap.mk₂ ℝ
        (fun x y : Fin 3 → ℝ ↦ x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + x 1 * y 1 + x 2 * y 2)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Evaluation formula for `LinearMap.BilinForm.asymFinThreeBilin`. -/
@[simp, grind =]
theorem asymFinThreeBilin_apply (x y : Fin 3 → ℝ) :
    asymFinThreeBilin x y = x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + x 1 * y 1 + x 2 * y 2 :=
  rfl

private def asymFinThreeRot : asymFinThreeBilin.IsometryEquiv asymFinThreeBilin where
  toFun x := ![-x 1, x 0, x 2]
  invFun y := ![y 1, -y 0, y 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  map_app' _ _ := by simp [asymFinThreeBilin_apply]; ring

@[simp]
private theorem asymFinThreeRot_apply (x : Fin 3 → ℝ) :
    asymFinThreeRot x = ![-x 1, x 0, x 2] :=
  rfl

private def boolSwapEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

@[simp]
private theorem boolSwapEquiv_apply (q : Bool) : boolSwapEquiv q = !q :=
  rfl

private theorem basisFun_three_ne_bot (q : Bool) (i : Fin 3)
    (hi : decide (i.val < 2) = q) :
    Submodule.span ℝ (Pi.basisFun ℝ (Fin 3) '' {j | decide (j.val < 2) = q}) ≠ ⊥ := by
  intro hbot
  have hmem : Pi.basisFun ℝ (Fin 3) i ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) :=
    hbot ▸ Submodule.subset_span ⟨i, hi, rfl⟩
  rw [Submodule.mem_bot] at hmem
  exact (Pi.basisFun ℝ (Fin 3)).ne_zero i hmem

/-- Positive witness on `Fin 3 → ℝ` with the asymmetric, non-reflexive bilinear form
`asymFinThreeBilin`:
1. `asymFinThreeBilin` is neither symmetric nor reflexive;
2. partitioning `Pi.basisFun ℝ (Fin 3)` via `i ↦ decide (i.1 < 2)` produces a nontrivial `(2, 1)`
   orthogonal direct-sum decomposition `V : Bool → Submodule ℝ (Fin 3 → ℝ)` with `V true ≠ ⊥`
   and `V false ≠ ⊥`;
3. the planar rotation `(x 0, x 1, x 2) ↦ (-x 1, x 0, x 2)` is a self-isometry leaving both
   `V true` and `V false` invariant, splitting into two nonzero invariant component endomorphisms
   summing to `φ.toLinearMap`, and witnessing `AreEquivalentDecompositions V (fun b ↦ V (!b))`. -/
theorem asymFinThree_positive_witness :
    let b := Pi.basisFun ℝ (Fin 3)
    let p : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
    let V : Bool → Submodule ℝ (Fin 3 → ℝ) :=
      fun q ↦ Submodule.span ℝ (b '' {i | p i = q})
    ¬ asymFinThreeBilin.IsSymm ∧
      ¬ asymFinThreeBilin.IsRefl ∧
      V true ≠ ⊥ ∧
      V false ≠ ⊥ ∧
      ∃ (hV : asymFinThreeBilin.IsOrthogonalDirectSum V)
        (φ : asymFinThreeBilin.IsometryEquiv asymFinThreeBilin),
        (∀ q, ∀ x ∈ V q, φ x ∈ V q) ∧
        componentEnd hV.1 φ.toLinearMap true ≠ 0 ∧
        componentEnd hV.1 φ.toLinearMap false ≠ 0 ∧
        componentEnd hV.1 φ.toLinearMap true + componentEnd hV.1 φ.toLinearMap false =
          φ.toLinearMap ∧
        asymFinThreeBilin.AreEquivalentDecompositions V (fun q ↦ V (!q)) := by
  intro b p V
  have hnot_symm : ¬ asymFinThreeBilin.IsSymm := fun h ↦ by
    have h01 := h.eq ![1, 0, 0] ![0, 1, 0]
    norm_num at h01
  have hnot_refl : ¬ asymFinThreeBilin.IsRefl := fun h ↦ by
    have hvu := h ![1, 0, 0] ![1, -1, 0] (by norm_num)
    norm_num at hvu
  have hb0 : b 0 ∈ V true := Submodule.subset_span ⟨0, rfl, rfl⟩
  have hb1 : b 1 ∈ V true := Submodule.subset_span ⟨1, rfl, rfl⟩
  have hb2 : b 2 ∈ V false := Submodule.subset_span ⟨2, rfl, rfl⟩
  have hV : asymFinThreeBilin.IsOrthogonalDirectSum V := by
    refine isOrthogonalDirectSum_span_partition asymFinThreeBilin b p fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [b, p]
  have hrot_basis : ∀ i : Fin 3, asymFinThreeRot (b i) ∈ V (p i) := fun i ↦ by
    fin_cases i
    · change asymFinThreeRot (b 0) ∈ V true
      rw [show asymFinThreeRot (b 0) = b 1 by ext j; fin_cases j <;> simp [b]]; exact hb1
    · change asymFinThreeRot (b 1) ∈ V true
      rw [show asymFinThreeRot (b 1) = -b 0 by ext j; fin_cases j <;> simp [b]]
      exact Submodule.neg_mem _ hb0
    · change asymFinThreeRot (b 2) ∈ V false
      rw [show asymFinThreeRot (b 2) = b 2 by ext j; fin_cases j <;> simp [b]]; exact hb2
  have hrot_mem_V : ∀ q, ∀ x ∈ V q, asymFinThreeRot x ∈ V q := by
    intro q x hx
    induction hx using Submodule.span_induction with
    | mem _ hz => rcases hz with ⟨i, hi, rfl⟩; change p i = q at hi; subst hi; exact hrot_basis i
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  have hcomp_true_ne : componentEnd hV.1 asymFinThreeRot.toLinearMap true ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (DFunLike.congr_fun h0 (b 0)) 1
    rw [componentEnd_apply_of_mem hV.1 _ hb0] at h1
    simp [b] at h1
  have hcomp_false_ne : componentEnd hV.1 asymFinThreeRot.toLinearMap false ≠ 0 := fun h0 ↦ by
    have h2 := congrFun (DFunLike.congr_fun h0 (b 2)) 2
    rw [componentEnd_apply_of_mem hV.1 _ hb2] at h2
    simp [b] at h2
  have hsum :
      componentEnd hV.1 asymFinThreeRot.toLinearMap true +
        componentEnd hV.1 asymFinThreeRot.toLinearMap false = asymFinThreeRot.toLinearMap := by
    simpa [Fintype.sum_bool] using sum_componentEnd_of_fintype hV.1 asymFinThreeRot.toLinearMap
  have hequiv : asymFinThreeBilin.AreEquivalentDecompositions V (fun q ↦ V (!q)) := by
    refine ⟨asymFinThreeRot, boolSwapEquiv, fun q ↦ ?_⟩
    simp only [boolSwapEquiv_apply, Bool.not_not]
    refine le_antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ hrot_mem_V q x hx) fun x hx ↦ ?_
    exact ⟨asymFinThreeRot (asymFinThreeRot (asymFinThreeRot x)),
      hrot_mem_V q _ (hrot_mem_V q _ (hrot_mem_V q x hx)),
      by ext j; fin_cases j <;> simp⟩
  exact ⟨hnot_symm, hnot_refl, basisFun_three_ne_bot true 0 rfl, basisFun_three_ne_bot false 2 rfl,
    hV, asymFinThreeRot, hrot_mem_V, hcomp_true_ne, hcomp_false_ne, hsum, hequiv⟩

/-- Negative and sharpness witnesses on `Fin 3 → ℝ` with `asymFinThreeBilin`:
1. chirality of `IsOrthoSubmodules`: `U₁ = span {![1, 0, 0]}` is `asymFinThreeBilin`-orthogonal
   to `U₂ = span {![1, -1, 0]}`, yet `U₂` is not `asymFinThreeBilin`-orthogonal to `U₁`;
2. failure of one-sided orthogonality in `IsOrthogonalDirectSum`: `U₁` and
   `W = span {![1, -1, 0], ![0, 0, 1]}` satisfy `IsCompl U₁ W` and
   `asymFinThreeBilin.IsOrthoSubmodules U₁ W`, yet `fun b : Bool ↦ cond b U₁ W` is not an
   orthogonal direct sum;
3. non-equivalence of decompositions with different summand structure: the `(2, 1)` basis
   partition `V` and the `(3, 0)` decomposition `fun b : Bool ↦ cond b ⊤ ⊥` are both orthogonal
   direct sums of `asymFinThreeBilin`, yet
   `¬ asymFinThreeBilin.AreEquivalentDecompositions V W'`. -/
theorem asymFinThree_negative_witnesses :
    let u₁ : Fin 3 → ℝ := ![1, 0, 0]
    let u₂ : Fin 3 → ℝ := ![1, -1, 0]
    let u₃ : Fin 3 → ℝ := ![0, 0, 1]
    let U₁ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {u₁}
    let U₂ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {u₂}
    let W : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {u₂, u₃}
    let V : Bool → Submodule ℝ (Fin 3 → ℝ) :=
      fun q ↦ Submodule.span ℝ (Pi.basisFun ℝ (Fin 3) '' {i | decide (i.val < 2) = q})
    let W' : Bool → Submodule ℝ (Fin 3 → ℝ) := fun b ↦ cond b ⊤ ⊥
    asymFinThreeBilin.IsOrthoSubmodules U₁ U₂ ∧
      ¬ asymFinThreeBilin.IsOrthoSubmodules U₂ U₁ ∧
      IsCompl U₁ W ∧
      asymFinThreeBilin.IsOrthoSubmodules U₁ W ∧
      ¬ asymFinThreeBilin.IsOrthogonalDirectSum (fun b : Bool ↦ cond b U₁ W) ∧
      asymFinThreeBilin.IsOrthogonalDirectSum W' ∧
      ¬ asymFinThreeBilin.AreEquivalentDecompositions V W' := by
  intro u₁ u₂ u₃ U₁ U₂ W V W'
  have hU₁U₂ : asymFinThreeBilin.IsOrthoSubmodules U₁ U₂ := by
    rw [isOrthoSubmodules_span_iff]; rintro x rfl y rfl; norm_num [u₁, u₂]
  have hnot_U₂U₁ : ¬ asymFinThreeBilin.IsOrthoSubmodules U₂ U₁ := fun h ↦ by
    have hvu := h u₂ (Submodule.subset_span rfl) u₁ (Submodule.subset_span rfl)
    norm_num [u₁, u₂] at hvu
  have hU₁W_ortho : asymFinThreeBilin.IsOrthoSubmodules U₁ W := by
    rw [isOrthoSubmodules_span_iff]; rintro x rfl y (rfl | rfl) <;> norm_num [u₁, u₂, u₃]
  have hnot_WU₁ : ¬ asymFinThreeBilin.IsOrthoSubmodules W U₁ := fun h ↦ by
    have hwu := h u₂ (Submodule.subset_span (Set.mem_insert u₂ {u₃})) u₁ (Submodule.subset_span rfl)
    norm_num [u₁, u₂] at hwu
  have hcompl : IsCompl U₁ W := by
    refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hxW ↦ ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      have hW_eq : W = Submodule.span ℝ {u₂} ⊔ Submodule.span ℝ {u₃} := by
        rw [← Submodule.span_union, Set.singleton_union]
      rw [hW_eq, Submodule.mem_sup] at hxW
      obtain ⟨y, hy, z, hz, hyz⟩ := hxW
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have h0 := congrFun hyz 0; have h1 := congrFun hyz 1
      simp [u₁, u₂, u₃] at h0 h1
      have ha : a = 0 := by linarith
      simp [ha]
    · have hx_eq : x = (x 0 + x 1) • u₁ + ((-x 1) • u₂ + x 2 • u₃) := by
        ext i; fin_cases i <;> simp [u₁, u₂, u₃]
      rw [hx_eq]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
  have hnot_ods : ¬ asymFinThreeBilin.IsOrthogonalDirectSum (fun b : Bool ↦ cond b U₁ W) := by
    rw [isOrthogonalDirectSum_cond_iff]; rintro ⟨_, _, hWU₁⟩; exact hnot_WU₁ hWU₁
  have hW'_ods : asymFinThreeBilin.IsOrthogonalDirectSum W' := by
    rw [isOrthogonalDirectSum_cond_iff]
    exact ⟨isCompl_top_bot, isOrthoSubmodules_bot_right _ _, isOrthoSubmodules_bot_left _ _⟩
  have hnot_equiv : ¬ asymFinThreeBilin.AreEquivalentDecompositions V W' := by
    rintro ⟨φ, σ, hφ⟩
    have hV_ne : ∀ q : Bool, V q ≠ ⊥
      | false => basisFun_three_ne_bot false 2 rfl
      | true => basisFun_three_ne_bot true 0 rfl
    have hmap_bot : (V (σ.symm false)).map φ.toLinearMap = ⊥ := by
      simpa [W'] using hφ (σ.symm false)
    have hV_bot : V (σ.symm false) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hfx : φ x ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) := hmap_bot ▸ Submodule.mem_map_of_mem hx
      rw [Submodule.mem_bot] at hfx
      exact φ.injective (hfx.trans (map_zero φ).symm)
    exact hV_ne (σ.symm false) hV_bot
  exact ⟨hU₁U₂, hnot_U₂U₁, hcompl, hU₁W_ortho, hnot_ods, hW'_ods, hnot_equiv⟩

end AsymmetricWitnesses

end LinearMap.BilinForm
