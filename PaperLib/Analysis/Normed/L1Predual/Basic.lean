module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Analysis.Normed.L1Predual.LocallyComplemented

import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Foundations of $L_1$-Preduals and Operator Extension Properties

This module defines the fundamental notion of a real $L_1$-predual normed space
(`PaperLib.Analysis.Normed.L1Predual.IsL1Predual`), meaning a real seminormed space whose
continuous dual is linearly isometric to $L_1(\mu)$ for some measure space $(\alpha, \mu)$,
together with the three key Lindenstrauss operator extension predicates:

* `PaperLib.Analysis.Normed.L1Predual.HasCompactOperatorExtension`: $(1 + \varepsilon)$-extension
  of compact operators between Banach spaces with compact extended operators;
* `PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty`:
  $(1 + \varepsilon)$-extension of bounded linear operators from subspaces of dimension at most `3`
  to codimension-`1` finite-dimensional superspaces;
* `PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension`: norm-preserving extension of
  arbitrary bounded linear operators with values in the bidual $X^{**}$.

All results in this module are proved under standard Lean axioms without any megatheorem axioms:
isometric invariance and closure-density equivalence of `IsL1Predual`
(`StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ ↥Y.topologicalClosure`), invariance and bridges among the
extension properties, inheritance of `HasFiniteDimExtensionProperty` by locally complemented
subspaces (even non-closed) and their norm closures, and `[Nontrivial]` positive and negative
examples (`real_isL1Predual` via a single Dirac point mass, and `not_isL1Predual_euclidean_two`
via strict convexity of $\ell_2^2$ versus additivity of the $L_1$-norm on nonnegative functions).

## Main declarations

* `PaperLib.Analysis.Normed.L1Predual.IsL1Predual`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_def`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_linearIsometryEquiv`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_of_linearIsometryEquiv`: definition and
  isometric invariance of $L_1$-preduals.
* `PaperLib.Analysis.Normed.L1Predual.strongDualEquivTopologicalClosure`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_topologicalClosure_iff`: isometric duality
  equivalence between a subspace and its norm closure.
* `PaperLib.Analysis.Normed.L1Predual.HasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.hasCompactOperatorExtension_def`,
  `PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.hasFiniteDimExtensionProperty_def`,
  `PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.hasDoubleDualOperatorExtension_def`: Lindenstrauss extension
  predicates and their bridges (`HasCompactOperatorExtension.hasFiniteDimExtensionProperty`,
  `HasDoubleDualOperatorExtension.hasFiniteDimExtensionProperty_doubleDual`,
  `IsLocallyComplemented.hasFiniteDimExtensionProperty`,
  `hasFiniteDimExtensionProperty_topologicalClosure`).
* `PaperLib.Analysis.Normed.L1Predual.real_isL1Predual`,
  `PaperLib.Analysis.Normed.L1Predual.not_isL1Predual_euclidean_two`: positive and negative
  `[Nontrivial]` examples for `IsL1Predual`.

## Source correspondence

* — `PaperLib.Analysis.Normed.L1Predual.IsL1Predual`,
  `PaperLib.Analysis.Normed.L1Predual.HasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension`.
* — `PaperLib.Analysis.Normed.L1Predual.IsL1Predual`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_def`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_of_linearIsometryEquiv`,
  `PaperLib.Analysis.Normed.L1Predual.strongDualEquivTopologicalClosure`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_topologicalClosure_iff`.
* —
  `PaperLib.Analysis.Normed.L1Predual.HasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension`,
  `HasCompactOperatorExtension.hasFiniteDimExtensionProperty`,
  `HasDoubleDualOperatorExtension.hasFiniteDimExtensionProperty_doubleDual`.
* —
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.hasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.hasFiniteDimExtensionProperty_topologicalClosure`.
* — `PaperLib.Analysis.Normed.L1Predual.real_isL1Predual`,
  `PaperLib.Analysis.Normed.L1Predual.not_isL1Predual_euclidean_two`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  DOI: `10.1090/memo/0048`.
* A. J. Lazar and J. Lindenstrauss, *Banach spaces whose duals are $L_1$ spaces and their
  representing matrices*, Acta Math. **126** (1971), 165–193, DOI: `10.1007/bf02392030`.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer-Verlag, Berlin (1974), DOI: `10.1007/978-3-642-65762-7`.
* Å. Lima, *Intersection properties of balls and subspaces in Banach spaces*, Trans. Amer. Math.
  Soc. **227** (1977), 1–62, DOI: `10.1090/s0002-9947-1977-0430747-4`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer-Verlag, Berlin (1977),
  DOI: `10.1007/978-3-642-66557-8`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Springer, New York (2006),
  DOI: `10.1007/0-387-28142-8`.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal Finset

universe u v

namespace PaperLib.Analysis.Normed.L1Predual

section L1PredualDefinition

/-- A real seminormed space `X : Type u` is an *$L_1$-predual* (Lindenstrauss space) if its
strong dual `StrongDual ℝ X` is linearly isometric to `MeasureTheory.Lp ℝ 1 μ` for some measure
space `(α, μ)`. -/
@[expose] def IsL1Predual (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (α : Type u) (_ : MeasurableSpace α) (μ : Measure α),
    Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] Lp ℝ 1 μ)

/-- Explicit equational unfolding of `IsL1Predual`. -/
lemma isL1Predual_def (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    IsL1Predual X =
      (∃ (α : Type u) (_ : MeasurableSpace α) (μ : Measure α),
        Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] Lp ℝ 1 μ)) :=
  rfl

/-- Being an $L_1$-predual is preserved by linear isometric equivalences. -/
theorem IsL1Predual.of_linearIsometryEquiv {X Y : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y)
    (hX : IsL1Predual X) : IsL1Predual Y := by
  rcases hX with ⟨α, mα, μ, ⟨ψ⟩⟩
  let _ : MeasurableSpace α := mα
  have hnorm : ∀ f : StrongDual ℝ Y, ‖f.comp e.toLinearIsometry.toContinuousLinearMap‖ = ‖f‖ :=
    fun f ↦ by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
        simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, e.norm_map] using f.le_opNorm (e x)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
        have hy := (f.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)
        simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, e.apply_symm_apply, e.symm.norm_map] using hy
  let pre : StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ X :=
    { toFun := fun f ↦ f.comp e.toLinearIsometry.toContinuousLinearMap
      invFun := fun g ↦ g.comp e.symm.toLinearIsometry.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp
      left_inv := fun g ↦ by ext y; simp
      right_inv := fun f ↦ by ext x; simp
      norm_map' := hnorm }
  exact ⟨α, mα, μ, ⟨pre.trans ψ⟩⟩

/-- Linearly isometric real normed spaces simultaneously are or are not $L_1$-preduals. -/
theorem isL1Predual_iff_of_linearIsometryEquiv {X Y : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    IsL1Predual X ↔ IsL1Predual Y :=
  ⟨IsL1Predual.of_linearIsometryEquiv e, IsL1Predual.of_linearIsometryEquiv e.symm⟩

end L1PredualDefinition

section ClosureDuality

variable {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)

private lemma denseRange_inclusionTopologicalClosure :
    DenseRange (Y.subtypeL.codRestrict Y.topologicalClosure
      (fun y ↦ Submodule.le_topologicalClosure Y y.property)).toLinearMap := by
  rw [DenseRange, dense_iff_closure_eq, eq_univ_iff_forall]
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx : (x : X) ∈ closure (Y : Set X) := by
    simpa only [← SetLike.mem_coe, Submodule.topologicalClosure_coe] using x.property
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  refine ⟨(Y.subtypeL.codRestrict Y.topologicalClosure
    (fun z ↦ Submodule.le_topologicalClosure Y z.property)) ⟨y, hy⟩, Set.mem_range_self _, ?_⟩
  exact hxy

/-- Canonical linear isometric equivalence between `StrongDual ℝ Y` and the strong dual of its
norm closure `StrongDual ℝ ↥Y.topologicalClosure`, given by continuous linear extension and
restriction. -/
noncomputable def strongDualEquivTopologicalClosure :
    StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ ↥Y.topologicalClosure where
  toFun f :=
    f.toLinearMap.extendOfNorm (Y.subtypeL.codRestrict Y.topologicalClosure
      (fun y ↦ Submodule.le_topologicalClosure Y y.property)).toLinearMap
  invFun g := g.comp (Y.subtypeL.codRestrict Y.topologicalClosure
    (fun y ↦ Submodule.le_topologicalClosure Y y.property))
  map_add' f₁ f₂ := by
    let j : Y →L[ℝ] ↥Y.topologicalClosure :=
      Y.subtypeL.codRestrict Y.topologicalClosure
          (fun z ↦ Submodule.le_topologicalClosure Y z.property)
    have hd := denseRange_inclusionTopologicalClosure Y
    refine LinearMap.extendOfNorm_unique hd (‖f₁‖ + ‖f₂‖) ?_
      (f₁.toLinearMap.extendOfNorm j.toLinearMap + f₂.toLinearMap.extendOfNorm j.toLinearMap) ?_
    · intro y
      calc ‖(f₁ + f₂) y‖
        _ ≤ ‖f₁ y‖ + ‖f₂ y‖ := norm_add_le _ _
        _ ≤ ‖f₁‖ * ‖y‖ + ‖f₂‖ * ‖y‖ := add_le_add (f₁.le_opNorm y) (f₂.le_opNorm y)
        _ = (‖f₁‖ + ‖f₂‖) * ‖j y‖ := by
          rw [add_mul]
          rfl
    · ext y
      have h1 := LinearMap.extendOfNorm_eq hd ⟨‖f₁‖, fun z ↦ f₁.le_opNorm z⟩ y
      have h2 := LinearMap.extendOfNorm_eq hd ⟨‖f₂‖, fun z ↦ f₂.le_opNorm z⟩ y
      change (f₁.toLinearMap.extendOfNorm j.toLinearMap +
          f₂.toLinearMap.extendOfNorm j.toLinearMap) (j y) = f₁ y + f₂ y
      rw [add_apply]
      exact congrArg₂ (· + ·) h1 h2
  map_smul' c f := by
    let j : Y →L[ℝ] ↥Y.topologicalClosure :=
      Y.subtypeL.codRestrict Y.topologicalClosure
          (fun z ↦ Submodule.le_topologicalClosure Y z.property)
    have hd := denseRange_inclusionTopologicalClosure Y
    refine LinearMap.extendOfNorm_unique hd (‖c‖ * ‖f‖) ?_
      (c • f.toLinearMap.extendOfNorm j.toLinearMap) ?_
    · intro y
      calc ‖(c • f) y‖
        _ = ‖c‖ * ‖f y‖ := by
          rw [smul_apply, norm_smul]
        _ ≤ ‖c‖ * (‖f‖ * ‖y‖) := mul_le_mul_of_nonneg_left (f.le_opNorm y) (norm_nonneg c)
        _ = (‖c‖ * ‖f‖) * ‖j y‖ := by
          rw [mul_assoc]
          rfl
    · ext y
      have h := LinearMap.extendOfNorm_eq hd ⟨‖f‖, fun z ↦ f.le_opNorm z⟩ y
      change (c • f.toLinearMap.extendOfNorm j.toLinearMap) (j y) = c • f y
      rw [smul_apply]
      exact congrArg (c • ·) h
  left_inv f := by
    ext y
    exact LinearMap.extendOfNorm_eq (denseRange_inclusionTopologicalClosure Y)
      ⟨‖f‖, fun z ↦ f.le_opNorm z⟩ y
  right_inv g := by
    refine LinearMap.extendOfNorm_unique
      (denseRange_inclusionTopologicalClosure Y) ‖g‖ ?_ g rfl
    intro y
    exact g.le_opNorm ((Y.subtypeL.codRestrict Y.topologicalClosure
      (fun z ↦ Submodule.le_topologicalClosure Y z.property)) y)
  norm_map' f := by
    let j : Y →L[ℝ] ↥Y.topologicalClosure :=
      Y.subtypeL.codRestrict Y.topologicalClosure
          (fun z ↦ Submodule.le_topologicalClosure Y z.property)
    have hd := denseRange_inclusionTopologicalClosure Y
    refine le_antisymm ?_ ?_
    · exact LinearMap.opNorm_extendOfNorm_le hd (norm_nonneg f) fun y ↦ f.le_opNorm y
    · refine ContinuousLinearMap.opNorm_le_bound f (norm_nonneg _) fun y ↦ ?_
      have heq : (f.toLinearMap.extendOfNorm j.toLinearMap) (j y) = f y :=
        LinearMap.extendOfNorm_eq hd ⟨‖f‖, fun z ↦ f.le_opNorm z⟩ y
      change ‖f y‖ ≤ _
      rw [← heq]
      exact (f.toLinearMap.extendOfNorm j.toLinearMap).le_opNorm (j y)

@[simp]
theorem strongDualEquivTopologicalClosure_apply (f : StrongDual ℝ Y) (y : Y) :
    strongDualEquivTopologicalClosure Y f ⟨y.val, Submodule.le_topologicalClosure Y y.property⟩ =
        f y :=
  LinearMap.extendOfNorm_eq (denseRange_inclusionTopologicalClosure Y)
    ⟨‖f‖, fun z ↦ f.le_opNorm z⟩ y

@[simp]
theorem strongDualEquivTopologicalClosure_symm_apply (g : StrongDual ℝ ↥Y.topologicalClosure)
    (y : Y) :
    (strongDualEquivTopologicalClosure Y).symm g y =
      g ⟨y.val, Submodule.le_topologicalClosure Y y.property⟩ := by
  unfold strongDualEquivTopologicalClosure
  rfl

/-- An arbitrary subspace `Y ≤ X` is an $L_1$-predual if and only if its norm closure
`Y.topologicalClosure` is an $L_1$-predual. -/
theorem isL1Predual_topologicalClosure_iff :
    IsL1Predual ↥Y.topologicalClosure ↔ IsL1Predual Y := by
  constructor
  · rintro ⟨α, mα, μ, ⟨ψ⟩⟩
    exact ⟨α, mα, μ, ⟨(strongDualEquivTopologicalClosure Y).trans ψ⟩⟩
  · rintro ⟨α, mα, μ, ⟨ψ⟩⟩
    exact ⟨α, mα, μ, ⟨(strongDualEquivTopologicalClosure Y).symm.trans ψ⟩⟩

end ClosureDuality

section ExtensionPredicates

/-- A real seminormed space `X : Type u` has the *compact operator extension property* at
domain universe `v` if every compact continuous linear operator `T : Y →L[ℝ] X` from a Banach
space `Y : Type v` isometrically embedded via `ι : Y →ₗᵢ[ℝ] Z` into a Banach space `Z : Type v`
admits, for every `ε > 0`, a compact continuous linear extension `T_hat : Z →L[ℝ] X` with
`‖T_hat‖ ≤ (1 + ε) * ‖T‖`. -/
@[expose] def HasCompactOperatorExtension (X : Type u)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y Z : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : Y →ₗᵢ[ℝ] Z) (T : Y →L[ℝ] X), IsCompactOperator T →
    ∀ ε : ℝ, 0 < ε →
      ∃ T_hat : Z →L[ℝ] X,
        IsCompactOperator T_hat ∧
        T_hat.comp ι.toContinuousLinearMap = T ∧
        ‖T_hat‖ ≤ (1 + ε) * ‖T‖

lemma hasCompactOperatorExtension_def (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasCompactOperatorExtension.{u, v} X =
      (∀ (Y Z : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
        (ι : Y →ₗᵢ[ℝ] Z) (T : Y →L[ℝ] X), IsCompactOperator T →
        ∀ ε : ℝ, 0 < ε →
          ∃ T_hat : Z →L[ℝ] X,
            IsCompactOperator T_hat ∧
            T_hat.comp ι.toContinuousLinearMap = T ∧
            ‖T_hat‖ ≤ (1 + ε) * ‖T‖) :=
  rfl

/-- A real seminormed space `X : Type u` has Lindenstrauss's *finite-dimensional extension
property* at domain universe `v` if for every finite-dimensional normed space `Z : Type v` of
dimension at most `3`, every isometric linear embedding `ι : Z →ₗᵢ[ℝ] V` into a
finite-dimensional normed space `V : Type v` with `finrank V = finrank Z + 1`, every
`T : Z →L[ℝ] X`, and every `ε > 0`, there exists `T_hat : V →L[ℝ] X` extending `T` with
`‖T_hat‖ ≤ (1 + ε) * ‖T‖`. -/
@[expose] def HasFiniteDimExtensionProperty (X : Type u)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z V : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ι : Z →ₗᵢ[ℝ] V) (T : Z →L[ℝ] X),
    Module.finrank ℝ Z ≤ 3 →
    Module.finrank ℝ V = Module.finrank ℝ Z + 1 →
    ∀ ε : ℝ, 0 < ε →
      ∃ T_hat : V →L[ℝ] X,
        T_hat.comp ι.toContinuousLinearMap = T ∧
        ‖T_hat‖ ≤ (1 + ε) * ‖T‖

lemma hasFiniteDimExtensionProperty_def (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasFiniteDimExtensionProperty.{u, v} X =
      (∀ (Z V : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
        [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (ι : Z →ₗᵢ[ℝ] V) (T : Z →L[ℝ] X),
        Module.finrank ℝ Z ≤ 3 →
        Module.finrank ℝ V = Module.finrank ℝ Z + 1 →
        ∀ ε : ℝ, 0 < ε →
          ∃ T_hat : V →L[ℝ] X,
            T_hat.comp ι.toContinuousLinearMap = T ∧
            ‖T_hat‖ ≤ (1 + ε) * ‖T‖) :=
  rfl

/-- A real seminormed space `X : Type u` has the *bidual bounded operator extension property* at
domain universe `v` if every bounded linear operator `T : Y →L[ℝ] StrongDual ℝ (StrongDual ℝ X)`
from a Banach space `Y : Type v` isometrically embedded via `ι : Y →ₗᵢ[ℝ] Z` into a Banach space
`Z : Type v` extends to `T_hat : Z →L[ℝ] StrongDual ℝ (StrongDual ℝ X)` with `‖T_hat‖ = ‖T‖`. -/
@[expose] def HasDoubleDualOperatorExtension (X : Type u)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y Z : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : Y →ₗᵢ[ℝ] Z) (T : Y →L[ℝ] StrongDual ℝ (StrongDual ℝ X)),
    ∃ T_hat : Z →L[ℝ] StrongDual ℝ (StrongDual ℝ X),
      T_hat.comp ι.toContinuousLinearMap = T ∧
      ‖T_hat‖ = ‖T‖

lemma hasDoubleDualOperatorExtension_def (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasDoubleDualOperatorExtension.{u, v} X =
      (∀ (Y Z : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
        (ι : Y →ₗᵢ[ℝ] Z) (T : Y →L[ℝ] StrongDual ℝ (StrongDual ℝ X)),
        ∃ T_hat : Z →L[ℝ] StrongDual ℝ (StrongDual ℝ X),
          T_hat.comp ι.toContinuousLinearMap = T ∧
          ‖T_hat‖ = ‖T‖) :=
  rfl

/-- Any continuous linear map out of a finite-dimensional real normed space is a compact
operator. -/
theorem isCompactOperator_of_finiteDimensional {Y : Type*} {X : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (T : Y →L[ℝ] X) :
    IsCompactOperator T := by
  have _ : ProperSpace Y := FiniteDimensional.proper ℝ Y
  exact isCompactOperator_of_locallyCompactSpace_rng T

/-- Bridge (under standard Lean axioms): the compact operator extension property implies
Lindenstrauss's finite-dimensional extension property. -/
theorem HasCompactOperatorExtension.hasFiniteDimExtensionProperty {X : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasCompactOperatorExtension.{u, v} X) :
    HasFiniteDimExtensionProperty.{u, v} X := by
  intro Z V _ _ _ _ _ _ ι T _ _ ε hε
  have _ : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨T_hat, -, hext, hnorm⟩ := hX Z V ι T (isCompactOperator_of_finiteDimensional T) ε hε
  exact ⟨T_hat, hext, hnorm⟩

/-- Bridge (under standard Lean axioms): norm-preserving extension of bounded operators into `X**`
implies that `X**` satisfies Lindenstrauss's finite-dimensional extension property. -/
theorem HasDoubleDualOperatorExtension.hasFiniteDimExtensionProperty_doubleDual {X : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasDoubleDualOperatorExtension.{u, v} X) :
    HasFiniteDimExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) := by
  intro Z V _ _ _ _ _ _ ι T _ _ ε hε
  have _ : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨T_hat, hext, hnorm⟩ := hX Z V ι T
  refine ⟨T_hat, hext, ?_⟩
  rw [hnorm]
  exact le_mul_of_one_le_left (norm_nonneg T) (by linarith)

end ExtensionPredicates

section LocalComplementationInheritance

/-- A locally complemented subspace `Y ≤ X` inherits Lindenstrauss's finite-dimensional extension
property from `X` (without assuming `Y` is closed or complete). -/
theorem IsLocallyComplemented.hasFiniteDimExtensionProperty {X : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {Y : Submodule ℝ X}
    (hY : IsLocallyComplemented Y)
    (hX : HasFiniteDimExtensionProperty.{u, v} X) :
    HasFiniteDimExtensionProperty.{u, v} Y := by
  intro Z V _ _ _ _ _ _ ι T hZ hV ε hε
  let δ : ℝ := min 1 (ε / 3)
  have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left 1 (ε / 3)
  have hδ3 : δ ≤ ε / 3 := min_le_right 1 (ε / 3)
  have hsq : (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith
  let i : Y →L[ℝ] X := Y.subtypeL
  have hi_le : ‖i‖ ≤ 1 := Submodule.norm_subtypeL_le Y
  have hiT_le : ‖i.comp T‖ ≤ ‖T‖ := by
    calc ‖i.comp T‖
      _ ≤ ‖i‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le i T
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hi_le (norm_nonneg T)
      _ = ‖T‖ := one_mul _
  obtain ⟨Φ, hΦext, hΦnorm⟩ := hX Z V ι (i.comp T) hZ hV δ hδpos
  let E : Submodule ℝ X := LinearMap.range Φ.toLinearMap
  have hE : FiniteDimensional ℝ E := Module.Finite.range Φ.toLinearMap
  obtain ⟨P, hPfix, hPbound⟩ := hY E hE δ hδpos
  let codΦ : V →L[ℝ] E :=
    Φ.codRestrict E (fun v ↦ LinearMap.mem_range_self Φ.toLinearMap v)
  refine ⟨P.comp codΦ, ?_, ?_⟩
  · ext z
    have hmem : (Φ (ι z) : X) ∈ Y := by
      have hz := congrArg (fun S : Z →L[ℝ] X ↦ S z) hΦext
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        Submodule.subtypeL_apply, i] at hz
      rw [hz]
      exact (T z).property
    have hfix := hPfix (codΦ (ι z)) hmem
    have h1 : (P (codΦ (ι z)) : X) = Φ (ι z) := hfix
    have h2 : Φ (ι z) = (T z : X) := by
      have hz := congrArg (fun S : Z →L[ℝ] X ↦ S z) hΦext
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        Submodule.subtypeL_apply, i] using hz
    exact h1.trans h2
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (norm_nonneg T))
      fun v ↦ ?_
    calc ‖P (codΦ v)‖
      _ ≤ (1 + δ) * ‖codΦ v‖ := hPbound (codΦ v)
      _ = (1 + δ) * ‖Φ v‖ := rfl
      _ ≤ (1 + δ) * (‖Φ‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (Φ.le_opNorm v) (by linarith)
      _ ≤ (1 + δ) * ((1 + δ) * ‖i.comp T‖ * ‖v‖) := by gcongr
      _ ≤ (1 + δ) * ((1 + δ) * ‖T‖ * ‖v‖) := by gcongr
      _ = ((1 + δ) * (1 + δ)) * ‖T‖ * ‖v‖ := by ring
      _ ≤ (1 + ε) * ‖T‖ * ‖v‖ := by gcongr

/-- Transfer of `HasFiniteDimExtensionProperty` from an arbitrary subspace `Y ≤ X` to its norm
closure `Y.topologicalClosure` via finite-basis approximation and linear projection. -/
theorem hasFiniteDimExtensionProperty_topologicalClosure {X : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {Y : Submodule ℝ X}
    (hY : HasFiniteDimExtensionProperty.{u, v} Y) :
    HasFiniteDimExtensionProperty.{u, v} ↥Y.topologicalClosure := by
  intro Z V _ _ _ _ _ _ ι T hZ hV ε hε
  let W : Submodule ℝ V := LinearMap.range ι.toLinearMap
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl W
  let eW : Z ≃ₗ[ℝ] W := LinearEquiv.ofInjective ι.toLinearMap ι.injective
  let Q₀ : V →ₗ[ℝ] Z := LinearMap.ofIsCompl hW eW.symm.toLinearMap (0 : W' →ₗ[ℝ] Z)
  let Q : V →L[ℝ] Z := Q₀.toContinuousLinearMap
  have hQι : ∀ z : Z, Q (ι z) = z := by
    intro z
    have hmem : ι z ∈ W := LinearMap.mem_range_self ι.toLinearMap z
    have hz : Q₀ (⟨ι z, hmem⟩ : W) = eW.symm ⟨ι z, hmem⟩ :=
      LinearMap.ofIsCompl_apply_left hW ⟨ι z, hmem⟩
    have hez : (⟨ι z, hmem⟩ : W) = eW z := rfl
    change Q₀ (ι z) = z
    rw [hz, hez, LinearEquiv.symm_apply_apply]
  by_cases hT : ‖T‖ = 0
  · refine ⟨T.comp Q, ?_, ?_⟩
    · ext z
      simp [hQι z]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hTv : ‖T (Q v)‖ ≤ ‖T‖ * ‖Q v‖ := T.le_opNorm (Q v)
      simpa [hT] using hTv
  have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
  let b := Module.finBasis ℝ Z
  let coordCLM (k : Fin (Module.finrank ℝ Z)) : Z →L[ℝ] ℝ :=
    ((LinearMap.proj k).comp b.equivFun.toLinearMap).toContinuousLinearMap
  let C : ℝ := (∑ k, ‖coordCLM k‖) + 1
  have hCpos : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  let δ : ℝ := min 1 (ε / (3 + ‖Q‖))
  have hQnn : 0 ≤ ‖Q‖ := norm_nonneg Q
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left 1 _
  have hδ_le : δ ≤ ε / (3 + ‖Q‖) := min_le_right 1 _
  let η : ℝ := δ * ‖T‖ / C
  have hηpos : 0 < η := div_pos (mul_pos hδpos hTpos) hCpos
  have happrox : ∀ k : Fin (Module.finrank ℝ Z),
      ∃ y : Y, ‖(y : X) - (T (b k) : X)‖ < η := by
    intro k
    have hcl : (T (b k) : X) ∈ closure (Y : Set X) := by
      simpa only [← SetLike.mem_coe, Submodule.topologicalClosure_coe] using (T (b k)).property
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl η hηpos
    exact ⟨⟨y, hy⟩, by simpa only [dist_eq_norm, norm_sub_rev] using hdist⟩
  choose y hy using happrox
  let S : Z →L[ℝ] Y := (b.constr ℝ y).toContinuousLinearMap
  let j : Y →L[ℝ] ↥Y.topologicalClosure :=
    Y.subtypeL.codRestrict Y.topologicalClosure
        (fun u ↦ Submodule.le_topologicalClosure Y u.property)
  have hj_norm : ∀ u : Y, ‖j u‖ = ‖u‖ := fun _ ↦ rfl
  have hjS_diff : ‖T - j.comp S‖ ≤ δ * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    have hz_eq : z = ∑ k, coordCLM k z • b k := (b.sum_equivFun z).symm
    have hdiff_eq : ((T - j.comp S) z : X) =
        ∑ k, coordCLM k z • ((T (b k) : X) - (y k : X)) := by
      conv_lhs => rw [hz_eq]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul,
        Submodule.coe_sum, SetLike.val_smul, AddSubgroupClass.coe_sub, S]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hSbk : (b.constr ℝ y) (b k) = y k := b.constr_basis ℝ y k
      change coordCLM k z • ((T (b k) : X) -
          (((j ((b.constr ℝ y) (b k)) : ↥Y.topologicalClosure) : X))) =
        coordCLM k z • ((T (b k) : X) - (y k : X))
      have hj_coe : ((j ((b.constr ℝ y) (b k)) : ↥Y.topologicalClosure) : X) =
          (((b.constr ℝ y) (b k) : Y) : X) := rfl
      rw [hj_coe, hSbk]
    calc ‖(T - j.comp S) z‖
      _ = ‖((T - j.comp S) z : X)‖ := rfl
      _ = ‖∑ k, coordCLM k z • ((T (b k) : X) - (y k : X))‖ := by rw [hdiff_eq]
      _ ≤ ∑ k, ‖coordCLM k z • ((T (b k) : X) - (y k : X))‖ := norm_sum_le _ _
      _ = ∑ k, ‖coordCLM k z‖ * ‖(T (b k) : X) - (y k : X)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
      _ ≤ ∑ k, (‖coordCLM k‖ * ‖z‖) * η := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul ((coordCLM k).le_opNorm z) ?_
          (norm_nonneg _) (by positivity)
        simpa only [norm_sub_rev] using (hy k).le
      _ = (∑ k, ‖coordCLM k‖) * η * ‖z‖ := by
        simp only [← Finset.sum_mul]
        ring
      _ ≤ C * η * ‖z‖ := by
        gcongr
        linarith
      _ = δ * ‖T‖ * ‖z‖ := by
        have hCη : C * η = δ * ‖T‖ := mul_div_cancel₀ _ hCpos.ne'
        rw [hCη]
  have hS_norm : ‖S‖ ≤ (1 + δ) * ‖T‖ := by
    have h1 : ‖j.comp S‖ = ‖S‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun z ↦ ?_
        rw [ContinuousLinearMap.comp_apply, hj_norm]
        exact S.le_opNorm z
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (j.comp S)) fun z ↦ ?_
        rw [← hj_norm (S z)]
        exact (j.comp S).le_opNorm z
    have h2 : ‖j.comp S‖ = ‖T - (T - j.comp S)‖ := by
      congr 1
      ext z
      simp
    rw [← h1, h2]
    calc ‖T - (T - j.comp S)‖
      _ ≤ ‖T‖ + ‖T - j.comp S‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + δ * ‖T‖ := add_le_add le_rfl hjS_diff
      _ = (1 + δ) * ‖T‖ := by ring
  obtain ⟨S_hat, hS_ext, hS_bound⟩ := hY Z V ι S hZ hV δ hδpos
  let T_hat : V →L[ℝ] ↥Y.topologicalClosure := j.comp S_hat + (T - j.comp S).comp Q
  refine ⟨T_hat, ?_, ?_⟩
  · ext z
    have hS_z : S_hat (ι z) = S z :=
      congrArg (fun L : Z →L[ℝ] Y ↦ L z) hS_ext
    simp only [T_hat, add_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hQι z, hS_z, sub_apply]
    abel_nf
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hjS_hat : ‖j.comp S_hat‖ ≤ (1 + δ) * ((1 + δ) * ‖T‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hj_norm]
      exact (S_hat.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hS_bound.trans (mul_le_mul_of_nonneg_left hS_norm
          (by linarith))) (norm_nonneg u))
    have hrem : ‖(T - j.comp S).comp Q‖ ≤ δ * ‖T‖ * ‖Q‖ :=
      (ContinuousLinearMap.opNorm_comp_le (T - j.comp S) Q).trans
        (mul_le_mul_of_nonneg_right hjS_diff hQnn)
    have hcomb : ‖T_hat‖ ≤ (1 + ε) * ‖T‖ := by
      calc ‖T_hat‖
        _ ≤ ‖j.comp S_hat‖ + ‖(T - j.comp S).comp Q‖ := norm_add_le _ _
        _ ≤ (1 + δ) * ((1 + δ) * ‖T‖) + δ * ‖T‖ * ‖Q‖ := add_le_add hjS_hat hrem
        _ = (1 + δ * (2 + δ + ‖Q‖)) * ‖T‖ := by ring
        _ ≤ (1 + δ * (3 + ‖Q‖)) * ‖T‖ := by
          gcongr
          linarith
        _ ≤ (1 + ε) * ‖T‖ := by
          have hmul : δ * (3 + ‖Q‖) ≤ ε :=
            (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_eq
              (div_mul_cancel₀ ε (by linarith))
          gcongr
    exact (T_hat.le_opNorm v).trans (mul_le_mul_of_nonneg_right hcomb (norm_nonneg v))

end LocalComplementationInheritance

section Examples

/-- Positive `[Nontrivial]` example (under standard Lean axioms): `ℝ` is an $L_1$-predual (its
strong dual is isometric to $L_1(\delta_{\bullet})$). -/
theorem real_isL1Predual : IsL1Predual ℝ := by
  let fwd : StrongDual ℝ ℝ → Lp ℝ 1 (Measure.dirac PUnit.unit) :=
    fun f ↦ (memLp_const (p := (1 : ℝ≥0∞)) (μ := Measure.dirac PUnit.unit) (f 1)).toLp
      (fun _ : PUnit ↦ f 1)
  have hadd : ∀ f₁ f₂ : StrongDual ℝ ℝ, fwd (f₁ + f₂) = fwd f₁ + fwd f₂ := fun f₁ f₂ ↦ by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_const (p := (1 : ℝ≥0∞))
        (μ := Measure.dirac PUnit.unit) ((f₁ + f₂) 1)),
      Lp.coeFn_add (fwd f₁) (fwd f₂),
      MemLp.coeFn_toLp (memLp_const (p := (1 : ℝ≥0∞)) (μ := Measure.dirac PUnit.unit) (f₁ 1)),
      MemLp.coeFn_toLp (memLp_const (p := (1 : ℝ≥0∞)) (μ := Measure.dirac PUnit.unit) (f₂ 1))]
      with _ h1 h2 h3 h4
    simp only [fwd, Pi.add_apply, add_apply] at h1 h2 h3 h4 ⊢
    linarith
  have hsmul : ∀ (c : ℝ) (f : StrongDual ℝ ℝ), fwd (c • f) = c • fwd f := fun c f ↦ by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_const (p := (1 : ℝ≥0∞))
        (μ := Measure.dirac PUnit.unit) ((c • f) 1)),
      Lp.coeFn_smul c (fwd f),
      MemLp.coeFn_toLp (memLp_const (p := (1 : ℝ≥0∞)) (μ := Measure.dirac PUnit.unit) (f 1))]
      with _ h1 h2 h3
    simp only [fwd, Pi.smul_apply, smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hleft : ∀ f : StrongDual ℝ ℝ,
      ((fwd f PUnit.unit) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) = f := fun f ↦ by
    have hμ : (fwd f) =ᵐ[Measure.dirac PUnit.unit] fun _ : PUnit ↦ f 1 := MemLp.coeFn_toLp _
    rw [ae_dirac_eq PUnit.unit] at hμ
    have hval : fwd f PUnit.unit = f 1 := hμ
    ext
    simp [hval]
  have hright : ∀ g : Lp ℝ 1 (Measure.dirac PUnit.unit),
      fwd ((g PUnit.unit) • ContinuousLinearMap.id ℝ ℝ) = g := fun g ↦ by
    apply Subtype.ext
    apply AEEqFun.ext
    have h1 := MemLp.coeFn_toLp (memLp_const (p := (1 : ℝ≥0∞)) (μ := Measure.dirac PUnit.unit)
      ((g PUnit.unit • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) 1))
    filter_upwards [h1] with a ha
    rcases a with ⟨⟩
    dsimp only [fwd]
    simpa only [smul_apply, ContinuousLinearMap.coe_id', id_eq,
      smul_eq_mul, mul_one] using ha
  have hnorm : ∀ f : StrongDual ℝ ℝ, ‖fwd f‖ = ‖f‖ := fun f ↦ by
    have hf_norm : ‖f‖ = ‖f 1‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound f (norm_nonneg _) fun x ↦ ?_
        have hfx : f x = x * f 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul f x (1 : ℝ)
        rw [hfx, norm_mul, mul_comm]
      · simpa only [norm_one, mul_one] using f.le_opNorm (1 : ℝ)
    change ‖(memLp_const (p := (1 : ℝ≥0∞)) (μ := Measure.dirac PUnit.unit) (f 1)).toLp
        (fun _ : PUnit ↦ f 1)‖ = ‖f‖
    rw [Lp.norm_toLp _ (memLp_const (p := (1 : ℝ≥0∞)) (μ := Measure.dirac PUnit.unit) (f 1)),
      eLpNorm_const _ one_ne_zero (Measure.dirac_ne_zero)]
    have hμuniv : Measure.dirac PUnit.unit (Set.univ : Set PUnit) = 1 :=
      Measure.dirac_apply' PUnit.unit MeasurableSet.univ |>.trans (by simp)
    rw [hμuniv, ENNReal.one_rpow, mul_one, toReal_eNorm, hf_norm]
  let equiv : StrongDual ℝ ℝ ≃ₗᵢ[ℝ] Lp ℝ 1 (Measure.dirac PUnit.unit) :=
    { toFun := fwd
      invFun := fun g ↦ (g PUnit.unit) • ContinuousLinearMap.id ℝ ℝ
      map_add' := hadd
      map_smul' := hsmul
      left_inv := hleft
      right_inv := hright
      norm_map' := hnorm }
  exact ⟨PUnit, PUnit.instMeasurableSpace, Measure.dirac PUnit.unit, ⟨equiv⟩⟩

private theorem l1_integral_posPart_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 1 μ) (hg : 0 ≤ g) : L1.integral g = ‖g‖ := by
  have hg_ae : 0 ≤ᵐ[μ] g := (Lp.coeFn_nonneg g).mpr hg
  have hpos : Lp.posPart g = g := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [Lp.coeFn_posPart g, hg_ae] with a ha hga
    rw [ha]
    exact max_eq_left hga
  have hneg : Lp.negPart g = 0 := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [Lp.coeFn_negPart_eq_max g, hg_ae, Lp.coeFn_zero ℝ 1 μ] with a ha hga h0
    rw [ha, h0, Pi.zero_apply]
    exact max_eq_right (neg_nonpos.mpr hga)
  rw [L1.integral_eq_norm_posPart_sub, hpos, hneg, norm_zero, sub_zero]

/-- Negative `[Nontrivial]` example (under standard Lean axioms): the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` is *not* an $L_1$-predual (if its dual were isometric to $L_1(\mu)$,
then $L_1(\mu)$ would inherit strict convexity and dimension `2`, contradicting additivity of the
$L_1$-norm on the positive and negative parts of a nonzero mean-zero element). -/
theorem not_isL1Predual_euclidean_two :
    ¬ IsL1Predual (EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨α, mα, μ, ⟨e⟩⟩
  let _ : MeasurableSpace α := mα
  let toEuc : Lp ℝ 1 μ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun g ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (e.symm g)
      map_add' := fun g₁ g₂ ↦ by simp
      map_smul' := fun c g ↦ by simp
      norm_map' := fun g ↦ by simp }
  let toEucEquiv : Lp ℝ 1 μ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := toEuc
      invFun := fun x ↦ e (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x)
      map_add' := toEuc.map_add
      map_smul' := toEuc.map_smul
      left_inv := fun g ↦ by simp [toEuc]
      right_inv := fun x ↦ by simp [toEuc] }
  have _ : StrictConvexSpace ℝ (Lp ℝ 1 μ) := toEuc.strictConvexSpace
  have hfin : Module.finrank ℝ (Lp ℝ 1 μ) = 2 := by
    rw [toEucEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hnotinj :
      ¬ Function.Injective (L1.integralCLM (α := α) (E := ℝ) (μ := μ)).toLinearMap := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hfin, Module.finrank_self] at hle
    omega
  obtain ⟨f, g, hfg, hne⟩ := Function.not_injective_iff.mp hnotinj
  let h : Lp ℝ 1 μ := f - g
  have hne0 : h ≠ 0 := sub_ne_zero.mpr hne
  have hint0 : L1.integral h = 0 := by
    have hcomp : L1.integralCLM f = L1.integralCLM g := hfg
    rw [L1.integral_eq]
    change L1.integralCLM (f - g) = 0
    rw [map_sub, hcomp, sub_self]
  let u : Lp ℝ 1 μ := Lp.posPart h
  let v : Lp ℝ 1 μ := Lp.negPart h
  have hu0 : 0 ≤ u := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_posPart h] with a ha
    rw [Pi.zero_apply, ha]
    exact le_max_right _ _
  have hv0 : 0 ≤ v := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_negPart_eq_max h] with a ha
    rw [Pi.zero_apply, ha]
    exact le_max_right _ _
  have huv_sub : u - v = h := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_posPart h, Lp.coeFn_negPart_eq_max h] with
      a hsub hpos hneg
    rw [hsub, Pi.sub_apply, hpos, hneg]
    exact max_zero_sub_eq_self (h a)
  have hnorm_eq : ‖u‖ = ‖v‖ := by
    have hdiff := L1.integral_eq_norm_posPart_sub h
    rw [hint0] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  have hnorm_add : ‖u + v‖ = ‖u‖ + ‖v‖ := by
    rw [← l1_integral_posPart_of_nonneg (u + v) (add_nonneg hu0 hv0),
      ← l1_integral_posPart_of_nonneg u hu0, ← l1_integral_posPart_of_nonneg v hv0,
      L1.integral_add]
  have huv : u = v := eq_of_norm_eq_of_norm_add_eq hnorm_eq hnorm_add
  exact hne0 (by rw [← huv_sub, huv, sub_self])

end Examples

end PaperLib.Analysis.Normed.L1Predual
