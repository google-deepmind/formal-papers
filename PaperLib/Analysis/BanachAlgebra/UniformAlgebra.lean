/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Function Algebras, Uniform Algebras, and Strong Peak Points

This module develops the general theory of complex function algebras, uniform algebras on compact
spaces, somewhat regular subspaces of $C_0(L, \mathbb{C})$, and strong peak points, including a
Urysohn-type peaking lemma proved strictly under standard Lean axioms.

## Main declarations

* `FunctionAlgebra.IsFunctionAlgebra`, `FunctionAlgebra.IsUniformAlgebra`: closed point-separating
  unital $\mathbb{C}$-subalgebras of $\Omega \to^{\mathrm{b}} \mathbb{C}$ and $C(K, \mathbb{C})$,
  together with the compact isometric equivalence `FunctionAlgebra.continuousMapAlgEquivBounded`
  and dimensionality lower bounds (`FunctionAlgebra.infinite_of_infiniteDimensional_subalgebra`).
* `FunctionAlgebra.evalCharacter`, `FunctionAlgebra.norm_gelfandTransform`,
  `FunctionAlgebra.gelfandTransform_isometry`, `FunctionAlgebra.gelfandLinearIsometry`,
  `FunctionAlgebra.gelfandRange`, `FunctionAlgebra.isUniformAlgebra_gelfandRange`,
  `FunctionAlgebra.infiniteDimensional_gelfandRange`: evaluation characters, isometric Gelfand
  representation, and canonical passage to a uniform algebra on the character space.
* `FunctionAlgebra.IsSomewhatRegular`: somewhat regular $\mathbb{C}$-subspaces of
  $C_0(L, \mathbb{C})$.
* `FunctionAlgebra.StrongPeakPoint`, `FunctionAlgebra.strongPeakPoints`,
  `FunctionAlgebra.StrongPeakPointCompact`, `FunctionAlgebra.strongPeakPointsCompact`,
  `FunctionAlgebra.urysohn_strongPeak`, `FunctionAlgebra.urysohn_strongPeak_compact`: strong peak
  points and the binomial-series Urysohn-type peaking construction producing a normalized peak
  function $\varphi \in A$ with $\varphi(t_0) = 1$, $\|\varphi\| = 1$, small modulus off $U$, and
  $\|\varphi(t)\| + (1 - \varepsilon)\|1 - \varphi(t)\| \le 1$ everywhere.
* Witnesses and sharpness counterexamples: `FunctionAlgebra.isUniformAlgebra_top_unitInterval`,
  `FunctionAlgebra.not_finiteDimensional_top_unitInterval`,
  `FunctionAlgebra.isSomewhatRegular_top_unitInterval`,
  `FunctionAlgebra.strongPeakPointCompact_top_unitInterval`,
  `FunctionAlgebra.diskPolynomialSubalgebra`,
  `FunctionAlgebra.not_isFunctionAlgebra_diskPolynomialSubalgebra`,
  `FunctionAlgebra.strongPeakPoint_one_diskPolynomialSubalgebra`.

## References

* Han Ju Lee, Hyung-Joon Tag, *Diameter two properties in some vector-valued function spaces*,
  arXiv:2103.04012 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

namespace FunctionAlgebra

/-! ### 1. Function Algebras and Uniform Algebras -/

section FunctionAndUniformAlgebras

/-- A **function algebra** on a topological space $\Omega$ is a norm-closed unital
$\mathbb{C}$-subalgebra $A \subseteq C_b(\Omega, \mathbb{C})$ that separates points of
$\Omega$. -/
def IsFunctionAlgebra {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) : Prop :=
  IsClosed (A : Set (Ω →ᵇ ℂ)) ∧ ∀ x y : Ω, x ≠ y → ∃ f ∈ A, f x ≠ f y

/-- Definitional characterization of `FunctionAlgebra.IsFunctionAlgebra`. -/
theorem isFunctionAlgebra_def {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    IsFunctionAlgebra A =
      (IsClosed (A : Set (Ω →ᵇ ℂ)) ∧ ∀ x y : Ω, x ≠ y → ∃ f ∈ A, f x ≠ f y) := by
  rfl

/-- Characterization of `FunctionAlgebra.IsFunctionAlgebra` by closedness and point
separation. -/
@[simp, grind =]
theorem isFunctionAlgebra_iff {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    IsFunctionAlgebra A ↔
      IsClosed (A : Set (Ω →ᵇ ℂ)) ∧ ∀ x y : Ω, x ≠ y → ∃ f ∈ A, f x ≠ f y :=
  Iff.rfl

/-- A function algebra is norm-closed in $\Omega \to^{\mathrm{b}} \mathbb{C}$. -/
theorem IsFunctionAlgebra.isClosed {Ω : Type*} [TopologicalSpace Ω]
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} (hA : IsFunctionAlgebra A) : IsClosed (A : Set (Ω →ᵇ ℂ)) :=
  hA.1

/-- A function algebra separates points of $\Omega$. -/
theorem IsFunctionAlgebra.separatesPoints {Ω : Type*} [TopologicalSpace Ω]
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} (hA : IsFunctionAlgebra A) :
    ∀ x y : Ω, x ≠ y → ∃ f ∈ A, f x ≠ f y :=
  hA.2

/-- Any closed subalgebra of $\Omega \to^{\mathrm{b}} \mathbb{C}$ is complete. -/
theorem completeSpace_of_isClosed {Ω : Type*} [TopologicalSpace Ω]
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} (hA : IsClosed (A : Set (Ω →ᵇ ℂ))) : CompleteSpace A :=
  hA.completeSpace_coe

/-- A function algebra is complete under the supremum norm. -/
theorem IsFunctionAlgebra.completeSpace {Ω : Type*} [TopologicalSpace Ω]
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} (hA : IsFunctionAlgebra A) : CompleteSpace A :=
  completeSpace_of_isClosed hA.isClosed

/-- A **uniform algebra** on a compact space $K$ is a norm-closed unital $\mathbb{C}$-subalgebra
$A \subseteq C(K, \mathbb{C})$ that separates points of $K$. -/
@[nolint unusedArguments]
def IsUniformAlgebra {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Prop :=
  IsClosed (A : Set C(K, ℂ)) ∧ A.SeparatesPoints

/-- Definitional characterization of `FunctionAlgebra.IsUniformAlgebra`. -/
theorem isUniformAlgebra_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    IsUniformAlgebra A = (IsClosed (A : Set C(K, ℂ)) ∧ A.SeparatesPoints) := by
  rfl

/-- Characterization of `FunctionAlgebra.IsUniformAlgebra` by closedness and point
separation. -/
@[simp, grind =]
theorem isUniformAlgebra_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    IsUniformAlgebra A ↔ IsClosed (A : Set C(K, ℂ)) ∧ A.SeparatesPoints :=
  Iff.rfl

/-- A uniform algebra is norm-closed in $C(K, \mathbb{C})$. -/
theorem IsUniformAlgebra.isClosed {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) : IsClosed (A : Set C(K, ℂ)) :=
  hA.1

/-- A uniform algebra separates points of $K$. -/
theorem IsUniformAlgebra.separatesPoints {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) : A.SeparatesPoints :=
  hA.2

/-- On a compact space $K$, the $\mathbb{C}$-algebra isomorphism
$C(K, \mathbb{C}) \simeq_{\mathbb{C}} (K \to^{\mathrm{b}} \mathbb{C})$ induced by
`ContinuousMap.equivBoundedOfCompact`. -/
def continuousMapAlgEquivBounded (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    C(K, ℂ) ≃ₐ[ℂ] (K →ᵇ ℂ) where
  toEquiv := ContinuousMap.equivBoundedOfCompact K ℂ
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unapplied characterization of `FunctionAlgebra.continuousMapAlgEquivBounded`. -/
theorem continuousMapAlgEquivBounded_def (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    ⇑(continuousMapAlgEquivBounded K) = ContinuousMap.equivBoundedOfCompact K ℂ := by
  rfl

/-- Pointwise evaluation of `FunctionAlgebra.continuousMapAlgEquivBounded`. -/
@[simp, grind =]
theorem continuousMapAlgEquivBounded_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℂ)) (x : K) : continuousMapAlgEquivBounded K f x = f x := by
  rfl

/-- Pointwise evaluation of `(FunctionAlgebra.continuousMapAlgEquivBounded K).symm`. -/
@[simp, grind =]
theorem continuousMapAlgEquivBounded_symm_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : K →ᵇ ℂ) (x : K) : (continuousMapAlgEquivBounded K).symm f x = f x := by
  rfl

/-- `FunctionAlgebra.continuousMapAlgEquivBounded` preserves the supremum norm. -/
@[simp]
theorem norm_continuousMapAlgEquivBounded {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℂ)) : ‖continuousMapAlgEquivBounded K f‖ = ‖f‖ := by
  rfl

/-- `FunctionAlgebra.continuousMapAlgEquivBounded` is an isometry. -/
theorem isometry_continuousMapAlgEquivBounded (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    Isometry (continuousMapAlgEquivBounded K) :=
  (ContinuousMap.isometryEquivBoundedOfCompact K ℂ).isometry

/-- Any closed subalgebra of $C(K, \mathbb{C})$ on a compact space $K$ is complete. -/
theorem completeSpace_continuousSubalgebra_of_isClosed {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsClosed (A : Set C(K, ℂ))) :
    CompleteSpace A := by
  have : CompleteSpace C(K, ℂ) :=
    (completeSpace_iff_isComplete_range
      (ContinuousMap.isUniformInducing_equivBoundedOfCompact K ℂ)).mpr <| by
        rw [(ContinuousMap.equivBoundedOfCompact K ℂ).range_eq_univ]
        exact isClosed_univ.isComplete
  exact hA.completeSpace_coe

/-- A uniform algebra on a compact space is complete under the supremum norm. -/
theorem IsUniformAlgebra.completeSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) : CompleteSpace A :=
  completeSpace_continuousSubalgebra_of_isClosed hA.isClosed

/-- Under the canonical isometric algebra isomorphism $C(K, \mathbb{C}) \simeq_{\mathbb{C}}
(K \to^{\mathrm{b}} \mathbb{C})$, uniform algebras on $K$ correspond precisely to function
algebras on $K$. -/
theorem isFunctionAlgebra_iff_isUniformAlgebra {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    IsFunctionAlgebra (A.map (continuousMapAlgEquivBounded K).toAlgHom) ↔ IsUniformAlgebra A := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℂ
  have himg : ((A.map (continuousMapAlgEquivBounded K).toAlgHom : Subalgebra ℂ (K →ᵇ ℂ)) :
      Set (K →ᵇ ℂ)) = e '' (A : Set C(K, ℂ)) := by
    ext f
    simp only [SetLike.mem_coe, Subalgebra.mem_map, Set.mem_image]
    constructor <;> rintro ⟨g, hg, rfl⟩ <;> exact ⟨g, hg, by rfl⟩
  have hclosed : IsClosed ((A.map (continuousMapAlgEquivBounded K).toAlgHom :
      Subalgebra ℂ (K →ᵇ ℂ)) : Set (K →ᵇ ℂ)) ↔ IsClosed (A : Set C(K, ℂ)) := by
    rw [himg]
    exact e.toHomeomorph.isClosed_image
  have hsep : (∀ x y : K, x ≠ y → ∃ f ∈ A.map (continuousMapAlgEquivBounded K).toAlgHom,
      f x ≠ f y) ↔ A.SeparatesPoints := by
    constructor
    · intro h x y hxy
      obtain ⟨g, ⟨f, hf, rfl⟩, hne⟩ := h x y hxy
      exact ⟨f, ⟨f, hf, rfl⟩, hne⟩
    · intro h x y hxy
      obtain ⟨_, ⟨f, hf, rfl⟩, hne⟩ := h hxy
      exact ⟨continuousMapAlgEquivBounded K f, ⟨f, hf, rfl⟩, hne⟩
  rw [isFunctionAlgebra_iff, isUniformAlgebra_iff, hclosed, hsep]

/-- Dual correspondence for subalgebras of $K \to^{\mathrm{b}} \mathbb{C}$ when $K$ is compact. -/
theorem isUniformAlgebra_iff_isFunctionAlgebra {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (B : Subalgebra ℂ (K →ᵇ ℂ)) :
    IsUniformAlgebra (B.map (continuousMapAlgEquivBounded K).symm.toAlgHom) ↔
      IsFunctionAlgebra B := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℂ
  have himg : ((B.map (continuousMapAlgEquivBounded K).symm.toAlgHom :
      Subalgebra ℂ C(K, ℂ)) : Set C(K, ℂ)) = e.symm '' (B : Set (K →ᵇ ℂ)) := by
    ext f
    simp only [SetLike.mem_coe, Subalgebra.mem_map, Set.mem_image]
    constructor <;> rintro ⟨g, hg, rfl⟩ <;> exact ⟨g, hg, by ext; rfl⟩
  have hclosed : IsClosed ((B.map (continuousMapAlgEquivBounded K).symm.toAlgHom :
      Subalgebra ℂ C(K, ℂ)) : Set C(K, ℂ)) ↔ IsClosed (B : Set (K →ᵇ ℂ)) := by
    rw [himg]
    exact e.symm.toHomeomorph.isClosed_image
  have hsep : (B.map (continuousMapAlgEquivBounded K).symm.toAlgHom).SeparatesPoints ↔
      (∀ x y : K, x ≠ y → ∃ f ∈ B, f x ≠ f y) := by
    constructor
    · intro h x y hxy
      obtain ⟨_, ⟨g, ⟨f, hf, rfl⟩, rfl⟩, hne⟩ := h hxy
      exact ⟨f, hf, hne⟩
    · intro h x y hxy
      obtain ⟨f, hf, hne⟩ := h x y hxy
      exact ⟨(continuousMapAlgEquivBounded K).symm f, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hne⟩
  rw [isUniformAlgebra_iff, isFunctionAlgebra_iff, hclosed, hsep]

/-- If a $\mathbb{C}$-subalgebra $A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$ is
infinite-dimensional, then the underlying topological space $\Omega$ is infinite. -/
theorem infinite_of_infiniteDimensional_subalgebra {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (hA : ¬ FiniteDimensional ℂ A) : Infinite Ω := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite Ω
  let evalMap : A →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun f x ↦ (f : Ω →ᵇ ℂ) x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalMap := fun f g hfg ↦
    Subtype.ext (BoundedContinuousFunction.ext fun x ↦ congrFun hfg x)
  exact hA (Module.Finite.of_injective evalMap hinj)

/-- Every infinite-dimensional $\mathbb{C}$-subalgebra of $\Omega \to^{\mathrm{b}} \mathbb{C}$
forces $\Omega$ to be nonempty. -/
theorem nonempty_of_infiniteDimensional_subalgebra {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (hA : ¬ FiniteDimensional ℂ A) : Nonempty Ω :=
  @Infinite.nonempty _ (infinite_of_infiniteDimensional_subalgebra A hA)

/-- If a $\mathbb{C}$-subalgebra $A \subseteq C(K, \mathbb{C})$ is infinite-dimensional, then
$K$ is infinite. -/
theorem infinite_of_infiniteDimensional_continuousSubalgebra {K : Type*} [TopologicalSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (hA : ¬ FiniteDimensional ℂ A) : Infinite K := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite K
  let evalMap : A →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun f x ↦ (f : C(K, ℂ)) x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalMap := fun f g hfg ↦
    Subtype.ext (ContinuousMap.ext fun x ↦ congrFun hfg x)
  exact hA (Module.Finite.of_injective evalMap hinj)

/-- Every infinite-dimensional $\mathbb{C}$-subalgebra of $C(K, \mathbb{C})$ forces $K$ to be
nonempty. -/
theorem nonempty_of_infiniteDimensional_continuousSubalgebra {K : Type*} [TopologicalSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (hA : ¬ FiniteDimensional ℂ A) : Nonempty K :=
  @Infinite.nonempty _ (infinite_of_infiniteDimensional_continuousSubalgebra A hA)

end FunctionAndUniformAlgebras

/-! ### 2. Gelfand Transform and Maximal Ideal Space -/

section GelfandTransform

/-- The point-evaluation character $f \mapsto f(t)$ on a subalgebra
$A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$, viewed in `WeakDual.characterSpace ℂ A`. -/
def evalCharacter {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (t : Ω) :
    WeakDual.characterSpace ℂ A :=
  let φ : A →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (f : Ω →ᵇ ℂ) t
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun f ↦ by
        change ‖(f : Ω →ᵇ ℂ) t‖ ≤ 1 * ‖f‖
        rw [one_mul]
        exact (f : Ω →ᵇ ℂ).norm_coe_le_norm t
  ⟨φ,
    ⟨fun hzero ↦ by
      have h1 := DFunLike.congr_fun hzero (1 : A)
      change (1 : Ω →ᵇ ℂ) t = 0 at h1
      simp at h1,
    fun _ _ ↦ rfl⟩⟩

/-- Unapplied characterization of `FunctionAlgebra.evalCharacter`. -/
theorem evalCharacter_def {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (t : Ω) :
    (evalCharacter A t : A → ℂ) = fun f : A ↦ (f : Ω →ᵇ ℂ) t := by
  rfl

/-- Pointwise evaluation of `FunctionAlgebra.evalCharacter`. -/
@[simp, grind =]
theorem evalCharacter_apply {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ))
    (t : Ω) (f : A) : evalCharacter A t f = (f : Ω →ᵇ ℂ) t := by
  rfl

/-- The evaluation map $t \mapsto \delta_t$ from $\Omega$ to `WeakDual.characterSpace ℂ A` is
continuous for the weak-$*$ topology. -/
theorem continuous_evalCharacter {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    Continuous (evalCharacter A) := by
  refine Continuous.subtype_mk ?_ _
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  change Continuous fun t : Ω ↦ (f : Ω →ᵇ ℂ) t
  exact (f : Ω →ᵇ ℂ).continuous

/-- For any subalgebra $A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$, the Gelfand transform on
$A$ is injective. -/
theorem gelfandTransform_injective {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) : Function.Injective (WeakDual.gelfandTransform ℂ A) := by
  intro f g hfg
  apply Subtype.ext
  ext t
  have hval := ContinuousMap.congr_fun hfg (evalCharacter A t)
  simpa using hval

/-- On a complete subalgebra $A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$, the Gelfand
transform preserves the supremum norm: $\|\widehat{f}\| = \|f\|$. -/
theorem norm_gelfandTransform {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ))
    [CompleteSpace A] (f : A) :
    ‖WeakDual.gelfandTransform ℂ A f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun φ ↦ ?_
    have hop : ‖(WeakDual.CharacterSpace.toCLM φ) f‖ ≤
        ‖WeakDual.toStrongDual (φ : WeakDual ℂ A)‖ * ‖f‖ :=
      (WeakDual.toStrongDual (φ : WeakDual ℂ A)).le_opNorm f
    have hφ : ‖WeakDual.toStrongDual (φ : WeakDual ℂ A)‖ ≤ 1 :=
      WeakDual.CharacterSpace.norm_toStrongDual_le_one φ
    calc
      ‖WeakDual.gelfandTransform ℂ A f φ‖ = ‖(WeakDual.CharacterSpace.toCLM φ) f‖ := rfl
      _ ≤ ‖WeakDual.toStrongDual (φ : WeakDual ℂ A)‖ * ‖f‖ := hop
      _ ≤ 1 * ‖f‖ := by gcongr
      _ = ‖f‖ := one_mul _
  · change ‖(f : Ω →ᵇ ℂ)‖ ≤ ‖WeakDual.gelfandTransform ℂ A f‖
    refine ((f : Ω →ᵇ ℂ).norm_le (norm_nonneg _)).mpr fun t ↦ ?_
    calc
      ‖(f : Ω →ᵇ ℂ) t‖ = ‖WeakDual.gelfandTransform ℂ A f (evalCharacter A t)‖ := rfl
      _ ≤ ‖WeakDual.gelfandTransform ℂ A f‖ :=
        ContinuousMap.norm_coe_le_norm _ (evalCharacter A t)

/-- On a complete subalgebra $A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$, the Gelfand
transform is an isometry into $C(\mathrm{characterSpace}(\mathbb{C}, A), \mathbb{C})$. -/
theorem gelfandTransform_isometry {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ))
    [CompleteSpace A] : Isometry (WeakDual.gelfandTransform ℂ A) :=
  AddMonoidHomClass.isometry_of_norm (WeakDual.gelfandTransform ℂ A)
    (norm_gelfandTransform A)

/-- The Gelfand transform on a complete subalgebra $A \subseteq \Omega \to^{\mathrm{b}}
\mathbb{C}$, bundled as a $\mathbb{C}$-linear isometry into
$C(\mathrm{characterSpace}(\mathbb{C}, A), \mathbb{C})$. -/
def gelfandLinearIsometry {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ))
    [CompleteSpace A] : A →ₗᵢ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ) where
  toLinearMap := (WeakDual.gelfandTransform ℂ A).toLinearMap
  norm_map' := norm_gelfandTransform A

/-- Unapplied characterization of `FunctionAlgebra.gelfandLinearIsometry`. -/
theorem gelfandLinearIsometry_def {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ))
    [CompleteSpace A] :
    ⇑(gelfandLinearIsometry A) = WeakDual.gelfandTransform ℂ A := by
  rfl

/-- Application formula for `FunctionAlgebra.gelfandLinearIsometry`. -/
@[simp, grind =]
theorem gelfandLinearIsometry_apply {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) [CompleteSpace A] (f : A) :
    gelfandLinearIsometry A f = WeakDual.gelfandTransform ℂ A f := by
  rfl

/-- The range of the Gelfand transform as a $\mathbb{C}$-subalgebra of
$C(\mathrm{characterSpace}(\mathbb{C}, A), \mathbb{C})$. -/
def gelfandRange {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    Subalgebra ℂ C(WeakDual.characterSpace ℂ A, ℂ) :=
  (WeakDual.gelfandTransform ℂ A).range

/-- Definitional formula for `FunctionAlgebra.gelfandRange`. -/
theorem gelfandRange_def {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    gelfandRange A = (WeakDual.gelfandTransform ℂ A).range := by
  rfl

/-- Membership characterization for `FunctionAlgebra.gelfandRange`. -/
@[simp, grind =]
theorem mem_gelfandRange_iff {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ))
    (g : C(WeakDual.characterSpace ℂ A, ℂ)) :
    g ∈ gelfandRange A ↔ ∃ f : A, WeakDual.gelfandTransform ℂ A f = g :=
  Iff.rfl

/-- Whenever $A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$ is complete, the Gelfand range
`FunctionAlgebra.gelfandRange A` is a uniform algebra on `WeakDual.characterSpace ℂ A`. -/
theorem isUniformAlgebra_gelfandRange {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) [CompleteSpace A] :
    IsUniformAlgebra (gelfandRange A) := by
  rw [isUniformAlgebra_iff]
  refine ⟨?_, ?_⟩
  · have hrange : (gelfandRange A : Set C(WeakDual.characterSpace ℂ A, ℂ)) =
        Set.range (WeakDual.gelfandTransform ℂ A) := rfl
    rw [hrange]
    exact (gelfandTransform_isometry A).isClosedEmbedding.isClosed_range
  · intro φ ψ hne
    by_contra hforall
    push Not at hforall
    apply hne
    ext f
    have hmem : WeakDual.gelfandTransform ℂ A f ∈ gelfandRange A := ⟨f, rfl⟩
    exact hforall _ ⟨_, hmem, rfl⟩

/-- The Gelfand transform induces a $\mathbb{C}$-algebra equivalence between $A$ and
`FunctionAlgebra.gelfandRange A`, hence preserves infinite dimensionality. -/
theorem infiniteDimensional_gelfandRange {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (hA : ¬ FiniteDimensional ℂ A) :
    ¬ FiniteDimensional ℂ (gelfandRange A) := by
  intro hfin
  let e : A ≃ₐ[ℂ] gelfandRange A :=
    AlgEquiv.ofInjective (WeakDual.gelfandTransform ℂ A) (gelfandTransform_injective A)
  exact hA (Module.Finite.equiv e.symm.toLinearEquiv)

end GelfandTransform

/-! ### 3. Somewhat Regular Subspaces -/

section SomewhatRegular

/-- A $\mathbb{C}$-subspace $Y \subseteq C_0(L, \mathbb{C})$ is **somewhat regular** if for
every nonempty open set $V \subseteq L$ and every $\varepsilon \in (0, 1)$, there exists
$f \in Y$ with $\|f\| = 1$ and $\|f(x)\| \le \varepsilon$ for all $x \notin V$. -/
def IsSomewhatRegular {L : Type*} [TopologicalSpace L] (Y : Submodule ℂ C₀(L, ℂ)) : Prop :=
  ∀ V : Set L, IsOpen V → V.Nonempty → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ f ∈ Y, ‖f‖ = 1 ∧ ∀ x ∈ Vᶜ, ‖f x‖ ≤ ε

/-- Definitional equality for `FunctionAlgebra.IsSomewhatRegular`. -/
theorem isSomewhatRegular_def {L : Type*} [TopologicalSpace L] (Y : Submodule ℂ C₀(L, ℂ)) :
    IsSomewhatRegular Y =
      (∀ V : Set L, IsOpen V → V.Nonempty → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ f ∈ Y, ‖f‖ = 1 ∧ ∀ x ∈ Vᶜ, ‖f x‖ ≤ ε) := by
  rfl

/-- Equivalence characterization of `FunctionAlgebra.IsSomewhatRegular`. -/
@[simp, grind =]
theorem isSomewhatRegular_iff {L : Type*} [TopologicalSpace L] (Y : Submodule ℂ C₀(L, ℂ)) :
    IsSomewhatRegular Y ↔
      ∀ V : Set L, IsOpen V → V.Nonempty → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ f ∈ Y, ‖f‖ = 1 ∧ ∀ x ∈ Vᶜ, ‖f x‖ ≤ ε :=
  Iff.rfl

/-- A somewhat regular subspace yields normalized elements strictly bounded by $\varepsilon$
outside any nonempty open set $V$, for any $\varepsilon > 0$. -/
theorem IsSomewhatRegular.exists_norm_eq_one_lt {L : Type*} [TopologicalSpace L]
    {Y : Submodule ℂ C₀(L, ℂ)} (hY : IsSomewhatRegular Y) {V : Set L} (hV : IsOpen V)
    (hVne : V.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ Y, ‖f‖ = 1 ∧ ∀ x ∈ Vᶜ, ‖f x‖ < ε := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨f, hfY, hfn, hfb⟩ := hY V hV hVne δ hδ0 hδ1
  exact ⟨f, hfY, hfn, fun x hx ↦
    (hfb x hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))⟩

end SomewhatRegular

/-! ### 4. Strong Peak Points and Urysohn-Type Peak Lemma -/

section StrongPeak

/-- A point $t_0 \in \Omega$ is a **strong peak point** for a subalgebra
$A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$ if there exists a nonzero $f \in A$ attaining its
norm at $t_0$ such that $\|f\|$ strictly dominates the supremum of $\|f\|$ outside every open
neighborhood of $t_0$. -/
def StrongPeakPoint {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (t₀ : Ω) : Prop :=
  ∃ f ∈ A, f ≠ 0 ∧ ‖f t₀‖ = ‖f‖ ∧
    ∀ U : Set Ω, IsOpen U → t₀ ∈ U → ∃ r < ‖f‖, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r

/-- Definitional equality for `FunctionAlgebra.StrongPeakPoint`. -/
theorem strongPeakPoint_def {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (t₀ : Ω) :
    StrongPeakPoint A t₀ =
      (∃ f ∈ A, f ≠ 0 ∧ ‖f t₀‖ = ‖f‖ ∧
        ∀ U : Set Ω, IsOpen U → t₀ ∈ U → ∃ r < ‖f‖, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r) := by
  rfl

/-- Equivalence characterization of `FunctionAlgebra.StrongPeakPoint`. -/
@[simp, grind =]
theorem strongPeakPoint_iff {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (t₀ : Ω) :
    StrongPeakPoint A t₀ ↔
      ∃ f ∈ A, f ≠ 0 ∧ ‖f t₀‖ = ‖f‖ ∧
        ∀ U : Set Ω, IsOpen U → t₀ ∈ U → ∃ r < ‖f‖, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r :=
  Iff.rfl

/-- The set of strong peak points of $A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$. -/
def strongPeakPoints {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) : Set Ω :=
  {t₀ : Ω | StrongPeakPoint A t₀}

/-- Definitional formula for `FunctionAlgebra.strongPeakPoints`. -/
theorem strongPeakPoints_def {Ω : Type*} [TopologicalSpace Ω] (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    strongPeakPoints A = {t₀ : Ω | StrongPeakPoint A t₀} := by
  rfl

/-- Membership characterization for `FunctionAlgebra.strongPeakPoints`. -/
@[simp, grind =]
theorem mem_strongPeakPoints_iff {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (t₀ : Ω) :
    t₀ ∈ strongPeakPoints A ↔ StrongPeakPoint A t₀ :=
  Iff.rfl

/-- Supremum characterization of `FunctionAlgebra.StrongPeakPoint`: replacing the upper bound
$\exists r < \|f\|$ outside each neighborhood $U$ with $\sup_{t \in U^c} \|f(t)\| < \|f\|$. -/
theorem strongPeakPoint_iff_iSup {Ω : Type*} [TopologicalSpace Ω]
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) (t₀ : Ω) :
    StrongPeakPoint A t₀ ↔
      ∃ f ∈ A, f ≠ 0 ∧ ‖f t₀‖ = ‖f‖ ∧
        ∀ U : Set Ω, IsOpen U → t₀ ∈ U → (⨆ t ∈ Uᶜ, ‖f t‖) < ‖f‖ := by
  rw [strongPeakPoint_iff]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun hf0 ↦
    and_congr_right fun _ ↦ forall₃_congr fun U _ _ ↦ ?_
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  constructor
  · rintro ⟨r, hrlt, hr⟩
    by_cases hU : (Uᶜ).Nonempty
    · obtain ⟨t₁, ht₁⟩ := hU
      have hr0 : 0 ≤ r := (norm_nonneg (f t₁)).trans (hr t₁ ht₁)
      exact (Real.iSup_le (fun t ↦ Real.iSup_le (fun ht ↦ hr t ht) hr0) hr0).trans_lt hrlt
    · rw [not_nonempty_iff_eq_empty] at hU
      have hle0 : (⨆ t ∈ Uᶜ, ‖f t‖) ≤ 0 :=
        Real.iSup_le (fun t ↦ Real.iSup_le (fun ht ↦ by simp [hU] at ht) le_rfl) le_rfl
      exact hle0.trans_lt hfpos
  · intro hlt
    refine ⟨⨆ t ∈ Uᶜ, ‖f t‖, hlt, fun t ht ↦ ?_⟩
    have hbdd_outer : BddAbove (Set.range fun s : Ω ↦ ⨆ _ : s ∈ Uᶜ, ‖f s‖) :=
      ⟨‖f‖, Set.forall_mem_range.mpr fun s ↦ Real.iSup_le (fun _ ↦ f.norm_coe_le_norm s)
        (norm_nonneg f)⟩
    have : Nonempty (t ∈ Uᶜ) := ⟨ht⟩
    calc
      ‖f t‖ = ⨆ _ : t ∈ Uᶜ, ‖f t‖ := ciSup_const.symm
      _ ≤ ⨆ s ∈ Uᶜ, ‖f s‖ := le_ciSup hbdd_outer t

/-- Every strong peak point admits a normalized peaking function $g \in A$ with $\|g\| = 1$ and
$g(t_0) = 1$ bounded strictly below $1$ outside every open neighborhood of $t_0$. -/
theorem StrongPeakPoint.exists_norm_one_apply_one {Ω : Type*} [TopologicalSpace Ω]
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} {t₀ : Ω} (ht₀ : StrongPeakPoint A t₀)
    {U : Set Ω} (hU : IsOpen U) (ht₀U : t₀ ∈ U) :
    ∃ g ∈ A, ‖g‖ = 1 ∧ g t₀ = 1 ∧ ∃ r < 1, ∀ t ∈ Uᶜ, ‖g t‖ ≤ r := by
  obtain ⟨f, hfA, hf0, hft₀, hpeak⟩ := ht₀
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hft₀_ne : f t₀ ≠ 0 := norm_pos_iff.mp (hft₀.symm ▸ hfpos)
  let c : ℂ := (f t₀)⁻¹
  let g : Ω →ᵇ ℂ := c • f
  have hgnorm : ‖g‖ = 1 := by
    rw [norm_smul, norm_inv, hft₀, inv_mul_cancel₀ hfpos.ne']
  obtain ⟨r₀, hr₀lt, hr₀⟩ := hpeak U hU ht₀U
  refine ⟨g, A.smul_mem hfA c, hgnorm, by simp [g, c, inv_mul_cancel₀ hft₀_ne],
    r₀ / ‖f‖, (div_lt_one hfpos).mpr hr₀lt, fun t ht ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, norm_mul, norm_inv, hft₀, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (hr₀ t ht) hfpos.le

/-- Strong peak point predicate for a subalgebra $A \subseteq C(K, \mathbb{C})$ on a compact
space $K$. -/
def StrongPeakPointCompact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) : Prop :=
  ∃ f ∈ A, f ≠ 0 ∧ ‖f t₀‖ = ‖f‖ ∧
    ∀ U : Set K, IsOpen U → t₀ ∈ U → ∃ r < ‖f‖, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r

/-- Definitional equality for `FunctionAlgebra.StrongPeakPointCompact`. -/
theorem strongPeakPointCompact_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    StrongPeakPointCompact A t₀ =
      (∃ f ∈ A, f ≠ 0 ∧ ‖f t₀‖ = ‖f‖ ∧
        ∀ U : Set K, IsOpen U → t₀ ∈ U → ∃ r < ‖f‖, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r) := by
  rfl

/-- Equivalence characterization of `FunctionAlgebra.StrongPeakPointCompact`. -/
@[simp, grind =]
theorem strongPeakPointCompact_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    StrongPeakPointCompact A t₀ ↔
      ∃ f ∈ A, f ≠ 0 ∧ ‖f t₀‖ = ‖f‖ ∧
        ∀ U : Set K, IsOpen U → t₀ ∈ U → ∃ r < ‖f‖, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r :=
  Iff.rfl

/-- The set of strong peak points of $A \subseteq C(K, \mathbb{C})$ on a compact space $K$. -/
def strongPeakPointsCompact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Set K :=
  {t₀ : K | StrongPeakPointCompact A t₀}

/-- Definitional equality for `FunctionAlgebra.strongPeakPointsCompact`. -/
theorem strongPeakPointsCompact_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    strongPeakPointsCompact A = {t₀ : K | StrongPeakPointCompact A t₀} := by
  rfl

/-- Membership characterization for `FunctionAlgebra.strongPeakPointsCompact`. -/
@[simp, grind =]
theorem mem_strongPeakPointsCompact_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    t₀ ∈ strongPeakPointsCompact A ↔ StrongPeakPointCompact A t₀ :=
  Iff.rfl

/-- Transfer of strong peak points from $C(K, \mathbb{C})$ to $K \to^{\mathrm{b}} \mathbb{C}$. -/
theorem strongPeakPointCompact_iff_strongPeakPoint {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    StrongPeakPointCompact A t₀ ↔
      StrongPeakPoint (A.map (continuousMapAlgEquivBounded K).toAlgHom) t₀ := by
  constructor
  · rintro ⟨f, hfA, hf0, hft₀, hpeak⟩
    exact ⟨continuousMapAlgEquivBounded K f, ⟨f, hfA, rfl⟩,
      fun h ↦ hf0 ((continuousMapAlgEquivBounded K).injective (by simpa using h)), hft₀, hpeak⟩
  · rintro ⟨g, ⟨f, hfA, rfl⟩, hg0, hgt₀, hpeak⟩
    exact ⟨f, hfA, fun h ↦ hg0 (by simp [h]), hgt₀, hpeak⟩

/-- Transfer of strong peak points from $K \to^{\mathrm{b}} \mathbb{C}$ to $C(K, \mathbb{C})$. -/
theorem strongPeakPoint_iff_strongPeakPointCompact {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (B : Subalgebra ℂ (K →ᵇ ℂ)) (t₀ : K) :
    StrongPeakPoint B t₀ ↔
      StrongPeakPointCompact (B.map (continuousMapAlgEquivBounded K).symm.toAlgHom) t₀ := by
  constructor
  · rintro ⟨f, hfB, hf0, hft₀, hpeak⟩
    exact ⟨(continuousMapAlgEquivBounded K).symm f, ⟨f, hfB, rfl⟩,
      fun h ↦ hf0 ((continuousMapAlgEquivBounded K).symm.injective (by simpa using h)), hft₀,
      hpeak⟩
  · rintro ⟨g, ⟨f, hfB, rfl⟩, hg0, hgt₀, hpeak⟩
    exact ⟨f, hfB, fun h ↦ hg0 (by simp [h]), hgt₀, hpeak⟩

/-! #### Binomial Series Helpers for the Urysohn-Type Peak Construction -/

private noncomputable def binomialTailCoeff (α : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose α (k + 1)

private theorem binomialTailCoeff_rec (α : ℝ) (k : ℕ) :
    binomialTailCoeff α (k + 1) =
      binomialTailCoeff α k * (((k + 1 : ℝ) - α) / (k + 2 : ℝ)) := by
  have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  have hdesc1 : ((k + 1).factorial : ℝ) * Ring.choose α (k + 1) =
      (descPochhammer ℤ (k + 1)).smeval α := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hdesc2 : ((k + 2).factorial : ℝ) * Ring.choose α (k + 2) =
      (descPochhammer ℤ (k + 2)).smeval α := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hstep : (k + 2 : ℝ) * Ring.choose α (k + 2) =
      Ring.choose α (k + 1) * (α - (k + 1 : ℝ)) := by
    apply mul_left_cancel₀ hfac
    have hmul : (k + 1).factorial * (k + 2) = (k + 2).factorial := by
      rw [Nat.factorial_succ (k + 1), mul_comm]
    calc
      ((k + 1).factorial : ℝ) * ((k + 2 : ℝ) * Ring.choose α (k + 2))
          = ((k + 2).factorial : ℝ) * Ring.choose α (k + 2) := by
            rw [← mul_assoc]; norm_cast; rw [hmul]
      _ = (descPochhammer ℤ (k + 2)).smeval α := hdesc2
      _ = ((descPochhammer ℤ (k + 1)).smeval α) * (α - (k + 1 : ℝ)) := by
            rw [descPochhammer_succ_right, Polynomial.smeval_mul,
              Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
              pow_one, pow_zero]
            simp
      _ = ((k + 1).factorial : ℝ) * (Ring.choose α (k + 1) * (α - (k + 1 : ℝ))) := by
            rw [← hdesc1, mul_assoc]
  have hchoose : Ring.choose α (k + 2) =
      Ring.choose α (k + 1) * (α - (k + 1 : ℝ)) / (k + 2 : ℝ) :=
    (eq_div_iff hk2).mpr (by rw [mul_comm]; exact hstep)
  simp only [binomialTailCoeff, pow_succ, hchoose]
  ring

private theorem binomialTailCoeff_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    0 < binomialTailCoeff α k := by
  induction k with
  | zero => simp [binomialTailCoeff, hα0]
  | succ k ih =>
    rw [binomialTailCoeff_rec]
    have hk1 : (1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_pos k
    exact mul_pos ih (div_pos (by linarith) (by positivity))

private theorem hasSum_binomialTail_complex_of_norm_lt_one {α : ℝ} {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (binomialTailCoeff α k : ℂ) * z ^ (k + 1))
      (1 - (1 - z) ^ (α : ℂ)) := by
  have hball : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [norm_neg] using hz
  have hps := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum hball
  rw [show (1 : ℂ) + (0 + -z) = 1 - z by ring] at hps
  have hneg := ((hasSum_nat_add_iff' 1).mpr hps).neg
  have hsum1 : (∑ i ∈ Finset.range 1, binomialSeries ℂ (α : ℂ) i fun _ ↦ -z) = 1 := by
    rw [Finset.sum_range_one]
    rw [binomialSeries_apply, Ring.choose_zero_right]
    simp
  rw [hsum1, show -((1 - z) ^ (α : ℂ) - 1) = 1 - (1 - z) ^ (α : ℂ) by ring] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    binomialTailCoeff, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_choose]
  rw [neg_pow z (k + 1), pow_succ (-1 : ℂ) k]
  ring

private theorem hasSum_binomialTail_real_of_nonneg_lt_one {α r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ binomialTailCoeff α k * r ^ (k + 1)) (1 - (1 - r) ^ α) := by
  have hball : -r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [norm_neg, Real.norm_of_nonneg hr0] using hr1
  have hps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hball
  rw [show (1 : ℝ) + (0 + -r) = 1 - r by ring] at hps
  have hneg := ((hasSum_nat_add_iff' 1).mpr hps).neg
  have hsum1 : (∑ i ∈ Finset.range 1, binomialSeries ℝ α i fun _ ↦ -r) = 1 := by
    rw [Finset.sum_range_one]
    rw [binomialSeries_apply, Ring.choose_zero_right]
    simp
  rw [hsum1, show -((1 - r) ^ α - 1) = 1 - (1 - r) ^ α by ring] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    binomialTailCoeff]
  rw [neg_pow r (k + 1), pow_succ (-1 : ℝ) k]
  ring

private theorem finsetSum_binomialTailCoeff_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (s : Finset ℕ) : (∑ k ∈ s, binomialTailCoeff α k) ≤ 1 := by
  have hcont : Continuous fun r : ℝ ↦ ∑ k ∈ s, binomialTailCoeff α k * r ^ (k + 1) := by fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ ∑ k ∈ s, binomialTailCoeff α k * r ^ (k + 1))
      (𝓝[<] 1) (𝓝 (∑ k ∈ s, binomialTailCoeff α k)) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
  have hhas := hasSum_binomialTail_real_of_nonneg_lt_one (α := α) hr0 hr1
  have hle : ∑ k ∈ s, binomialTailCoeff α k * r ^ (k + 1) ≤
      ∑' k : ℕ, binomialTailCoeff α k * r ^ (k + 1) :=
    hhas.summable.sum_le_tsum s fun k _ ↦
      mul_nonneg (binomialTailCoeff_pos hα0 hα1 k).le (pow_nonneg hr0 _)
  rw [hhas.tsum_eq] at hle
  linarith [Real.rpow_nonneg (sub_nonneg.mpr hr1.le) α]

private theorem summable_binomialTailCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (binomialTailCoeff α) :=
  summable_of_sum_range_le (fun k ↦ (binomialTailCoeff_pos hα0 hα1 k).le)
    (fun N ↦ finsetSum_binomialTailCoeff_le_one hα0 hα1 (Finset.range N))

private theorem tsum_binomialTailCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' k : ℕ, binomialTailCoeff α k) = 1 := by
  have hsum : Summable (binomialTailCoeff α) := summable_binomialTailCoeff hα0 hα1
  have hle1 : (∑' k : ℕ, binomialTailCoeff α k) ≤ 1 :=
    hsum.tsum_le_of_sum_le (finsetSum_binomialTailCoeff_le_one hα0 hα1)
  have h1r : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ 1 - r := by fun_prop
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun r : ℝ ↦ (1 - r) ^ α) (𝓝[<] 1) (𝓝 ((0 : ℝ) ^ α)) :=
    (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp h1r
  rw [Real.zero_rpow hα0.ne'] at hpow
  have hrpow_tend : Tendsto (fun r : ℝ ↦ 1 - (1 - r) ^ α) (𝓝[<] 1) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hge1 : 1 ≤ ∑' k : ℕ, binomialTailCoeff α k := by
    refine le_of_tendsto hrpow_tend ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    have hhas := hasSum_binomialTail_real_of_nonneg_lt_one (α := α) hr0 hr1
    rw [← hhas.tsum_eq]
    refine hhas.summable.tsum_le_tsum (fun k ↦ ?_) hsum
    exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le
      (pow_le_one₀ hr0 hr1.le)
  exact le_antisymm hle1 hge1

private theorem re_lt_one_of_norm_le_one_of_ne_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    z.re < 1 := by
  by_contra hle
  push Not at hle
  have hre1 : z.re = 1 := le_antisymm ((Complex.re_le_norm z).trans hz) hle
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, ← sq, ← sq] at this
    nlinarith [norm_nonneg z]
  rw [hre1] at hsq
  have him0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact hz1 (Complex.ext hre1 (by simp [him0]))

private theorem tsum_binomialTail_complex_of_norm_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑' k : ℕ, (binomialTailCoeff α k : ℂ) * z ^ (k + 1)) = 1 - (1 - z) ^ (α : ℂ) := by
  by_cases hz1 : z = 1
  · subst hz1
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    simp only [one_pow, mul_one, sub_self, Complex.zero_cpow hαc, sub_zero]
    have hc := Complex.ofRealCLM.map_tsum (summable_binomialTailCoeff hα0 hα1)
    change ((∑' k : ℕ, binomialTailCoeff α k : ℝ) : ℂ) =
      ∑' k : ℕ, (binomialTailCoeff α k : ℂ) at hc
    rw [← hc, tsum_binomialTailCoeff hα0 hα1, Complex.ofReal_one]
  · have hsum_coeff : Summable (binomialTailCoeff α) := summable_binomialTailCoeff hα0 hα1
    have ht_lhs : Tendsto
        (fun r : ℝ ↦ ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((r : ℂ) * z) ^ (k + 1))
        (𝓝[<] 1)
        (𝓝 (∑' k : ℕ, (binomialTailCoeff α k : ℂ) * z ^ (k + 1))) := by
      refine tendsto_tsum_of_dominated_convergence hsum_coeff (fun k ↦ ?_) ?_
      · have hcont :
            Continuous fun r : ℝ ↦ (binomialTailCoeff α k : ℂ) * ((r : ℂ) * z) ^ (k + 1) := by
          fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩ k
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le,
          norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        have hrz_le : r * ‖z‖ ≤ 1 := by
          calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
          _ ≤ 1 := by linarith
        exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le
          (pow_le_one₀ (mul_nonneg hr0 (norm_nonneg _)) hrz_le)
    have hslit : 1 - z ∈ Complex.slitPlane :=
      Or.inl (by simpa [Complex.sub_re, Complex.one_re, sub_pos] using
        re_lt_one_of_norm_le_one_of_ne_one hz hz1)
    have ht_rhs : Tendsto (fun r : ℝ ↦ 1 - (1 - (r : ℂ) * z) ^ (α : ℂ)) (𝓝[<] 1)
        (𝓝 (1 - (1 - z) ^ (α : ℂ))) := by
      have hinner : Tendsto (fun r : ℝ ↦ 1 - (r : ℂ) * z) (𝓝[<] 1) (𝓝 (1 - z)) := by
        have hcont : Continuous fun r : ℝ ↦ 1 - (r : ℂ) * z := by fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.sub ((continuousAt_cpow_const hslit).tendsto.comp hinner)
    have hev : (fun r : ℝ ↦ ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((r : ℂ) * z) ^ (k + 1))
        =ᶠ[𝓝[<] 1] fun r : ℝ ↦ 1 - (1 - (r : ℂ) * z) ^ (α : ℂ) := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      have hlt : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
        _ < 1 := by simpa using hr1
      exact (hasSum_binomialTail_complex_of_norm_lt_one hlt).tsum_eq
    exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' hev.symm)

private theorem exists_alpha_peak_param {ε : ℝ} (hε0 : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧
      2 * (1 - Real.cos (α * Real.pi / 2)) + (2 : ℝ) ^ α * ε * (2 - ε) ≤ 2 * ε := by
  let F : ℝ → ℝ := fun α ↦ 2 * (1 - Real.cos (α * Real.pi / 2)) + (2 : ℝ) ^ α * ε * (2 - ε)
  have hcont : Continuous F :=
    (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
      ((continuous_id.mul continuous_const).div_const 2)))).add
      (((continuous_const.rpow continuous_id (fun _ ↦ Or.inl (by norm_num))).mul
        continuous_const).mul continuous_const)
  have hF0 : F 0 < 2 * ε := by
    simp only [F, zero_mul, zero_div, Real.cos_zero, sub_self, mul_zero, zero_add,
      Real.rpow_zero, one_mul]
    nlinarith
  have htend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α ∧ α ≤ 1 / 2 ∧ F α < 2 * ε := by
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      htend (Iio_mem_nhds hF0)] with α hα0 hαIoc hαlt
    exact ⟨hα0, hαIoc.2, hαlt⟩
  obtain ⟨α, hα0, hα_le, hα_lt⟩ := hev.exists
  exact ⟨α, hα0, hα_le, hα_lt.le⟩

/-- **Kim–Lee Urysohn-type peaking lemma**: let $A \subseteq \Omega \to^{\mathrm{b}} \mathbb{C}$
be a closed unital $\mathbb{C}$-subalgebra, let $U \subseteq \Omega$ be an open neighborhood of
a strong peak point $t_0 \in \Omega$, and let $0 < \varepsilon < 1$. Then there exists
$\varphi \in A$ satisfying $\|\varphi\| = 1$, $\varphi(t_0) = 1$, $\|\varphi(t)\| < \varepsilon$
(in fact bounded by a uniform $r < \varepsilon$) on $U^c$, and
$\|\varphi(t)\| + (1 - \varepsilon)\|1 - \varphi(t)\| \le 1$ for every $t \in \Omega$. -/
theorem urysohn_strongPeak {Ω : Type*} [TopologicalSpace Ω]
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} (hA : IsClosed (A : Set (Ω →ᵇ ℂ)))
    {U : Set Ω} (hU : IsOpen U) {t₀ : Ω} (ht₀U : t₀ ∈ U) (ht₀ : StrongPeakPoint A t₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ φ ∈ A, ‖φ‖ = 1 ∧ φ t₀ = 1 ∧ (∀ t ∈ Uᶜ, ‖φ t‖ < ε) ∧
      (∃ r < ε, ∀ t ∈ Uᶜ, ‖φ t‖ ≤ r) ∧
      ∀ t : Ω, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1 := by
  have : CompleteSpace A := completeSpace_of_isClosed hA
  obtain ⟨g, hgA, hgnorm, hgt₀, r₀, hr₀lt, hr₀⟩ := ht₀.exists_norm_one_apply_one hU ht₀U
  let r₁ : ℝ := max r₀ (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₁_lt : r₁ < 1 := max_lt hr₀lt (by norm_num)
  have hm_tend : Tendsto (fun m : ℕ ↦ r₁ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_pos.le hr₁_lt
  obtain ⟨m, hm1, hm_lt⟩ : ∃ m : ℕ, 1 ≤ m ∧ r₁ ^ m < ε :=
    ((eventually_ge_atTop 1).and (hm_tend (Iio_mem_nhds hε0))).exists
  obtain ⟨α, hα0, hα_half, hα_ineq⟩ := exists_alpha_peak_param hε0
  have hα1 : α < 1 := hα_half.trans_lt (by norm_num)
  let gmA : A := (⟨g, hgA⟩ : A) ^ m
  have hgm_norm : ‖gmA‖ ≤ 1 := by
    calc ‖gmA‖ = ‖g ^ m‖ := rfl
    _ ≤ ‖g‖ ^ m := norm_pow_le' g hm1
    _ = 1 := by rw [hgnorm, one_pow]
  let term : ℕ → A := fun k ↦ (binomialTailCoeff α k : ℂ) • gmA ^ (k + 1)
  have hsum_term : Summable term := by
    refine Summable.of_norm_bounded (summable_binomialTailCoeff hα0 hα1) fun k ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le]
    exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le
      ((norm_pow_le' gmA (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg _) hgm_norm))
  let φA : A := ∑' k : ℕ, term k
  let φ : Ω →ᵇ ℂ := (φA : Ω →ᵇ ℂ)
  have hφ_series : ∀ t : Ω,
      φ t = ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1) := fun t ↦ by
    let ev : A →L[ℂ] ℂ :=
      (BoundedContinuousFunction.evalCLM ℂ t).comp (A.toSubmodule.subtypeL)
    calc φ t = ev φA := rfl
    _ = ∑' k : ℕ, ev (term k) := ev.map_tsum hsum_term
    _ = ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1) :=
          tsum_congr fun k ↦ by
            change ((binomialTailCoeff α k : ℂ) • (g ^ m) ^ (k + 1)) t = _
            simp
  have hφ_closed : ∀ t : Ω, φ t = 1 - (1 - (g t) ^ m) ^ (α : ℂ) := fun t ↦ by
    have hzm : ‖(g t) ^ m‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((g.norm_coe_le_norm t).trans hgnorm.le)
    rw [hφ_series t]
    exact tsum_binomialTail_complex_of_norm_le_one hα0 hα1 hzm
  have hφ_t₀ : φ t₀ = 1 := by
    rw [hφ_closed t₀, hgt₀, one_pow, sub_self,
      Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0.ne'), sub_zero]
  have hφ_bound : ∀ (t : Ω) (b : ℝ), 0 ≤ b → b ≤ 1 → ‖(g t) ^ m‖ ≤ b → ‖φ t‖ ≤ b := by
    intro t b hb0 hb1 hgt_pow
    have hzt_sum : Summable (fun k : ℕ ↦
        (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1)) := by
      refine Summable.of_norm_bounded (summable_binomialTailCoeff hα0 hα1) fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le,
        norm_pow]
      exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le
        (pow_le_one₀ (norm_nonneg _) (hgt_pow.trans hb1))
    rw [hφ_series t]
    calc ‖∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hzt_sum.norm
    _ ≤ ∑' k : ℕ, binomialTailCoeff α k * b := by
          refine hzt_sum.norm.tsum_le_tsum (fun k ↦ ?_)
            ((summable_binomialTailCoeff hα0 hα1).mul_right _)
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le, norm_pow]
          refine mul_le_mul_of_nonneg_left ?_ (binomialTailCoeff_pos hα0 hα1 k).le
          calc ‖(g t) ^ m‖ ^ (k + 1) ≤ b ^ (k + 1) :=
                pow_le_pow_left₀ (norm_nonneg _) hgt_pow (k + 1)
          _ ≤ b ^ 1 := pow_le_pow_of_le_one hb0 hb1 (Nat.succ_pos k)
          _ = b := pow_one _
    _ = (∑' k : ℕ, binomialTailCoeff α k) * b := tsum_mul_right
    _ = b := by rw [tsum_binomialTailCoeff hα0 hα1, one_mul]
  have hφ_norm : ‖φ‖ = 1 := by
    refine le_antisymm ((φ.norm_le zero_le_one).mpr fun t ↦ hφ_bound t 1 zero_le_one le_rfl ?_) ?_
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((g.norm_coe_le_norm t).trans hgnorm.le)
    · calc (1 : ℝ) = ‖φ t₀‖ := by rw [hφ_t₀, norm_one]
      _ ≤ ‖φ‖ := φ.norm_coe_le_norm t₀
  have hφ_out : ∀ t ∈ Uᶜ, ‖φ t‖ ≤ r₁ ^ m := fun t ht ↦
    hφ_bound t (r₁ ^ m) (pow_nonneg hr₁_pos.le m) (hm_lt.le.trans hε1.le)
      (by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hr₀ t ht).trans (le_max_left _ _)) m)
  have hφ_ineq : ∀ t : Ω, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1 := by
    intro t
    rw [hφ_closed t]
    set z : ℂ := (g t) ^ m
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((g.norm_coe_le_norm t).trans hgnorm.le)
    by_cases hz1 : z = 1
    · have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
      rw [hz1, sub_self, Complex.zero_cpow hαc, sub_zero, sub_self, norm_one, norm_zero,
        mul_zero, add_zero]
    · let w : ℂ := 1 - z
      have hw_re : 0 < w.re := by
        simpa [w, Complex.sub_re, Complex.one_re, sub_pos] using
          re_lt_one_of_norm_le_one_of_ne_one hz_norm hz1
      have hw_norm_le : ‖w‖ ≤ 2 := by
        calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ ≤ 1 + 1 := by rw [norm_one]; exact add_le_add le_rfl hz_norm
        _ = 2 := by norm_num
      have hw_arg : |w.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
      have hcos_le : Real.cos (α * Real.pi / 2) ≤ Real.cos (w.arg * α) := by
        rw [← Real.cos_abs (w.arg * α)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
        · have : α * Real.pi / 2 ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        · rw [abs_mul, abs_of_pos hα0]
          calc |w.arg| * α ≤ (Real.pi / 2) * α := mul_le_mul_of_nonneg_right hw_arg.le hα0.le
          _ = α * Real.pi / 2 := by ring
      let u : ℝ := ‖w ^ (α : ℂ)‖
      have hu_eq : u = ‖w‖ ^ α := Complex.norm_cpow_real w α
      have hu_le : u ≤ (2 : ℝ) ^ α :=
        hu_eq ▸ Real.rpow_le_rpow (norm_nonneg _) hw_norm_le hα0.le
      have hcos_ge0 : 0 ≤ 1 - Real.cos (α * Real.pi / 2) := sub_nonneg.mpr (Real.cos_le_one _)
      have h2α_bound : (2 : ℝ) ^ α * (2 - ε) ≤ 2 := by nlinarith [hα_ineq]
      have h1εu_le : (1 - ε) * u ≤ 1 := by
        have hpos2ε : 0 < 2 - ε := by linarith
        have h2α_le : (2 : ℝ) ^ α ≤ 2 / (2 - ε) := (le_div_iff₀ hpos2ε).mpr h2α_bound
        calc (1 - ε) * u ≤ (1 - ε) * (2 : ℝ) ^ α := by gcongr
        _ ≤ (1 - ε) * (2 / (2 - ε)) := by gcongr
        _ ≤ 1 := by rw [mul_div_assoc', div_le_one hpos2ε]; linarith
      have hre_pow : (w ^ (α : ℂ)).re = u * Real.cos (w.arg * α) := by
        rw [Complex.cpow_ofReal_re, hu_eq]
      have hsq_lhs : ‖1 - w ^ (α : ℂ)‖ ^ 2 = 1 - 2 * u * Real.cos (w.arg * α) + u ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hnormSq_u : (w ^ (α : ℂ)).re * (w ^ (α : ℂ)).re +
            (w ^ (α : ℂ)).im * (w ^ (α : ℂ)).im = u ^ 2 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        linear_combination hnormSq_u - 2 * hre_pow
      have hsq_diff : (1 - (1 - ε) * u) ^ 2 - ‖1 - w ^ (α : ℂ)‖ ^ 2 =
          u * (2 * ε - 2 * (1 - Real.cos (w.arg * α)) - u * ε * (2 - ε)) := by
        rw [hsq_lhs]; ring
      have hbracket : 0 ≤ 2 * ε - 2 * (1 - Real.cos (w.arg * α)) - u * ε * (2 - ε) := by
        have hε2 : 0 < ε * (2 - ε) := mul_pos hε0 (by linarith)
        have h1 : 1 - Real.cos (w.arg * α) ≤ 1 - Real.cos (α * Real.pi / 2) := by linarith
        have h2 : u * (ε * (2 - ε)) ≤ (2 : ℝ) ^ α * (ε * (2 - ε)) :=
          mul_le_mul_of_nonneg_right hu_le hε2.le
        linarith
      have hsq_le : ‖1 - w ^ (α : ℂ)‖ ^ 2 ≤ (1 - (1 - ε) * u) ^ 2 := by
        have := mul_nonneg (norm_nonneg (w ^ (α : ℂ))) hbracket
        linarith [hsq_diff]
      have hle_rhs : ‖1 - w ^ (α : ℂ)‖ ≤ 1 - (1 - ε) * u := by
        nlinarith [sq_nonneg (‖1 - w ^ (α : ℂ)‖ - (1 - (1 - ε) * u)),
          norm_nonneg (1 - w ^ (α : ℂ)), sub_nonneg.mpr h1εu_le]
      rw [show 1 - (1 - w ^ (α : ℂ)) = w ^ (α : ℂ) by ring]
      change ‖1 - w ^ (α : ℂ)‖ + (1 - ε) * u ≤ 1
      linarith
  exact ⟨φ, φA.property, hφ_norm, hφ_t₀, fun t ht ↦ (hφ_out t ht).trans_lt hm_lt,
    ⟨r₁ ^ m, hm_lt, hφ_out⟩, hφ_ineq⟩

/-- Compact version of the Kim–Lee Urysohn-type peaking lemma for any closed unital
$\mathbb{C}$-subalgebra $A \subseteq C(K, \mathbb{C})$ on a compact space $K$. -/
theorem urysohn_strongPeak_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsClosed (A : Set C(K, ℂ)))
    {U : Set K} (hU : IsOpen U) {t₀ : K} (ht₀U : t₀ ∈ U)
    (ht₀ : StrongPeakPointCompact A t₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ φ ∈ A, ‖φ‖ = 1 ∧ φ t₀ = 1 ∧ (∀ t ∈ Uᶜ, ‖φ t‖ < ε) ∧
      (∃ r < ε, ∀ t ∈ Uᶜ, ‖φ t‖ ≤ r) ∧
      ∀ t : K, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1 := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℂ
  let A' : Subalgebra ℂ (K →ᵇ ℂ) := A.map (continuousMapAlgEquivBounded K).toAlgHom
  have hA' : IsClosed (A' : Set (K →ᵇ ℂ)) := by
    have himg : (A' : Set (K →ᵇ ℂ)) = e '' (A : Set C(K, ℂ)) := by
      ext f
      simp only [A', SetLike.mem_coe, Subalgebra.mem_map, Set.mem_image]
      constructor <;> rintro ⟨g, hg, rfl⟩ <;> exact ⟨g, hg, by rfl⟩
    rw [himg]
    exact e.toHomeomorph.isClosed_image.mpr hA
  have ht₀' : StrongPeakPoint A' t₀ :=
    (strongPeakPointCompact_iff_strongPeakPoint A t₀).mp ht₀
  obtain ⟨φ', ⟨φ, hφA, rfl⟩, hφnorm, hφt₀, hφlt, ⟨r, hr, hφle⟩, hineq⟩ :=
    urysohn_strongPeak hA' hU ht₀U ht₀' hε0 hε1
  exact ⟨φ, hφA, hφnorm, hφt₀, hφlt, ⟨r, hr, hφle⟩, hineq⟩

end StrongPeak

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem not_finiteDimensional_polynomial : ¬ FiniteDimensional ℂ (Polynomial ℂ) := by
  intro hfin
  have hli : LinearIndependent ℂ (fun i : Fin (Module.finrank ℂ (Polynomial ℂ) + 1) ↦
      (Polynomial.X : Polynomial ℂ) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (i : ℕ)) hc
    simpa [Polynomial.coeff_X_pow, Fin.val_inj] using hcoeff
  have hle := hli.fintype_card_le_finrank
  simp at hle

/-- The canonical coordinate inclusion $t \mapsto (t : \mathbb{C})$ on the unit interval $[0, 1]$,
as an element of $C(\mathrm{unitInterval}, \mathbb{C})$. -/
def idUnitIntervalComplex : C(unitInterval, ℂ) where
  toFun t := ((t : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp continuous_subtypeVal

/-- Definitional equality for `FunctionAlgebra.idUnitIntervalComplex`. -/
theorem idUnitIntervalComplex_def (t : unitInterval) :
    idUnitIntervalComplex t = ((t : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `FunctionAlgebra.idUnitIntervalComplex`. -/
@[simp, grind =]
theorem idUnitIntervalComplex_apply (t : unitInterval) :
    idUnitIntervalComplex t = ((t : ℝ) : ℂ) := by
  rfl

/-- The full continuous function algebra $C([0, 1], \mathbb{C})$ is a uniform algebra. -/
theorem isUniformAlgebra_top_unitInterval :
    IsUniformAlgebra (⊤ : Subalgebra ℂ C(unitInterval, ℂ)) := by
  rw [isUniformAlgebra_iff]
  refine ⟨isClosed_univ, fun x y hxy ↦ ?_⟩
  refine ⟨idUnitIntervalComplex, ⟨idUnitIntervalComplex, trivial, rfl⟩, ?_⟩
  simp only [idUnitIntervalComplex_apply, ne_eq, Complex.ofReal_inj]
  exact Subtype.coe_ne_coe.mpr hxy

/-- Polynomial evaluation on $[0, 1]$ is injective, so $C([0, 1], \mathbb{C})$ is
infinite-dimensional. -/
theorem not_finiteDimensional_top_unitInterval :
    ¬ FiniteDimensional ℂ (⊤ : Subalgebra ℂ C(unitInterval, ℂ)) := by
  intro hfin
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) idUnitIntervalComplex) := by
    refine (injective_iff_map_eq_zero
      (Polynomial.aeval (R := ℂ) idUnitIntervalComplex).toAddMonoidHom).mpr fun p hp ↦ ?_
    have hroots : Set.range (fun t : unitInterval ↦ ((t : ℝ) : ℂ)) ⊆ {z : ℂ | p.IsRoot z} := by
      rintro z ⟨t, rfl⟩
      change p.eval ((t : ℝ) : ℂ) = 0
      have heval := congrArg (ContinuousMap.evalAlgHom ℂ ℂ t) hp
      change (ContinuousMap.evalAlgHom ℂ ℂ t)
        (Polynomial.aeval idUnitIntervalComplex p) = 0 at heval
      rw [← Polynomial.aeval_algHom_apply] at heval
      simpa [Polynomial.coe_aeval_eq_eval] using heval
    have hinf_unit : Infinite unitInterval :=
      Set.infinite_coe_iff.mpr (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1))
    have hinj_t : Function.Injective (fun t : unitInterval ↦ ((t : ℝ) : ℂ)) :=
      Complex.ofReal_injective.comp Subtype.val_injective
    exact Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.infinite_range_of_injective hinj_t).mono hroots)
  let evalSub : Polynomial ℂ →ₗ[ℂ] (⊤ : Subalgebra ℂ C(unitInterval, ℂ)) :=
    { toFun := fun p ↦ ⟨Polynomial.aeval idUnitIntervalComplex p, trivial⟩
      map_add' := fun p q ↦ by ext t; simp [map_add]
      map_smul' := fun c p ↦ by ext t; simp [map_smul] }
  exact not_finiteDimensional_polynomial
    (Module.Finite.of_injective evalSub fun p q hpq ↦ hinj (congrArg Subtype.val hpq))

/-- The full space $C_0([0, 1], \mathbb{C})$ is somewhat regular (`IsSomewhatRegular`). -/
theorem isSomewhatRegular_top_unitInterval :
    IsSomewhatRegular (⊤ : Submodule ℂ C₀(unitInterval, ℂ)) := by
  intro V hV ⟨x₀, hx₀⟩ ε _ _
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let fC : C(unitInterval, ℂ) :=
    { toFun := fun t ↦ ((max (1 - dist t x₀ / r) 0 : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        ((continuous_const.sub ((continuous_id.dist continuous_const).div_const r)).max
          continuous_const) }
  let f : C₀(unitInterval, ℂ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty fC
  have hfx₀ : f x₀ = 1 := by
    change ((max (1 - dist x₀ x₀ / r) 0 : ℝ) : ℂ) = 1
    simp
  have hfnorm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
      intro t
      have h0 : 0 ≤ max (1 - dist t x₀ / r) 0 := le_max_right _ _
      have h1 : max (1 - dist t x₀ / r) 0 ≤ 1 :=
        max_le (sub_le_self 1 (div_nonneg dist_nonneg hrpos.le)) zero_le_one
      change ‖((max (1 - dist t x₀ / r) 0 : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
      exact h1
    · calc (1 : ℝ) = ‖f x₀‖ := by rw [hfx₀, norm_one]
      _ ≤ ‖f‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm f x₀
  refine ⟨f, trivial, hfnorm, fun x hx ↦ ?_⟩
  have hdist : r ≤ dist x x₀ := by
    by_contra hlt
    push Not at hlt
    exact hx (hrball hlt)
  have hle0 : 1 - dist x x₀ / r ≤ 0 := by rw [sub_nonpos, one_le_div hrpos]; exact hdist
  have hfx0 : f x = 0 := by
    change ((max (1 - dist x x₀ / r) 0 : ℝ) : ℂ) = 0
    simp [max_eq_right hle0]
  rw [hfx0, norm_zero]
  positivity

/-- Every point of $[0, 1]$ is a strong peak point of $C([0, 1], \mathbb{C})$. -/
theorem strongPeakPointCompact_top_unitInterval (t₀ : unitInterval) :
    StrongPeakPointCompact (⊤ : Subalgebra ℂ C(unitInterval, ℂ)) t₀ := by
  let f : C(unitInterval, ℂ) :=
    { toFun := fun t ↦ ((1 - ((t : ℝ) - (t₀ : ℝ)) ^ 2 / 2 : ℝ) : ℂ)
      continuous_toFun := by fun_prop }
  have hf_bounds : ∀ t : unitInterval, (1 / 2 : ℝ) ≤ 1 - ((t : ℝ) - (t₀ : ℝ)) ^ 2 / 2 ∧
      1 - ((t : ℝ) - (t₀ : ℝ)) ^ 2 / 2 ≤ 1 := fun t ↦ by
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have ht₀0 : 0 ≤ (t₀ : ℝ) := t₀.property.1
    have ht₀1 : (t₀ : ℝ) ≤ 1 := t₀.property.2
    have hsq0 : 0 ≤ ((t : ℝ) - (t₀ : ℝ)) ^ 2 := sq_nonneg _
    have hsq1 : ((t : ℝ) - (t₀ : ℝ)) ^ 2 ≤ 1 := by nlinarith
    constructor <;> linarith
  have hfnorm_pt : ∀ t : unitInterval, ‖f t‖ = 1 - ((t : ℝ) - (t₀ : ℝ)) ^ 2 / 2 := fun t ↦ by
    change ‖((1 - ((t : ℝ) - (t₀ : ℝ)) ^ 2 / 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(hf_bounds t).1])]
  have hft₀ : f t₀ = 1 := by
    change ((1 - ((t₀ : ℝ) - (t₀ : ℝ)) ^ 2 / 2 : ℝ) : ℂ) = 1
    simp
  have hfnorm : ‖f‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
    · rw [hfnorm_pt t]; exact (hf_bounds t).2
    · calc (1 : ℝ) = ‖f t₀‖ := by rw [hft₀, norm_one]
      _ ≤ ‖f‖ := f.norm_coe_le_norm t₀
  have hfne : f ≠ 0 := fun h ↦ by
    have h1 : f t₀ = 0 := congrArg (fun g : C(unitInterval, ℂ) ↦ g t₀) h
    rw [hft₀] at h1
    exact one_ne_zero h1
  refine ⟨f, trivial, hfne, by rw [hft₀, norm_one, hfnorm], fun U hU ht₀U ↦ ?_⟩
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀U
  let δ₁ : ℝ := min δ 1
  have hδ₁pos : 0 < δ₁ := lt_min hδpos zero_lt_one
  refine ⟨1 - δ₁ ^ 2 / 2, by rw [hfnorm]; nlinarith [sq_pos_of_pos hδ₁pos], fun t ht ↦ ?_⟩
  have hdist : δ₁ ≤ dist t t₀ :=
    (min_le_left δ 1).trans (le_of_not_gt fun hlt ↦ ht (hball hlt))
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  have hsq : δ₁ ^ 2 ≤ ((t : ℝ) - (t₀ : ℝ)) ^ 2 := by
    have : |((t : ℝ) - (t₀ : ℝ))| ^ 2 = ((t : ℝ) - (t₀ : ℝ)) ^ 2 := sq_abs _
    rw [← this]
    exact pow_le_pow_left₀ hδ₁pos.le hdist 2
  rw [hfnorm_pt t]
  linarith

/-- In particular, $1 \in [0, 1]$ is a strong peak point of $C([0, 1], \mathbb{C})$. -/
theorem strongPeakPointCompact_one_top_unitInterval :
    StrongPeakPointCompact (⊤ : Subalgebra ℂ C(unitInterval, ℂ)) 1 :=
  strongPeakPointCompact_top_unitInterval 1

/-- The coordinate inclusion $z \mapsto z$ on the closed unit disk
$\overline{\mathbb{D}} = \mathrm{closedBall}(0, 1) \subseteq \mathbb{C}$, as a bounded
continuous function. -/
def coordClosedUnitDisk : Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z : Metric.closedBall (0 : ℂ) 1 ↦ (z : ℂ))
    continuous_subtypeVal 1 fun z ↦ mem_closedBall_zero_iff.mp z.property

/-- Definitional formula for `FunctionAlgebra.coordClosedUnitDisk`. -/
theorem coordClosedUnitDisk_def (z : Metric.closedBall (0 : ℂ) 1) :
    coordClosedUnitDisk z = (z : ℂ) := by
  rfl

/-- Pointwise evaluation of `FunctionAlgebra.coordClosedUnitDisk`. -/
@[simp, grind =]
theorem coordClosedUnitDisk_apply (z : Metric.closedBall (0 : ℂ) 1) :
    coordClosedUnitDisk z = (z : ℂ) := by
  rfl

/-- The subalgebra $\mathbb{C}[z]$ of polynomial functions restricted to the closed unit disk
$\overline{\mathbb{D}} \subseteq \mathbb{C}$, inside
$\overline{\mathbb{D}} \to^{\mathrm{b}} \mathbb{C}$. -/
def diskPolynomialSubalgebra : Subalgebra ℂ (Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ) :=
  (Polynomial.aeval coordClosedUnitDisk).range

/-- Definitional formula for `FunctionAlgebra.diskPolynomialSubalgebra`. -/
theorem diskPolynomialSubalgebra_def :
    diskPolynomialSubalgebra = (Polynomial.aeval coordClosedUnitDisk).range := by
  rfl

/-- Membership characterization for `FunctionAlgebra.diskPolynomialSubalgebra`. -/
@[simp, grind =]
theorem mem_diskPolynomialSubalgebra_iff (f : Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ) :
    f ∈ diskPolynomialSubalgebra ↔
      ∃ p : Polynomial ℂ, Polynomial.aeval coordClosedUnitDisk p = f :=
  Iff.rfl

/-- `FunctionAlgebra.diskPolynomialSubalgebra` separates points of the closed unit disk. -/
theorem diskPolynomialSubalgebra_separatesPoints :
    ∀ x y : Metric.closedBall (0 : ℂ) 1, x ≠ y →
      ∃ f ∈ diskPolynomialSubalgebra, f x ≠ f y := fun x y hxy ↦
  ⟨coordClosedUnitDisk, ⟨Polynomial.X, by simp⟩, Subtype.coe_ne_coe.mpr hxy⟩

private theorem aeval_coordClosedUnitDisk_injective :
    Function.Injective (Polynomial.aeval (R := ℂ) coordClosedUnitDisk) := by
  refine (injective_iff_map_eq_zero
    (Polynomial.aeval (R := ℂ) coordClosedUnitDisk).toAddMonoidHom).mpr fun p hp ↦ ?_
  have hroots : Set.range (fun z : Metric.closedBall (0 : ℂ) 1 ↦ (z : ℂ)) ⊆
      {w : ℂ | p.IsRoot w} := by
    rintro w ⟨z, rfl⟩
    change p.eval (z : ℂ) = 0
    have heval := congrArg (fun f : Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ ↦ f z) hp
    let ev : (Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ) →ₐ[ℂ] ℂ :=
      { toFun := fun f ↦ f z
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hev : ev (Polynomial.aeval coordClosedUnitDisk p) = 0 := heval
    have hevz : ev coordClosedUnitDisk = (z : ℂ) := coordClosedUnitDisk_apply z
    rw [← Polynomial.aeval_algHom_apply, hevz, Polynomial.coe_aeval_eq_eval] at hev
    exact hev
  have hinf_icc : Infinite (Set.Icc (0 : ℝ) 1) :=
    Set.infinite_coe_iff.mpr (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1))
  let ι : Set.Icc (0 : ℝ) 1 → Metric.closedBall (0 : ℂ) 1 :=
    fun t ↦ ⟨((t : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg t.property.1]
      exact t.property.2⟩
  have hinf_disk : Infinite (Metric.closedBall (0 : ℂ) 1) :=
    Infinite.of_injective ι fun _ _ h ↦
      Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
  exact Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.infinite_range_of_injective Subtype.val_injective).mono hroots)

/-- `FunctionAlgebra.diskPolynomialSubalgebra` is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_diskPolynomialSubalgebra :
    ¬ FiniteDimensional ℂ diskPolynomialSubalgebra := by
  intro hfin
  let e : Polynomial ℂ ≃ₐ[ℂ] diskPolynomialSubalgebra :=
    AlgEquiv.ofInjective (Polynomial.aeval coordClosedUnitDisk)
      aeval_coordClosedUnitDisk_injective
  exact not_finiteDimensional_polynomial (Module.Finite.equiv e.symm.toLinearEquiv)

/-- `FunctionAlgebra.diskPolynomialSubalgebra` is not norm-closed in
$\overline{\mathbb{D}} \to^{\mathrm{b}} \mathbb{C}$, because the geometric series
$\sum_{n=0}^{\infty} (z / 2)^n$ converges uniformly on $\overline{\mathbb{D}}$ to
$(1 - z / 2)^{-1}$, which is not a polynomial. -/
theorem not_isClosed_diskPolynomialSubalgebra :
    ¬ IsClosed (diskPolynomialSubalgebra : Set (Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ)) := by
  intro hclosed
  let r : Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ := (2 : ℂ)⁻¹ • coordClosedUnitDisk
  have hr_norm : ‖r‖ ≤ (1 / 2 : ℝ) := by
    refine (r.norm_le (by norm_num)).mpr fun z ↦ ?_
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    simp only [r, smul_apply, coordClosedUnitDisk_apply, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_ofNat]
    linarith
  have hne : ∀ z : Metric.closedBall (0 : ℂ) 1, 1 - (z : ℂ) / 2 ≠ 0 := fun z h0 ↦ by
    have hz_norm : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have h1 : ‖(z : ℂ) / 2‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_div, Complex.norm_ofNat] at h1
    linarith
  let g : Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ (1 - (z : ℂ) / 2)⁻¹)
      (Continuous.inv₀ (by fun_prop) hne) 2 fun z ↦ by
        have hz_norm : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
        have htri : ‖(1 : ℂ)‖ - ‖(z : ℂ) / 2‖ ≤ ‖1 - (z : ℂ) / 2‖ := norm_sub_norm_le 1 _
        rw [norm_one, norm_div, Complex.norm_ofNat] at htri
        rw [norm_inv]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hgr : g * (1 - r) = 1 := by
    ext z
    change (1 - (z : ℂ) / 2)⁻¹ * (1 - (2 : ℂ)⁻¹ * (z : ℂ)) = 1
    rw [mul_comm (2 : ℂ)⁻¹ (z : ℂ), ← div_eq_mul_inv]
    exact inv_mul_cancel₀ (hne z)
  let s : ℕ → Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ := fun n ↦ ∑ k ∈ Finset.range n, r ^ k
  have hs_mem : ∀ n : ℕ, s n ∈ diskPolynomialSubalgebra := fun n ↦
    Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.pow_mem _
      (Subalgebra.smul_mem _ ((mem_diskPolynomialSubalgebra_iff _).mpr
        ⟨Polynomial.X, by simp⟩) (2 : ℂ)⁻¹) k
  have hgeom : ∀ n : ℕ, s n - g = -(g * r ^ n) := fun n ↦ by
    have hmul : (1 - r) * s n = 1 - r ^ n := by
      rw [← neg_sub r 1, neg_mul (r - 1), mul_geom_sum r n, neg_sub]
    calc s n - g = g * ((1 - r) * s n) - g * 1 := by rw [← mul_assoc, hgr, one_mul, mul_one]
    _ = g * (1 - r ^ n) - g * 1 := by rw [hmul]
    _ = -(g * r ^ n) := by rw [mul_sub, mul_one]; abel
  have htend : Tendsto s atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ ‖g‖ * (1 / 2 : ℝ) ^ n) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ?_
    · rw [hgeom n, norm_neg]
      by_cases hn : n = 0
      · subst hn
        rw [pow_zero, mul_one, pow_zero, mul_one]
      · calc ‖g * r ^ n‖ ≤ ‖g‖ * ‖r ^ n‖ := norm_mul_le g (r ^ n)
        _ ≤ ‖g‖ * ‖r‖ ^ n := by gcongr; exact norm_pow_le' r (Nat.pos_of_ne_zero hn)
        _ ≤ ‖g‖ * (1 / 2 : ℝ) ^ n := by gcongr
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul ‖g‖
  obtain ⟨q, hq⟩ := (mem_diskPolynomialSubalgebra_iff g).mp
    (hclosed.mem_of_tendsto htend (Eventually.of_forall hs_mem))
  have hr_poly : Polynomial.aeval coordClosedUnitDisk
      ((1 : Polynomial ℂ) - Polynomial.C (2 : ℂ)⁻¹ * Polynomial.X) = 1 - r := by
    simp [r, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one]
  have hq_unit : q * ((1 : Polynomial ℂ) - Polynomial.C (2 : ℂ)⁻¹ * Polynomial.X) = 1 := by
    apply aeval_coordClosedUnitDisk_injective
    rw [map_mul, hq, hr_poly, hgr, map_one]
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp
    (isUnit_iff_exists_inv.mpr ⟨q, mul_comm q _ ▸ hq_unit⟩)
  have hdeg := congrArg Polynomial.natDegree hc
  rw [Polynomial.natDegree_C] at hdeg
  have hdeg_rhs : ((1 : Polynomial ℂ) - Polynomial.C (2 : ℂ)⁻¹ * Polynomial.X).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm, ← neg_mul, ← Polynomial.C_neg, ← Polynomial.C_1,
      Polynomial.natDegree_linear (by norm_num)]
  omega

/-- Consequently, `FunctionAlgebra.diskPolynomialSubalgebra` is not a function algebra. -/
theorem not_isFunctionAlgebra_diskPolynomialSubalgebra :
    ¬ IsFunctionAlgebra diskPolynomialSubalgebra := fun h ↦
  not_isClosed_diskPolynomialSubalgebra h.isClosed

/-- Even though `FunctionAlgebra.diskPolynomialSubalgebra` is not closed, $1$ in the closed unit
disk is a strong peak point of `FunctionAlgebra.diskPolynomialSubalgebra`, witnessed by the
polynomial $(1 + z) / 2$. -/
theorem strongPeakPoint_one_diskPolynomialSubalgebra :
    StrongPeakPoint diskPolynomialSubalgebra
      ⟨(1 : ℂ), mem_closedBall_zero_iff.mpr (by norm_num)⟩ := by
  let z₀ : Metric.closedBall (0 : ℂ) 1 := ⟨(1 : ℂ), mem_closedBall_zero_iff.mpr (by norm_num)⟩
  let f : Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ := (2 : ℂ)⁻¹ • (1 + coordClosedUnitDisk)
  have hf_mem : f ∈ diskPolynomialSubalgebra :=
    Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
      ((mem_diskPolynomialSubalgebra_iff _).mpr ⟨Polynomial.X, by simp⟩)) _
  have hfz₀ : f z₀ = 1 := by
    simp only [f, z₀, smul_apply, add_apply, one_apply, coordClosedUnitDisk_apply, smul_eq_mul]
    norm_num
  have hfle1 : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z ↦ by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    simp only [f, smul_apply, add_apply, one_apply, coordClosedUnitDisk_apply, smul_eq_mul,
      norm_mul, norm_inv, Complex.norm_ofNat]
    have htri : ‖(1 : ℂ) + (z : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le 1 (z : ℂ)
    rw [norm_one] at htri
    linarith
  have hfnorm : ‖f‖ = 1 := by
    refine le_antisymm ((f.norm_le zero_le_one).mpr hfle1) ?_
    calc (1 : ℝ) = ‖f z₀‖ := by rw [hfz₀, norm_one]
    _ ≤ ‖f‖ := f.norm_coe_le_norm z₀
  have hfne : f ≠ 0 := fun h ↦ by
    have h1 : f z₀ = 0 := congrArg (fun g : Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ ↦ g z₀) h
    rw [hfz₀] at h1
    exact one_ne_zero h1
  refine ⟨f, hf_mem, hfne, by rw [hfz₀, norm_one, hfnorm], fun U hU hz₀U ↦ ?_⟩
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀U
  let δ₁ : ℝ := min δ 1
  have hδ₁pos : 0 < δ₁ := lt_min hδpos zero_lt_one
  have hδ₁le : δ₁ ≤ 1 := min_le_right _ _
  let r : ℝ := Real.sqrt (1 - δ₁ ^ 2 / 4)
  have hr_lt1 : r < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith [sq_pos_of_pos hδ₁pos]
  refine ⟨r, by rw [hfnorm]; exact hr_lt1, fun z hz ↦ ?_⟩
  have hdist : δ₁ ≤ dist z z₀ :=
    (min_le_left δ 1).trans (le_of_not_gt fun hlt ↦ hz (hball hlt))
  have hdiff_ge : δ₁ ≤ ‖(1 : ℂ) - (z : ℂ)‖ := by
    rw [Subtype.dist_eq, Complex.dist_eq, norm_sub_rev] at hdist
    exact hdist
  have hpara : ‖(1 : ℂ) + (z : ℂ)‖ ^ 2 + ‖(1 : ℂ) - (z : ℂ)‖ ^ 2 =
      2 * (1 + ‖(z : ℂ)‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, Complex.sub_re, Complex.sub_im]
    ring
  have hz_norm : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  have hfz_sq : ‖f z‖ ^ 2 ≤ 1 - δ₁ ^ 2 / 4 := by
    have hfz_eq : ‖f z‖ = ‖(1 : ℂ) + (z : ℂ)‖ / 2 := by
      simp only [f, smul_apply, add_apply, one_apply, coordClosedUnitDisk_apply, smul_eq_mul,
        norm_mul, norm_inv, Complex.norm_ofNat]
      ring
    rw [hfz_eq, div_pow]
    have hsum_sq : ‖(1 : ℂ) + (z : ℂ)‖ ^ 2 ≤ 4 - δ₁ ^ 2 := by
      nlinarith [pow_le_pow_left₀ hδ₁pos.le hdiff_ge 2,
        pow_le_pow_left₀ (norm_nonneg (z : ℂ)) hz_norm 2]
    linarith
  have hr_sq : r ^ 2 = 1 - δ₁ ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  nlinarith [sq_nonneg (‖f z‖ - r), norm_nonneg (f z), Real.sqrt_nonneg (1 - δ₁ ^ 2 / 4)]

end Witnesses

end FunctionAlgebra

end
