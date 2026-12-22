module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Topology.Connected.CellLike
public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.TotallyNormal
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HomotopyEquiv.PathComponent

/-!
# Homology Manifolds, Homotopy Negligibility, and Uniform Local Contractibility

Theory (under standard Lean axioms) of homotopy negligible subsets, singular local homology interior
and boundary points, homology manifolds with and without boundary, and uniform local contractibility
of metric spaces and map fibers.

## Main declarations

- `PaperLib.ContinuousMap.IsHomotopyEquiv`, `PaperLib.TopologicalSpace.IsHomotopyNegligible`,
  `PaperLib.TopologicalSpace.isHomotopyNegligible_empty`,
  `PaperLib.TopologicalSpace.IsHomotopyNegligible.inter_open`,
  `PaperLib.TopologicalSpace.isHomotopyNegligible_singleton_zero_Ici`,
  `PaperLib.TopologicalSpace.not_isHomotopyNegligible_singleton_zero_real`.
- `PaperLib.TopologicalSpace.IsHomologyInteriorPoint`,
  `PaperLib.TopologicalSpace.IsHomologyBoundaryPoint`,
  `PaperLib.TopologicalSpace.homologyBoundary`, `PaperLib.TopologicalSpace.IsHomologyManifold`,
  `PaperLib.TopologicalSpace.IsHomologyManifoldWithBoundary`,
  `PaperLib.TopologicalSpace.IsHomologicallyLocallyConnected`,
  `PaperLib.TopologicalSpace.isHomologyManifold_of_chartedSpace`,
  `PaperLib.TopologicalSpace.homologyBoundary_eq_boundary_of_chartedSpace_euclideanHalfSpace`,
  `PaperLib.TopologicalSpace.isHomologyManifoldWithBoundary_of_chartedSpace_euclideanHalfSpace`.
- `PaperLib.Metric.IsContractibilityFunction`, `PaperLib.Metric.IsNullhomotopicIn`,
  `PaperLib.Metric.IsUniformlyLocallyContractibleWith`,
  `PaperLib.Metric.HasUniformlyLocallyContractibleFibers`,
  `PaperLib.Metric.isUniformlyLocallyContractibleWith_id_of_isCATZeroSpace`,
  `PaperLib.Metric.hasUniformlyLocallyContractibleFibers_iff_uniform_of_compact`.

## References

* Alexander Lytchak, Koichi Nagano, Stephan Stadler, *CAT(0) 4-manifolds are Euclidean*,
  arXiv:2109.09438 (2021) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Filter Function Limits Metric Module Set Topology
open scoped ContinuousMap Manifold

universe w

namespace PaperLib

/-! ### 1. Homotopy Equivalences of Maps and Homotopy Negligibility -/

namespace ContinuousMap

/-- A bundled continuous map `f : C(X, Y)` is a homotopy equivalence if there exists `g : C(Y, X)`
with `g ∘ f` homotopic to `id_X` and `f ∘ g` homotopic to `id_Y`. -/
@[expose]
def IsHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), (g.comp f).Homotopic (.id X) ∧ (f.comp g).Homotopic (.id Y)

theorem isHomotopyEquiv_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    IsHomotopyEquiv f =
      (∃ g : C(Y, X), (g.comp f).Homotopic (.id X) ∧ (f.comp g).Homotopic (.id Y)) := rfl

@[grind =]
theorem isHomotopyEquiv_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} :
    IsHomotopyEquiv f ↔
      ∃ g : C(Y, X), (g.comp f).Homotopic (.id X) ∧ (f.comp g).Homotopic (.id Y) := Iff.rfl

/-- `f : C(X, Y)` is a homotopy equivalence iff it is the forward map of some `e : X ≃ₕ Y`. -/
theorem isHomotopyEquiv_iff_exists_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} : IsHomotopyEquiv f ↔ ∃ e : X ≃ₕ Y, e.toFun = f :=
  ⟨fun ⟨g, hl, hr⟩ ↦ ⟨⟨f, g, hl, hr⟩, rfl⟩,
    fun ⟨e, he⟩ ↦ ⟨e.invFun, he ▸ e.left_inv, he ▸ e.right_inv⟩⟩

/-- The identity continuous map is a homotopy equivalence. -/
@[simp]
theorem IsHomotopyEquiv.id (X : Type*) [TopologicalSpace X] :
    IsHomotopyEquiv (_root_.ContinuousMap.id X) := ⟨.id X, .refl _, .refl _⟩

/-- Homotopy equivalences of continuous maps are closed under composition. -/
theorem IsHomotopyEquiv.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} (hg : IsHomotopyEquiv g)
    (hf : IsHomotopyEquiv f) : IsHomotopyEquiv (g.comp f) := by
  obtain ⟨e₁, rfl⟩ := isHomotopyEquiv_iff_exists_homotopyEquiv.mp hf
  obtain ⟨e₂, rfl⟩ := isHomotopyEquiv_iff_exists_homotopyEquiv.mp hg
  exact isHomotopyEquiv_iff_exists_homotopyEquiv.mpr ⟨e₁.trans e₂, rfl⟩

end ContinuousMap

/-- Every homeomorphism `e : X ≃ₜ Y`, viewed as `C(X, Y)`, is a homotopy equivalence. -/
theorem Homeomorph.isHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ContinuousMap.IsHomotopyEquiv e.toContinuousMap :=
  ContinuousMap.isHomotopyEquiv_iff_exists_homotopyEquiv.mpr ⟨e.toHomotopyEquiv, rfl⟩

namespace TopologicalSpace

section HomotopyNegligible

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `A ⊆ X` is *homotopy negligible* in `X` if for every open subset `U ⊆ X`, the
inclusion `↥(U \ A) → ↥U` is a homotopy equivalence. -/
@[expose]
def IsHomotopyNegligible (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U →
    ContinuousMap.IsHomotopyEquiv (_root_.ContinuousMap.inclusion (sdiff_subset : U \ A ⊆ U))

theorem isHomotopyNegligible_def (A : Set X) : IsHomotopyNegligible A =
    (∀ U : Set X, IsOpen U →
      ContinuousMap.IsHomotopyEquiv
        (_root_.ContinuousMap.inclusion (sdiff_subset : U \ A ⊆ U))) := rfl

@[grind =]
theorem isHomotopyNegligible_iff {A : Set X} : IsHomotopyNegligible A ↔
    ∀ U : Set X, IsOpen U →
      ContinuousMap.IsHomotopyEquiv
        (_root_.ContinuousMap.inclusion (sdiff_subset : U \ A ⊆ U)) := Iff.rfl

/-- The empty subset of any topological space is homotopy negligible. -/
@[simp]
theorem isHomotopyNegligible_empty : IsHomotopyNegligible (∅ : Set X) :=
  fun U _ ↦ PaperLib.Homeomorph.isHomotopyEquiv (Homeomorph.setCongr (sdiff_empty : U \ ∅ = U))

/-- Pulling back a homotopy negligible subset along an open embedding yields a homotopy negligible
subset. -/
theorem IsHomotopyNegligible.preimage_of_isOpenEmbedding {A : Set Y}
    (hA : IsHomotopyNegligible A) {j : X → Y} (hj : IsOpenEmbedding j) :
    IsHomotopyNegligible (j ⁻¹' A) := by
  intro U hU
  obtain ⟨e, he⟩ :=
    ContinuousMap.isHomotopyEquiv_iff_exists_homotopyEquiv.mp (hA (j '' U) (hj.isOpenMap U hU))
  let e₁ : ↥(U \ j ⁻¹' A) ≃ₜ ↥(j '' U \ A) :=
    (hj.isEmbedding.homeomorphImage (U \ j ⁻¹' A)).trans (Homeomorph.setCongr image_sdiff_preimage)
  let e₂ : ↥(j '' U) ≃ₜ ↥U := (hj.isEmbedding.homeomorphImage U).symm
  refine ContinuousMap.isHomotopyEquiv_iff_exists_homotopyEquiv.mpr
    ⟨(e₁.toHomotopyEquiv.trans e).trans e₂.toHomotopyEquiv, ?_⟩
  ext x
  have hval : ((e (e₁ x) : ↥(j '' U)) : Y) = j x.val := by rw [he]; rfl
  have h1 : (hj.isEmbedding.homeomorphImage U) (e₂ (e.toFun (e₁ x))) = e.toFun (e₁ x) :=
    (hj.isEmbedding.homeomorphImage U).apply_symm_apply _
  exact hj.injective ((congrArg Subtype.val h1).trans hval)

/-- Restricting a homotopy negligible subset `A ⊆ X` to an open subspace `↥V` preserves homotopy
negligibility. -/
theorem IsHomotopyNegligible.inter_open {A V : Set X} (hA : IsHomotopyNegligible A)
    (hV : IsOpen V) : IsHomotopyNegligible ((Subtype.val : ↥V → X) ⁻¹' A) :=
  hA.preimage_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal

end HomotopyNegligible

end TopologicalSpace

/-- Homeomorphisms preserve and reflect homotopy negligible subsets. -/
theorem Homeomorph.isHomotopyNegligible_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set Y} :
    TopologicalSpace.IsHomotopyNegligible (e ⁻¹' A) ↔ TopologicalSpace.IsHomotopyNegligible A :=
  ⟨fun h ↦ by simpa [preimage_preimage] using h.preimage_of_isOpenEmbedding e.symm.isOpenEmbedding,
    fun h ↦ h.preimage_of_isOpenEmbedding e.isOpenEmbedding⟩

namespace TopologicalSpace

section HomotopyNegligible

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Positive witness: `{0}` is homotopy negligible in `[0, ∞)`. -/
theorem isHomotopyNegligible_singleton_zero_Ici :
    IsHomotopyNegligible ({(⟨0, le_rfl⟩ : Ici (0 : ℝ))} : Set (Ici (0 : ℝ))) := by
  set z₀ : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  intro U hU
  by_cases hz₀ : z₀ ∈ U
  · obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    set ε : ℝ := r / 2
    have hε_pos : 0 < ε := half_pos hr_pos
    have hIcc_sub : ∀ {t : ℝ} (ht0 : 0 ≤ t), t ≤ ε → (⟨t, ht0⟩ : Ici (0 : ℝ)) ∈ U :=
      fun {t} ht0 htε ↦ hball <| by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        exact htε.trans_lt (half_lt_self hr_pos)
    have hnn : ∀ (s : unitInterval) (x : Ici (0 : ℝ)),
        0 ≤ (1 - (s : ℝ)) * x.val + (s : ℝ) * max x.val ε := fun s x ↦
      add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg s) x.property)
        (mul_nonneg s.property.1 (x.property.trans (le_max_left _ _)))
    have hmemU : ∀ (s : unitInterval) (u : ↥U),
        (⟨(1 - (s : ℝ)) * u.val.val + (s : ℝ) * max u.val.val ε, hnn s u.val⟩ : Ici (0 : ℝ)) ∈ U :=
      fun s u ↦ (le_total ε u.val.val).elim
        (fun hge ↦ by
          have heq : (⟨(1 - (s : ℝ)) * u.val.val + (s : ℝ) * max u.val.val ε, hnn s u.val⟩ :
              Ici (0 : ℝ)) = u.val := by ext; simp only [max_eq_left hge]; ring
          rw [heq]; exact u.property)
        (fun hle ↦ hIcc_sub (hnn s u.val) (by
          rw [max_eq_right hle]; nlinarith [s.property.1, unitInterval.one_sub_nonneg s]))
    have hne : ∀ (s : unitInterval) (u : ↥(U \ {z₀})),
        (⟨(1 - (s : ℝ)) * u.val.val + (s : ℝ) * max u.val.val ε, hnn s u.val⟩ : Ici (0 : ℝ)) ≠ z₀ :=
      fun s u h_eq ↦ by
        have hu_pos : 0 < u.val.val :=
            lt_of_le_of_ne u.val.property fun h0 ↦ u.property.2 (Subtype.ext h0.symm)
        have h1 := mul_le_mul_of_nonneg_left (min_le_left u.val.val ε)
            (unitInterval.one_sub_nonneg s)
        have h2 :=
          mul_le_mul_of_nonneg_left ((min_le_right u.val.val ε).trans
              (le_max_right u.val.val ε)) s.property.1
        have hsum : (1 - (s : ℝ)) * min u.val.val ε + (s : ℝ) * min u.val.val ε =
            min u.val.val ε := by ring
        have h0 : (1 - (s : ℝ)) * u.val.val + (s : ℝ) * max u.val.val ε = 0 :=
            congrArg Subtype.val h_eq
        linarith [lt_min hu_pos hε_pos, h1, h2, hsum, h0]
    let g : C(↥U, ↥(U \ {z₀})) :=
      ⟨fun u ↦ ⟨⟨max u.val.val ε, hε_pos.le.trans (le_max_right _ _)⟩,
        ⟨by simpa using hmemU 1 u, fun h_eq ↦ by
          have h0 : max u.val.val ε = 0 := congrArg Subtype.val h_eq
          linarith [le_max_right u.val.val ε, h0]⟩⟩, by fun_prop⟩
    exact ⟨g,
      ContinuousMap.Homotopic.symm ⟨{
        toFun := fun p ↦ ⟨⟨_, hnn p.1 p.2.val⟩, ⟨hmemU p.1 ⟨p.2.val, p.2.property.1⟩, hne p.1 p.2⟩⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun _ ↦ by ext; simp
        map_one_left := fun _ ↦ by ext; simp [g] }⟩,
      ContinuousMap.Homotopic.symm ⟨{
        toFun := fun p ↦ ⟨⟨_, hnn p.1 p.2.val⟩, hmemU p.1 p.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun _ ↦ by ext; simp
        map_one_left := fun _ ↦ by ext; simp [g] }⟩⟩
  · exact PaperLib.Homeomorph.isHomotopyEquiv (Homeomorph.setCongr (sdiff_singleton_eq_self hz₀))

/-- Negative witness: `{0}` is not homotopy negligible in `ℝ`. -/
theorem not_isHomotopyNegligible_singleton_zero_real :
    ¬ IsHomotopyNegligible ({(0 : ℝ)} : Set ℝ) := by
  intro h
  obtain ⟨e, -⟩ :=
    ContinuousMap.isHomotopyEquiv_iff_exists_homotopyEquiv.mp (h univ isOpen_univ)
  have : PathConnectedSpace ↥(univ : Set ℝ) :=
    (Homeomorph.Set.univ ℝ).symm.toHomotopyEquiv.pathConnectedSpace
  have : PathConnectedSpace ↥(univ \ {(0 : ℝ)}) := e.symm.pathConnectedSpace
  let γ := PathConnectedSpace.somePath
    (⟨-1, mem_univ _, by norm_num⟩ : ↥(univ \ {(0 : ℝ)})) ⟨1, mem_univ _, by norm_num⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ (γ (projIcc 0 1 zero_le_one t) : ℝ)) (Icc 0 1) :=
    (continuous_subtypeVal.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (γ (projIcc 0 1 zero_le_one 0) : ℝ)
      (γ (projIcc 0 1 zero_le_one 1) : ℝ) := by
    rw [projIcc_left, projIcc_right]
    change (0 : ℝ) ∈ Icc (γ 0 : ℝ) (γ 1 : ℝ)
    rw [γ.source, γ.target]; norm_num
  obtain ⟨t, _, ht0⟩ := intermediate_value_Icc zero_le_one hcont h0_mem
  exact (γ (projIcc 0 1 zero_le_one t)).property.2 ht0

/-- Non-vacuity witness: `[Nontrivial]` space with a nonempty homotopy negligible subset. -/
theorem exists_nontrivial_isHomotopyNegligible_nonempty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (A : Set X),
      A.Nonempty ∧ IsHomotopyNegligible A :=
  ⟨Ici (0 : ℝ), inferInstance,
    ⟨⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩,
    {⟨0, le_rfl⟩}, singleton_nonempty _, isHomotopyNegligible_singleton_zero_Ici⟩

/-- Non-tautology witness: `[Nontrivial]` space with a non-homotopy-negligible subset. -/
theorem exists_nontrivial_not_isHomotopyNegligible :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (A : Set X),
      ¬ IsHomotopyNegligible A :=
  ⟨ℝ, inferInstance, inferInstance, {0}, not_isHomotopyNegligible_singleton_zero_real⟩

end HomotopyNegligible

/-! ### 2. Homology Manifolds, Homology Boundaries, and Topological Manifolds -/

section HomologyManifold

/-- A point `x : X` is a *homology `n`-manifold interior point* if
$H_n(X, X \setminus \{x\}; \mathbb{Z}) \cong \mathbb{Z}$ and
$H_k(X, X \setminus \{x\}; \mathbb{Z}) = 0$ for all $k \neq n$. -/
@[expose]
def IsHomologyInteriorPoint (n : ℕ) (X : Type w) [TopologicalSpace X] (x : X) : Prop :=
  Nonempty (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) n ≅
      ModuleCat.of ℤ (ULift.{w} ℤ)) ∧
    ∀ k : ℕ, k ≠ n →
      IsZero (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) k)

theorem isHomologyInteriorPoint_def (n : ℕ) (X : Type w) [TopologicalSpace X] (x : X) :
    IsHomologyInteriorPoint n X x =
      (Nonempty (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) n ≅
          ModuleCat.of ℤ (ULift.{w} ℤ)) ∧
        ∀ k : ℕ, k ≠ n →
          IsZero (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) k)) := rfl

@[grind =]
theorem isHomologyInteriorPoint_iff {n : ℕ} {X : Type w} [TopologicalSpace X] {x : X} :
    IsHomologyInteriorPoint n X x ↔
      Nonempty (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) n ≅
          ModuleCat.of ℤ (ULift.{w} ℤ)) ∧
        ∀ k : ℕ, k ≠ n →
          IsZero (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) k) := Iff.rfl

/-- A point `x : X` is a *homology boundary point* if $H_k(X, X \setminus \{x\}; \mathbb{Z}) = 0$
for every $k \in \mathbb{N}$. -/
@[expose]
def IsHomologyBoundaryPoint (X : Type w) [TopologicalSpace X] (x : X) : Prop :=
  ∀ k : ℕ, IsZero (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) k)

theorem isHomologyBoundaryPoint_def (X : Type w) [TopologicalSpace X] (x : X) :
    IsHomologyBoundaryPoint X x =
      (∀ k : ℕ, IsZero (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) k)) :=
  rfl

@[grind =]
theorem isHomologyBoundaryPoint_iff {X : Type w} [TopologicalSpace X] {x : X} :
    IsHomologyBoundaryPoint X x ↔
      ∀ k : ℕ, IsZero (TauCeti.localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set X) k) :=
  Iff.rfl

/-- The *homology boundary* of `X`, consisting of all points `x : X` whose integral singular local
homology vanishes in all degrees. -/
@[expose]
def homologyBoundary (X : Type w) [TopologicalSpace X] : Set X :=
  {x : X | IsHomologyBoundaryPoint X x}

theorem homologyBoundary_def (X : Type w) [TopologicalSpace X] :
    homologyBoundary X = {x : X | IsHomologyBoundaryPoint X x} := rfl

@[simp, grind =]
theorem mem_homologyBoundary_iff {X : Type w} [TopologicalSpace X] {x : X} :
    x ∈ homologyBoundary X ↔ IsHomologyBoundaryPoint X x := Iff.rfl

/-- `X` is a *homology `n`-manifold* (without boundary) if `X` is locally compact, Hausdorff, of
finite covering dimension, and every point is a homology `n`-manifold interior point. -/
@[expose]
def IsHomologyManifold (n : ℕ) (X : Type w) [TopologicalSpace X] : Prop :=
  LocallyCompactSpace X ∧ T2Space X ∧ HasFiniteCoveringDim X ∧
    ∀ x : X, IsHomologyInteriorPoint n X x

theorem isHomologyManifold_def (n : ℕ) (X : Type w) [TopologicalSpace X] :
    IsHomologyManifold n X = (LocallyCompactSpace X ∧ T2Space X ∧ HasFiniteCoveringDim X ∧
      ∀ x : X, IsHomologyInteriorPoint n X x) := rfl

@[grind =]
theorem isHomologyManifold_iff {n : ℕ} {X : Type w} [TopologicalSpace X] :
    IsHomologyManifold n X ↔ LocallyCompactSpace X ∧ T2Space X ∧ HasFiniteCoveringDim X ∧
      ∀ x : X, IsHomologyInteriorPoint n X x := Iff.rfl

/-- `X` is a *homology `n`-manifold with boundary* if `X` is locally compact, Hausdorff, of finite
covering dimension, and every point is a homology `n`-manifold interior or boundary point. -/
@[expose]
def IsHomologyManifoldWithBoundary (n : ℕ) (X : Type w) [TopologicalSpace X] : Prop :=
  LocallyCompactSpace X ∧ T2Space X ∧ HasFiniteCoveringDim X ∧
    ∀ x : X, IsHomologyInteriorPoint n X x ∨ IsHomologyBoundaryPoint X x

theorem isHomologyManifoldWithBoundary_def (n : ℕ) (X : Type w) [TopologicalSpace X] :
    IsHomologyManifoldWithBoundary n X =
      (LocallyCompactSpace X ∧ T2Space X ∧ HasFiniteCoveringDim X ∧
        ∀ x : X, IsHomologyInteriorPoint n X x ∨ IsHomologyBoundaryPoint X x) := rfl

@[grind =]
theorem isHomologyManifoldWithBoundary_iff {n : ℕ} {X : Type w} [TopologicalSpace X] :
    IsHomologyManifoldWithBoundary n X ↔
      LocallyCompactSpace X ∧ T2Space X ∧ HasFiniteCoveringDim X ∧
        ∀ x : X, IsHomologyInteriorPoint n X x ∨ IsHomologyBoundaryPoint X x := Iff.rfl

/-- `X` is *homologically locally connected* (over $\mathbb{Z}$) if every open neighborhood `U` of
`x : X` contains an open `V ⊆ U` of `x` inducing zero on $\widetilde{H}_k(-; \mathbb{Z})$ in all
degrees `k`. -/
@[expose]
def IsHomologicallyLocallyConnected (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ (V : Set X) (hVU : V ⊆ U), IsOpen V ∧ x ∈ V ∧
    ∀ k : ℕ, (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) k).map
      (TopCat.ofHom (_root_.ContinuousMap.inclusion hVU)) = 0

theorem isHomologicallyLocallyConnected_def (X : Type w) [TopologicalSpace X] :
    IsHomologicallyLocallyConnected X =
      (∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ (V : Set X) (hVU : V ⊆ U), IsOpen V ∧ x ∈ V ∧
        ∀ k : ℕ, (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) k).map
          (TopCat.ofHom (_root_.ContinuousMap.inclusion hVU)) = 0) := rfl

@[grind =]
theorem isHomologicallyLocallyConnected_iff {X : Type w} [TopologicalSpace X] :
    IsHomologicallyLocallyConnected X ↔
      ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ (V : Set X) (hVU : V ⊆ U), IsOpen V ∧ x ∈ V ∧
        ∀ k : ℕ, (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) k).map
          (TopCat.ofHom (_root_.ContinuousMap.inclusion hVU)) = 0 := Iff.rfl

private theorem not_isZero_moduleCat_ulift_int : ¬ IsZero (ModuleCat.of ℤ (ULift.{w} ℤ)) :=
  fun hz ↦ zero_ne_one (congrArg ULift.down
    ((ModuleCat.subsingleton_of_isZero hz).elim (ULift.up (0 : ℤ)) (ULift.up 1)))

/-- No point is both a homology `n`-manifold interior point and a homology boundary point. -/
theorem IsHomologyInteriorPoint.not_isHomologyBoundaryPoint {n : ℕ} {X : Type w}
    [TopologicalSpace X] {x : X} (hx : IsHomologyInteriorPoint n X x) :
    ¬ IsHomologyBoundaryPoint X x :=
  fun hb ↦ not_isZero_moduleCat_ulift_int ((hb n).of_iso hx.1.some.symm)

/-- Uniqueness of dimension `n` at a homology interior point. -/
theorem IsHomologyInteriorPoint.eq_of_isHomologyInteriorPoint {m n : ℕ} {X : Type w}
    [TopologicalSpace X] {x : X} (hm : IsHomologyInteriorPoint m X x)
    (hn : IsHomologyInteriorPoint n X x) : m = n := by
  by_contra hne
  exact not_isZero_moduleCat_ulift_int ((hn.2 m hne).of_iso hm.1.some.symm)

/-- Every homology `n`-manifold without boundary is a homology `n`-manifold with boundary. -/
theorem IsHomologyManifold.isHomologyManifoldWithBoundary {n : ℕ} {X : Type w}
    [TopologicalSpace X] (hX : IsHomologyManifold n X) : IsHomologyManifoldWithBoundary n X :=
  ⟨hX.1, hX.2.1, hX.2.2.1, fun x ↦ Or.inl (hX.2.2.2 x)⟩

/-- Every homology `n`-manifold without boundary has empty homology boundary. -/
theorem homologyBoundary_eq_empty_of_isHomologyManifold {n : ℕ} {X : Type w}
    [TopologicalSpace X] (hX : IsHomologyManifold n X) : homologyBoundary X = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ (hX.2.2.2 x).not_isHomologyBoundaryPoint hx

/-- `X` is a homology `n`-manifold iff it is a homology `n`-manifold with boundary and empty
homology boundary. -/
theorem isHomologyManifold_iff_withBoundary_and_homologyBoundary_eq_empty {n : ℕ} {X : Type w}
    [TopologicalSpace X] :
    IsHomologyManifold n X ↔ IsHomologyManifoldWithBoundary n X ∧ homologyBoundary X = ∅ :=
  ⟨fun h ↦ ⟨h.isHomologyManifoldWithBoundary, homologyBoundary_eq_empty_of_isHomologyManifold h⟩,
    fun ⟨⟨hlc, ht2, hdim, hpts⟩, hemp⟩ ↦ ⟨hlc, ht2, hdim, fun x ↦
      (hpts x).resolve_right fun hb ↦ notMem_empty x (hemp ▸ hb)⟩⟩

/-- If `{x}` is homotopy negligible in `X`, then `x` is a homology boundary point of `X`. -/
theorem IsHomotopyNegligible.isHomologyBoundaryPoint_of_singleton {X : Type w}
    [TopologicalSpace X] {x : X} (hx : IsHomotopyNegligible ({x} : Set X)) :
    IsHomologyBoundaryPoint X x := by
  intro k
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  obtain ⟨e₀, he₀⟩ :=
    ContinuousMap.isHomotopyEquiv_iff_exists_homotopyEquiv.mp (hx univ isOpen_univ)
  let e₁ : ↥({x}ᶜ : Set X) ≃ₜ ↥(univ \ ({x} : Set X)) :=
    Homeomorph.setCongr (Set.ext fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩)
  let e : ↥({x}ᶜ : Set X) ≃ₕ X :=
    (e₁.toHomotopyEquiv.trans e₀).trans (Homeomorph.Set.univ X).toHomotopyEquiv
  have he_fun : e.toFun = ⟨Subtype.val, continuous_subtypeVal⟩ := by
    ext y; change ((e₀.toFun (e₁ y) : ↥(univ : Set X)) : X) = y.val; rw [he₀]; rfl
  let g : TopCat.of ↥({x}ᶜ : Set X) ⟶ TopCat.of X := TopCat.ofHom e.toFun
  have hg_maps : MapsTo g (∅ᶜ : Set ↥({x}ᶜ : Set X)) ({x}ᶜ : Set X) := fun y _ ↦ by
    change e.toFun y ∈ ({x} : Set X)ᶜ
    rw [he_fun]
    exact y.property
  let f := TopPair.ofSubsetMap g hg_maps
  have hfst (m : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R m) := by
    have := (e.singularHomologyIso R m).isIso_hom
    rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
      TauCeti.singularHomologyFunctor_obj_map] at this
    dsimp only [f]
    erw [TopPair.ofSubsetMap_fst]
    exact this
  have hsnd_iso : IsIso (TopPair.Hom.snd f) := by
    let h_snd : ↥((∅ : Set ↥({x}ᶜ : Set X))ᶜ) ≃ₜ ↥(({x} : Set X)ᶜ) :=
      (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ ↥(({x} : Set X)ᶜ))
    have h_eq : TopPair.Hom.snd f = (TopCat.isoOfHomeo h_snd).hom := by
      refine TopCat.hom_ext (ContinuousMap.ext fun z : ↥((∅ : Set ↥({x}ᶜ : Set X))ᶜ) ↦
        Subtype.ext ?_)
      have h1 : (TopPair.Hom.snd f z).val = g z.val := TopPair.ofSubsetMap_snd_apply g hg_maps z
      dsimp only [g] at h1
      rw [h1, he_fun]
      rfl
    rw [h_eq]; infer_instance
  have hsnd (m : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R m) := by
    rw [← TauCeti.singularHomologyFunctor_obj_map]
    exact Functor.map_isIso _ (TopPair.Hom.snd f)
  have : IsIso (TopPair.singularHomologyMap f R k) :=
    TopPair.isIso_singularHomologyMap_of_isIso R f k (hfst k) (hsnd k)
      (fun m _ ↦ hfst m) (fun m _ ↦ hsnd m)
  exact (TauCeti.isZero_localHomology_empty R (M := ↥({x}ᶜ : Set X)) k).of_iso
    (asIso (TopPair.singularHomologyMap f R k)).symm

/-- If both `X` and `X \ {x}` are contractible, then `x` is a homology boundary point of `X`. -/
theorem isHomologyBoundaryPoint_of_contractibleSpace_compl_singleton {X : Type w}
    [TopologicalSpace X] [ContractibleSpace X] (x : X) [ContractibleSpace ↥({x}ᶜ : Set X)] :
    IsHomologyBoundaryPoint X x := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  set P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of X))
  have : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace X)
  have : ContractibleSpace P.snd := inferInstanceAs (ContractibleSpace ↥({x}ᶜ : Set X))
  rintro (_ | k)
  · exact TopPair.isZero_singularHomology_zero P R
  · exact (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.snd k).of_iso
      (asIso (P.reducedSingularHomologyδ R k))

end HomologyManifold

end TopologicalSpace

/-- Open embeddings into `T₁` spaces preserve and reflect homology `n`-manifold interior points. -/
theorem Topology.IsOpenEmbedding.isHomologyInteriorPoint_iff {n : ℕ} {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {j : X → Y} (hj : IsOpenEmbedding j)
    (x : X) :
    TopologicalSpace.IsHomologyInteriorPoint n X x ↔
      TopologicalSpace.IsHomologyInteriorPoint n Y (j x) := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  exact ⟨fun ⟨⟨iso⟩, hz⟩ ↦ ⟨⟨(TauCeti.localHomologyIsoOfIsOpenEmbedding R hj x n).symm ≪≫ iso⟩,
      fun k hk ↦ (hz k hk).of_iso (TauCeti.localHomologyIsoOfIsOpenEmbedding R hj x k).symm⟩,
    fun ⟨⟨iso⟩, hz⟩ ↦ ⟨⟨TauCeti.localHomologyIsoOfIsOpenEmbedding R hj x n ≪≫ iso⟩,
      fun k hk ↦ (hz k hk).of_iso (TauCeti.localHomologyIsoOfIsOpenEmbedding R hj x k)⟩⟩

/-- Open embeddings into `T₁` spaces preserve and reflect homology boundary points. -/
theorem Topology.IsOpenEmbedding.isHomologyBoundaryPoint_iff {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {j : X → Y} (hj : IsOpenEmbedding j)
    (x : X) :
    TopologicalSpace.IsHomologyBoundaryPoint X x ↔
      TopologicalSpace.IsHomologyBoundaryPoint Y (j x) := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  exact ⟨fun h k ↦ (h k).of_iso (TauCeti.localHomologyIsoOfIsOpenEmbedding R hj x k).symm,
    fun h k ↦ (h k).of_iso (TauCeti.localHomologyIsoOfIsOpenEmbedding R hj x k)⟩

/-- Homeomorphisms into `T₁` spaces preserve and reflect homology `n`-manifold interior points. -/
theorem Homeomorph.isHomologyInteriorPoint_iff {n : ℕ} {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] (e : X ≃ₜ Y) (x : X) :
    TopologicalSpace.IsHomologyInteriorPoint n X x ↔
      TopologicalSpace.IsHomologyInteriorPoint n Y (e x) :=
  Topology.IsOpenEmbedding.isHomologyInteriorPoint_iff e.isOpenEmbedding x

/-- Homeomorphisms into `T₁` spaces preserve and reflect homology boundary points. -/
theorem Homeomorph.isHomologyBoundaryPoint_iff {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] (e : X ≃ₜ Y) (x : X) :
    TopologicalSpace.IsHomologyBoundaryPoint X x ↔
      TopologicalSpace.IsHomologyBoundaryPoint Y (e x) :=
  Topology.IsOpenEmbedding.isHomologyBoundaryPoint_iff e.isOpenEmbedding x

/-- Preimage of the homology boundary under a homeomorphism into a `T₁` space. -/
theorem Homeomorph.preimage_homologyBoundary {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] (e : X ≃ₜ Y) :
    e ⁻¹' TopologicalSpace.homologyBoundary Y = TopologicalSpace.homologyBoundary X :=
  Set.ext fun x ↦ (Homeomorph.isHomologyBoundaryPoint_iff e x).symm

/-- Image of the homology boundary under a homeomorphism into a `T₁` space. -/
theorem Homeomorph.image_homologyBoundary {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] (e : X ≃ₜ Y) :
    e '' TopologicalSpace.homologyBoundary X = TopologicalSpace.homologyBoundary Y := by
  rw [← Homeomorph.preimage_homologyBoundary e, e.image_preimage]

namespace TopologicalSpace

section HomologyManifold

/-- Homeomorphism transport of `IsHomologyManifold`. -/
theorem IsHomologyManifold.of_homeomorph {n : ℕ} {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsHomologyManifold n X) (e : X ≃ₜ Y) : IsHomologyManifold n Y := by
  obtain ⟨hlc, ht2, hdim, hpts⟩ := hX
  have : LocallyCompactSpace X := hlc; have : T2Space X := ht2
  have : LocallyCompactSpace Y := e.symm.isClosedEmbedding.locallyCompactSpace
  have : T2Space Y := e.t2Space
  refine ⟨inferInstance, inferInstance, e.hasFiniteCoveringDim.mp hdim, fun y ↦ ?_⟩
  simpa [e.apply_symm_apply] using
    (PaperLib.Homeomorph.isHomologyInteriorPoint_iff e (e.symm y)).mp (hpts (e.symm y))

/-- Homeomorphism transport of `IsHomologyManifoldWithBoundary`. -/
theorem IsHomologyManifoldWithBoundary.of_homeomorph {n : ℕ} {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsHomologyManifoldWithBoundary n X) (e : X ≃ₜ Y) :
    IsHomologyManifoldWithBoundary n Y := by
  obtain ⟨hlc, ht2, hdim, hpts⟩ := hX
  have : LocallyCompactSpace X := hlc; have : T2Space X := ht2
  have : LocallyCompactSpace Y := e.symm.isClosedEmbedding.locallyCompactSpace
  have : T2Space Y := e.t2Space
  refine ⟨inferInstance, inferInstance, e.hasFiniteCoveringDim.mp hdim, fun y ↦ ?_⟩
  exact (hpts (e.symm y)).imp
    (fun hi ↦ by
      simpa [e.apply_symm_apply] using (PaperLib.Homeomorph.isHomologyInteriorPoint_iff e _).mp hi)
    (fun hb ↦ by
      simpa [e.apply_symm_apply] using (PaperLib.Homeomorph.isHomologyBoundaryPoint_iff e _).mp hb)

end HomologyManifold

end TopologicalSpace

/-- Homeomorphism invariance of `IsHomologyManifold`. -/
theorem Homeomorph.isHomologyManifold_iff {n : ℕ} {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsHomologyManifold n X ↔ TopologicalSpace.IsHomologyManifold n Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Homeomorphism invariance of `IsHomologyManifoldWithBoundary`. -/
theorem Homeomorph.isHomologyManifoldWithBoundary_iff {n : ℕ} {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsHomologyManifoldWithBoundary n X ↔
      TopologicalSpace.IsHomologyManifoldWithBoundary n Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Homeomorphisms transport `LocallyContractibleSpace`. -/
theorem Homeomorph.locallyContractibleSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : LocallyContractibleSpace X) :
    LocallyContractibleSpace Y := by
  intro y U hU
  have hU' : e ⁻¹' U ∈ 𝓝 (e.symm y) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa [e.apply_symm_apply] using hU)
  obtain ⟨V, hVU, hV_nhds, hnull⟩ := hX (e.symm y) (e ⁻¹' U) hU'
  have hV'_sub : e.symm ⁻¹' V ⊆ U := fun z hz ↦ by
    simpa only [mem_preimage, e.apply_symm_apply] using hVU hz
  let g₁ : C(↥(e.symm ⁻¹' V), ↥V) := ⟨fun z ↦ ⟨e.symm z.val, z.property⟩, by fun_prop⟩
  let g₂ : C(↥(e ⁻¹' U), ↥U) := ⟨fun x ↦ ⟨e x.val, x.property⟩, by fun_prop⟩
  have hfac : _root_.ContinuousMap.inclusion hV'_sub =
      g₂.comp ((_root_.ContinuousMap.inclusion hVU).comp g₁) := by
    ext z; exact (e.apply_symm_apply z.val).symm
  refine ⟨e.symm ⁻¹' V, hV'_sub, e.symm.continuous.continuousAt.preimage_mem_nhds hV_nhds, ?_⟩
  rw [hfac]
  exact (hnull.comp_left g₁).comp_right g₂

/-- Every locally contractible space is homologically locally connected. -/
theorem LocallyContractibleSpace.isHomologicallyLocallyConnected {X : Type w}
    [TopologicalSpace X] (hX : LocallyContractibleSpace X) :
    TopologicalSpace.IsHomologicallyLocallyConnected X := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  intro x U hU hxU
  obtain ⟨V₀, hV₀U, hV₀_nhds, u₀, hH⟩ := hX x U (hU.mem_nhds hxU)
  obtain ⟨V, hVV₀, hV_open, hxV⟩ := mem_nhds_iff.mp hV₀_nhds
  refine ⟨V, hVV₀.trans hV₀U, hV_open, hxV, fun k ↦ ?_⟩
  let pt : TopCat.{w} := TopCat.of PUnit
  let p : TopCat.of ↥V ⟶ pt := TopCat.ofHom (_root_.ContinuousMap.const ↥V PUnit.unit)
  let s : pt ⟶ TopCat.of ↥U := TopCat.ofHom (_root_.ContinuousMap.const pt u₀)
  have hhom : TopCat.Homotopy
      (TopCat.ofHom (_root_.ContinuousMap.inclusion (hVV₀.trans hV₀U))) (p ≫ s) :=
    (hH.comp (.refl (_root_.ContinuousMap.inclusion hVV₀))).some
  rw [TauCeti.reducedSingularHomologyFunctor_map_eq_of_homotopy R hhom k, Functor.map_comp,
    (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R pt k).eq_of_src
      ((TauCeti.reducedSingularHomologyFunctor R k).map s) 0, Limits.comp_zero]

namespace TopologicalSpace

section HomologyManifold

/-- Every metrizable absolute neighborhood retract is locally contractible. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.locallyContractibleSpace {Y : Type w}
    [TopologicalSpace Y]
    (hY : _root_.TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    LocallyContractibleSpace Y := by
  obtain ⟨E, _, _, N, hN_open, ι, hι, hrange, r, hr⟩ :=
    (_root_.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_cMap_retract
      Y).mp hY
  intro y U hU
  obtain ⟨U₀, hU₀U, hU₀_open, hyU₀⟩ := mem_nhds_iff.mp hU
  have hW_open : IsOpen ((Subtype.val : ↥N → E) '' (r ⁻¹' U₀)) :=
    hN_open.isOpenMap_subtypeVal _ (hU₀_open.preimage r.continuous)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open (ι y)
    ⟨⟨ι y, hrange ⟨y, rfl⟩⟩, by simp [hr y, hyU₀], rfl⟩
  set B : Set E := Metric.ball (ι y) ε
  set V : Set Y := ι ⁻¹' B
  have hB_sub_N : B ⊆ N := fun _ hz ↦ let ⟨w, _, hw⟩ := hball hz; hw ▸ w.property
  have hB_map : ∀ z (hz : z ∈ B), r ⟨z, hB_sub_N hz⟩ ∈ U := fun z hz ↦ by
    obtain ⟨w, hw, hw_eq⟩ := hball hz
    exact hU₀U ((Subtype.ext hw_eq.symm : (⟨z, hB_sub_N hz⟩ : ↥N) = w) ▸ hw)
  have hVU : V ⊆ U := fun z hz ↦ by simpa [hr z] using hB_map (ι z) hz
  have : ContractibleSpace ↥B := (convex_ball (ι y) ε).contractibleSpace ⟨ι y, mem_ball_self hε⟩
  let f₁ : C(↥V, ↥B) :=
    ⟨fun z ↦ ⟨ι z.val, z.property⟩, (hι.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let f₂ : C(↥B, ↥U) := ⟨fun z ↦ ⟨r ⟨z.val, hB_sub_N z.property⟩, hB_map z.val z.property⟩,
    (r.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _⟩
  have hfac : _root_.ContinuousMap.inclusion hVU = f₂.comp f₁ := by ext z; exact hr z.val ▸ rfl
  obtain ⟨b₀, hb₀⟩ := id_nullhomotopic ↥B
  refine ⟨V, hVU, (isOpen_ball.preimage hι.continuous).mem_nhds (mem_ball_self hε), f₂ b₀, ?_⟩
  rw [hfac]; exact (_root_.ContinuousMap.Homotopic.refl f₂).comp (hb₀.comp (.refl f₁))

/-- Every metrizable absolute neighborhood retract is homologically locally connected. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.isHomologicallyLocallyConnected {Y : Type w}
    [TopologicalSpace Y]
    (hY : _root_.TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    IsHomologicallyLocallyConnected Y :=
  PaperLib.LocallyContractibleSpace.isHomologicallyLocallyConnected
    (IsAbsoluteNeighborhoodRetractForMetrizable.locallyContractibleSpace hY)

/-- At any point `x` in the source of an open partial homeomorphism into an `n`-dimensional real
normed space `E`, `x` is a homology `n`-manifold interior point. -/
theorem isHomologyInteriorPoint_of_openPartialHomeomorph {n : ℕ} {X E : Type w}
    [TopologicalSpace X] [T1Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : OpenPartialHomeomorph X E) {x : X} (hx : x ∈ φ.source)
    (hdim : finrank ℝ E = n) : IsHomologyInteriorPoint n X x :=
  ⟨⟨eqToIso (by rw [hdim]) ≪≫
      TauCeti.singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx⟩,
    fun _ hk ↦ TauCeti.isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx hdim hk⟩

private noncomputable def euclideanSpaceUliftHomeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (ULift.{w} (Fin n)) where
  toFun x := WithLp.toLp 2 fun i ↦ x.ofLp i.down
  invFun y := WithLp.toLp 2 fun i ↦ y.ofLp (ULift.up i)
  left_inv _ := by ext; rfl
  right_inv _ := by ext ⟨_⟩; rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply i.down).comp (PiLp.continuous_ofLp 2 _))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply (ULift.up i)).comp (PiLp.continuous_ofLp 2 _))

/-- Every locally compact, Hausdorff topological `n`-manifold without boundary of finite Lebesgue
covering dimension is a homology `n`-manifold. -/
theorem isHomologyManifold_of_chartedSpace (n : ℕ) (X : Type w) [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (hdim : HasFiniteCoveringDim X) : IsHomologyManifold n X :=
  ⟨‹_›, ‹_›, hdim, fun x ↦
    isHomologyInteriorPoint_of_openPartialHomeomorph
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).transHomeomorph (euclideanSpaceUliftHomeomorph n))
      (by simp) (TauCeti.finrank_euclideanSpace_ulift_fin.{w} n)⟩

section EuclideanHalfSpaceManifold

private abbrev EuclideanHalfSpaceUlift (n : ℕ) [NeZero n] : Type w :=
  {y : EuclideanSpace ℝ (ULift.{w} (Fin n)) // 0 ≤ y (ULift.up 0)}

private noncomputable def euclideanHalfSpaceUliftHomeomorph (n : ℕ) [NeZero n] :
    EuclideanHalfSpace n ≃ₜ EuclideanHalfSpaceUlift.{w} n where
  toFun x :=
    ⟨euclideanSpaceUliftHomeomorph n x.val, by simpa [euclideanSpaceUliftHomeomorph] using
        x.property⟩
  invFun y :=
    ⟨(euclideanSpaceUliftHomeomorph n).symm y.val, by simpa [euclideanSpaceUliftHomeomorph] using
        y.property⟩
  left_inv x := Subtype.ext ((euclideanSpaceUliftHomeomorph n).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((euclideanSpaceUliftHomeomorph n).apply_symm_apply y.val)
  continuous_toFun :=
    ((euclideanSpaceUliftHomeomorph n).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((euclideanSpaceUliftHomeomorph n).symm.continuous.comp continuous_subtypeVal).subtype_mk _

private theorem isHomologyInteriorPoint_uliftHalfSpace_of_pos {n : ℕ} [NeZero n]
    {z : EuclideanHalfSpaceUlift.{w} n} (hz : 0 < z.val (ULift.up 0)) :
    IsHomologyInteriorPoint n (EuclideanHalfSpaceUlift.{w} n) z := by
  set U : Set (EuclideanHalfSpaceUlift.{w} n) := {y | 0 < y.val (ULift.up 0)}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ (ULift.up (0 : Fin n))).comp continuous_subtypeVal)
  let jE : ↥U → EuclideanSpace ℝ (ULift.{w} (Fin n)) := fun u ↦ u.val.val
  have hjE : IsOpenEmbedding jE := by
    refine ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal, ?_⟩
    rw [show range jE = {y | 0 < y (ULift.up 0)} from
      Set.ext fun y ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.property, fun hy ↦ ⟨⟨⟨y, hy.le⟩, hy⟩, rfl⟩⟩]
    exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (ULift.up (0 : Fin n)))
  exact (PaperLib.Topology.IsOpenEmbedding.isHomologyInteriorPoint_iff
      hU_open.isOpenEmbedding_subtypeVal ⟨z, hz⟩).mp
    ((PaperLib.Topology.IsOpenEmbedding.isHomologyInteriorPoint_iff hjE ⟨z, hz⟩).mpr
      (isHomologyInteriorPoint_of_openPartialHomeomorph (OpenPartialHomeomorph.refl _) (mem_univ _)
        (TauCeti.finrank_euclideanSpace_ulift_fin.{w} n)))

private theorem isHomologyBoundaryPoint_uliftHalfSpace_of_eq_zero {n : ℕ} [NeZero n]
    {z : EuclideanHalfSpaceUlift.{w} n} (hz : z.val (ULift.up 0) = 0) :
    IsHomologyBoundaryPoint (EuclideanHalfSpaceUlift.{w} n) z := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (ULift.{w} (Fin n)) | 0 ≤ y (ULift.up 0)} :=
    fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hc1 : ContractibleSpace (EuclideanHalfSpaceUlift.{w} n) :=
    hconv.contractibleSpace ⟨0, by simp⟩
  set S : Set (EuclideanSpace ℝ (ULift.{w} (Fin n))) :=
    {y | 0 ≤ y (ULift.up 0) ∧ y ≠ z.val}
  let q : EuclideanSpace ℝ (ULift.{w} (Fin n)) := z.val + EuclideanSpace.single (ULift.up 0) 1
  have hq0 : q (ULift.up 0) = 1 := by simp [q, hz]
  have hqS : q ∈ S := ⟨by linarith, fun h ↦ by linarith [congrArg (· (ULift.up 0)) h]⟩
  have hstar : StarConvex ℝ q S := fun y hy a b ha hb hab ↦
    ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0, mul_one]
        exact add_nonneg ha (mul_nonneg hb hy.1),
     fun heq ↦ (eq_or_lt_of_le ha).elim
       (fun ha0 ↦ hy.2 (by simpa [← ha0, show b = 1 by linarith] using heq))
       fun ha_pos ↦ by
         have h0 := congrArg (· (ULift.up 0)) heq
         simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0, hz, mul_one] at h0
         linarith [mul_nonneg hb hy.1]⟩
  have : ContractibleSpace ↥S := hstar.contractibleSpace ⟨q, hqS⟩
  let eS : ↥({z}ᶜ : Set (EuclideanHalfSpaceUlift.{w} n)) ≃ₜ ↥S :=
    { toFun := fun w ↦ ⟨w.val.val, w.val.property, fun h ↦ w.property (Subtype.ext h)⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc2 : ContractibleSpace ↥({z}ᶜ : Set (EuclideanHalfSpaceUlift.{w} n)) :=
    eS.contractibleSpace
  exact @isHomologyBoundaryPoint_of_contractibleSpace_compl_singleton
    (EuclideanHalfSpaceUlift.{w} n) _ hc1 z hc2

private theorem isHomologyInteriorPoint_chart_halfSpace {n : ℕ} [NeZero n] {X : Type w}
    [TopologicalSpace X] [T1Space X] [ChartedSpace (EuclideanHalfSpace n) X] {x : X}
    (hx : (𝓡∂ n).IsInteriorPoint x) : IsHomologyInteriorPoint n X x := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let φ := (chartAt (EuclideanHalfSpace n) x).transHomeomorph (euclideanHalfSpaceUliftHomeomorph n)
  have hx_src : x ∈ φ.source := by simp [φ]
  have hpos : 0 < (φ x).val (ULift.up 0) := by
    have hmem : extChartAt (𝓡∂ n) x x ∈ interior (range (𝓡∂ n)) := hx
    rw [interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, extChartAt,
      OpenPartialHomeomorph.extend_coe] at hmem
    simpa [φ, Function.comp_apply, euclideanHalfSpaceUliftHomeomorph,
      euclideanSpaceUliftHomeomorph] using hmem
  obtain ⟨⟨iso⟩, hz⟩ := isHomologyInteriorPoint_uliftHalfSpace_of_pos hpos
  exact ⟨⟨TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx_src n ≪≫ iso⟩,
    fun k hk ↦ (hz k hk).of_iso (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx_src k)⟩

private theorem isHomologyBoundaryPoint_chart_halfSpace {n : ℕ} [NeZero n] {X : Type w}
    [TopologicalSpace X] [T1Space X] [ChartedSpace (EuclideanHalfSpace n) X] {x : X}
    (hx : (𝓡∂ n).IsBoundaryPoint x) : IsHomologyBoundaryPoint X x := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let φ := (chartAt (EuclideanHalfSpace n) x).transHomeomorph (euclideanHalfSpaceUliftHomeomorph n)
  have hx_src : x ∈ φ.source := by simp [φ]
  have hz0 : (φ x).val (ULift.up 0) = 0 := by
    have hmem : extChartAt (𝓡∂ n) x x ∈ frontier (range (𝓡∂ n)) := hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, extChartAt,
      OpenPartialHomeomorph.extend_coe] at hmem
    simpa [φ, Function.comp_apply, euclideanHalfSpaceUliftHomeomorph,
      euclideanSpaceUliftHomeomorph] using hmem.symm
  exact fun k ↦ (isHomologyBoundaryPoint_uliftHalfSpace_of_eq_zero hz0 k).of_iso
    (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx_src k)

/-- On a `T₁` space charted over `EuclideanHalfSpace n`, homology interior points coincide with
chart interior points `(𝓡∂ n).IsInteriorPoint x`. -/
theorem isHomologyInteriorPoint_iff_isInteriorPoint_of_chartedSpace_euclideanHalfSpace
    (n : ℕ) [NeZero n] {X : Type w} [TopologicalSpace X] [T1Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] (x : X) :
    IsHomologyInteriorPoint n X x ↔ (𝓡∂ n).IsInteriorPoint x :=
  ⟨fun hi ↦ ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb ↦
      hi.not_isHomologyBoundaryPoint (isHomologyBoundaryPoint_chart_halfSpace hb),
    isHomologyInteriorPoint_chart_halfSpace⟩

/-- On a `T₁` space charted over `EuclideanHalfSpace n`, homology boundary points coincide with
chart boundary points `(𝓡∂ n).IsBoundaryPoint x`. -/
theorem isHomologyBoundaryPoint_iff_isBoundaryPoint_of_chartedSpace_euclideanHalfSpace
    (n : ℕ) [NeZero n] {X : Type w} [TopologicalSpace X] [T1Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] (x : X) :
    IsHomologyBoundaryPoint X x ↔ (𝓡∂ n).IsBoundaryPoint x :=
  ⟨fun hb ↦ ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x).resolve_left fun hi ↦
      (isHomologyInteriorPoint_chart_halfSpace hi).not_isHomologyBoundaryPoint hb,
    isHomologyBoundaryPoint_chart_halfSpace⟩

/-- On any `T₁` space charted over `EuclideanHalfSpace n`, `homologyBoundary X = (𝓡∂ n).boundary X`.
-/
theorem homologyBoundary_eq_boundary_of_chartedSpace_euclideanHalfSpace
    (n : ℕ) [NeZero n] (X : Type w) [TopologicalSpace X] [T1Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] : homologyBoundary X = (𝓡∂ n).boundary X :=
  Set.ext (isHomologyBoundaryPoint_iff_isBoundaryPoint_of_chartedSpace_euclideanHalfSpace n)

/-- Every locally compact, Hausdorff topological `n`-manifold with boundary of finite Lebesgue
covering dimension is a homology `n`-manifold with boundary. -/
theorem isHomologyManifoldWithBoundary_of_chartedSpace_euclideanHalfSpace
    (n : ℕ) [NeZero n] (X : Type w) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] (hdim : HasFiniteCoveringDim X) :
    IsHomologyManifoldWithBoundary n X :=
  ⟨‹_›, ‹_›, hdim, fun x ↦ ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x).imp
    isHomologyInteriorPoint_chart_halfSpace isHomologyBoundaryPoint_chart_halfSpace⟩

end EuclideanHalfSpaceManifold

/-- Positive witness: `EuclideanSpace ℝ (Fin n)` is a homology `n`-manifold for every `n : ℕ`. -/
theorem isHomologyManifold_euclideanSpace (n : ℕ) :
    IsHomologyManifold n (EuclideanSpace ℝ (Fin n)) :=
  isHomologyManifold_of_chartedSpace n (EuclideanSpace ℝ (Fin n))
    (hasCoveringDimLE_euclideanSpace n).hasFiniteCoveringDim

/-- Positive witness: `ℝ` is a homology `1`-manifold. -/
theorem isHomologyManifold_real : IsHomologyManifold 1 ℝ :=
  (isHomologyManifold_euclideanSpace 1).of_homeomorph
    ((PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)).trans (Homeomorph.funUnique (Fin 1) ℝ))

/-- Negative witness: `ℝ` is not a homology `n`-manifold for any `n ≠ 1`. -/
theorem not_isHomologyManifold_real_of_ne_one {n : ℕ} (hn : n ≠ 1) : ¬ IsHomologyManifold n ℝ :=
  fun h ↦ hn ((h.2.2.2 0).eq_of_isHomologyInteriorPoint (isHomologyManifold_real.2.2.2 0))

/-- Positive witness: `[0, 1]` is a homology `1`-manifold with boundary. -/
theorem isHomologyManifoldWithBoundary_Icc_zero_one :
    IsHomologyManifoldWithBoundary 1 (Icc (0 : ℝ) 1) := by
  have hdim_real : HasCoveringDimLE ℝ 1 :=
    (((PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)).trans
      (Homeomorph.funUnique (Fin 1) ℝ)).hasCoveringDimLE 1).mp (hasCoveringDimLE_euclideanSpace 1)
  exact isHomologyManifoldWithBoundary_of_chartedSpace_euclideanHalfSpace 1 (Icc (0 : ℝ) 1)
    (Topology.IsEmbedding.subtypeVal.hasCoveringDimLE hdim_real).hasFiniteCoveringDim

/-- The homology boundary of `[0, 1]` consists precisely of its two endpoints `{⊥, ⊤}`. -/
theorem homologyBoundary_Icc_zero_one : homologyBoundary (Icc (0 : ℝ) 1) = {⊥, ⊤} := by
  rw [homologyBoundary_eq_boundary_of_chartedSpace_euclideanHalfSpace 1, boundary_Icc]

/-- Negative witness: `[0, 1]` is not a boundaryless homology `n`-manifold for any `n : ℕ`. -/
theorem not_isHomologyManifold_Icc_zero_one (n : ℕ) : ¬ IsHomologyManifold n (Icc (0 : ℝ) 1) :=
  fun h ↦ by
    have hemp := homologyBoundary_eq_empty_of_isHomologyManifold h
    rw [homologyBoundary_Icc_zero_one] at hemp
    exact notMem_empty (⊥ : Icc (0 : ℝ) 1) (hemp ▸ mem_insert _ _)

/-- Non-vacuity witness: `[Nontrivial]` homology `1`-manifold. -/
theorem exists_nontrivial_isHomologyManifold :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), IsHomologyManifold 1 X :=
  ⟨ℝ, inferInstance, inferInstance, isHomologyManifold_real⟩

/-- Non-tautology witness: `[Nontrivial]` space that is not a boundaryless homology `n`-manifold
for any `n : ℕ`. -/
theorem exists_nontrivial_not_isHomologyManifold :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), ∀ n : ℕ, ¬ IsHomologyManifold n X :=
  ⟨Icc (0 : ℝ) 1, inferInstance, ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩,
    not_isHomologyManifold_Icc_zero_one⟩

/-- Non-vacuity witness: `[Nontrivial]` homology `1`-manifold with nonempty homology boundary. -/
theorem exists_nontrivial_isHomologyManifoldWithBoundary :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      IsHomologyManifoldWithBoundary 1 X ∧ (homologyBoundary X).Nonempty :=
  ⟨Icc (0 : ℝ) 1, inferInstance, ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩,
    isHomologyManifoldWithBoundary_Icc_zero_one,
    ⟨⊥, by rw [homologyBoundary_Icc_zero_one]; exact mem_insert _ _⟩⟩

end HomologyManifold

end TopologicalSpace

/-! ### 3. Uniform Local Contractibility of Metric Spaces and Fibers -/

namespace Metric

/-- `ρ : ℝ → ℝ` is a *contractibility function* on `[0, r₀)` if `0 < r₀`, `ρ 0 = 0`, `ρ` is
continuous within `[0, r₀)` at `0`, and `t ≤ ρ t` for all `t ∈ [0, r₀)`. -/
@[expose]
def IsContractibilityFunction (r₀ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  0 < r₀ ∧ ρ 0 = 0 ∧ ContinuousWithinAt ρ (Ico 0 r₀) 0 ∧ ∀ t ∈ Ico 0 r₀, t ≤ ρ t

theorem isContractibilityFunction_def (r₀ : ℝ) (ρ : ℝ → ℝ) : IsContractibilityFunction r₀ ρ =
    (0 < r₀ ∧ ρ 0 = 0 ∧ ContinuousWithinAt ρ (Ico 0 r₀) 0 ∧ ∀ t ∈ Ico 0 r₀, t ≤ ρ t) := rfl

@[grind =]
theorem isContractibilityFunction_iff {r₀ : ℝ} {ρ : ℝ → ℝ} : IsContractibilityFunction r₀ ρ ↔
    0 < r₀ ∧ ρ 0 = 0 ∧ ContinuousWithinAt ρ (Ico 0 r₀) 0 ∧ ∀ t ∈ Ico 0 r₀, t ≤ ρ t := Iff.rfl

/-- `id : ℝ → ℝ` is a contractibility function on `[0, r₀)` for every `0 < r₀`. -/
theorem isContractibilityFunction_id {r₀ : ℝ} (hr₀ : 0 < r₀) : IsContractibilityFunction r₀ id :=
  ⟨hr₀, rfl, continuousAt_id.continuousWithinAt, fun _ _ ↦ le_rfl⟩

/-- `A ⊆ X` is *nullhomotopic in* `B ⊆ X` if `A ⊆ B` and `↥A → ↥B` is nullhomotopic. -/
@[expose]
def IsNullhomotopicIn {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ hAB : A ⊆ B, (_root_.ContinuousMap.inclusion hAB).Nullhomotopic

theorem isNullhomotopicIn_def {X : Type*} [TopologicalSpace X] (A B : Set X) :
    IsNullhomotopicIn A B =
      ∃ hAB : A ⊆ B, (_root_.ContinuousMap.inclusion hAB).Nullhomotopic := rfl

@[grind =]
theorem isNullhomotopicIn_iff {X : Type*} [TopologicalSpace X] {A B : Set X} :
    IsNullhomotopicIn A B ↔
      ∃ hAB : A ⊆ B, (_root_.ContinuousMap.inclusion hAB).Nullhomotopic := Iff.rfl

/-- Monotonicity of `PaperLib.Metric.IsNullhomotopicIn`. -/
theorem IsNullhomotopicIn.mono {X : Type*} [TopologicalSpace X] {A A' B B' : Set X}
    (h : IsNullhomotopicIn A B) (hA : A' ⊆ A) (hB : B ⊆ B') : IsNullhomotopicIn A' B' := by
  obtain ⟨hAB, b₀, hb₀⟩ := h
  exact ⟨hA.trans (hAB.trans hB), _root_.ContinuousMap.inclusion hB b₀,
    (_root_.ContinuousMap.Homotopic.refl (_root_.ContinuousMap.inclusion hB)).comp
      (hb₀.comp (.refl (_root_.ContinuousMap.inclusion hA)))⟩

/-- `X` is *uniformly locally contractible with* `(r₀, ρ)` if `(r₀, ρ)` is a contractibility
function and every `ball x r` (`0 < r < r₀`) is nullhomotopic in `ball x (ρ r)`. -/
@[expose]
def IsUniformlyLocallyContractibleWith (r₀ : ℝ) (ρ : ℝ → ℝ) (X : Type*)
    [PseudoMetricSpace X] : Prop :=
  IsContractibilityFunction r₀ ρ ∧
    ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ → IsNullhomotopicIn (ball x r) (ball x (ρ r))

theorem isUniformlyLocallyContractibleWith_def (r₀ : ℝ) (ρ : ℝ → ℝ) (X : Type*)
    [PseudoMetricSpace X] : IsUniformlyLocallyContractibleWith r₀ ρ X =
      (IsContractibilityFunction r₀ ρ ∧
        ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ → IsNullhomotopicIn (ball x r) (ball x (ρ r))) := rfl

@[grind =]
theorem isUniformlyLocallyContractibleWith_iff {r₀ : ℝ} {ρ : ℝ → ℝ} {X : Type*}
    [PseudoMetricSpace X] : IsUniformlyLocallyContractibleWith r₀ ρ X ↔
      IsContractibilityFunction r₀ ρ ∧
        ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ → IsNullhomotopicIn (ball x r) (ball x (ρ r)) := Iff.rfl

/-- Every uniformly locally contractible pseudometric space is `LocallyContractibleSpace`. -/
theorem IsUniformlyLocallyContractibleWith.locallyContractibleSpace {r₀ : ℝ} {ρ : ℝ → ℝ}
    {X : Type*} [PseudoMetricSpace X] (hX : IsUniformlyLocallyContractibleWith r₀ ρ X) :
    LocallyContractibleSpace X := by
  obtain ⟨⟨hr₀, hρ0, hρ_cont, -⟩, hballs⟩ := hX
  intro x U hU
  obtain ⟨ε, hε, hballU⟩ := _root_.Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hδ_prop⟩ := _root_.Metric.continuousWithinAt_iff.mp hρ_cont ε hε
  set r : ℝ := min (r₀ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hδ)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hρr_lt : ρ r < ε := by
    have := hδ_prop ⟨hr_pos.le, hr_lt_r₀⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    rw [hρ0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  obtain ⟨hrU, hh⟩ :=
    (hballs x hr_pos hr_lt_r₀).mono Subset.rfl ((ball_subset_ball hρr_lt.le).trans hballU)
  exact ⟨ball x r, hrU, ball_mem_nhds x hr_pos, hh⟩

/-- `F : X → Y` *has uniformly locally contractible fibers* if every `U ∈ 𝓝 x` contains `V ∈ 𝓝 x`
(`V ⊆ U`) such that every nonempty `F ⁻¹' {y} ∩ V` is nullhomotopic in `F ⁻¹' {y} ∩ U`. -/
@[expose]
def HasUniformlyLocallyContractibleFibers {X Y : Type*} [TopologicalSpace X] (F : X → Y) : Prop :=
  ∀ (x : X) {U : Set X}, U ∈ 𝓝 x → ∃ V ∈ 𝓝 x, V ⊆ U ∧
    ∀ y : Y, (F ⁻¹' {y} ∩ V).Nonempty → IsNullhomotopicIn (F ⁻¹' {y} ∩ V) (F ⁻¹' {y} ∩ U)

theorem hasUniformlyLocallyContractibleFibers_def {X Y : Type*} [TopologicalSpace X] (F : X → Y) :
    HasUniformlyLocallyContractibleFibers F =
      (∀ (x : X) {U : Set X}, U ∈ 𝓝 x → ∃ V ∈ 𝓝 x, V ⊆ U ∧
        ∀ y : Y, (F ⁻¹' {y} ∩ V).Nonempty →
          IsNullhomotopicIn (F ⁻¹' {y} ∩ V) (F ⁻¹' {y} ∩ U)) := rfl

@[grind =]
theorem hasUniformlyLocallyContractibleFibers_iff {X Y : Type*} [TopologicalSpace X] {F : X → Y} :
    HasUniformlyLocallyContractibleFibers F ↔
      ∀ (x : X) {U : Set X}, U ∈ 𝓝 x → ∃ V ∈ 𝓝 x, V ⊆ U ∧
        ∀ y : Y, (F ⁻¹' {y} ∩ V).Nonempty →
          IsNullhomotopicIn (F ⁻¹' {y} ∩ V) (F ⁻¹' {y} ∩ U) := Iff.rfl

/-- Restricting `F : X → Y` to `F ⁻¹' B → B` preserves `HasUniformlyLocallyContractibleFibers`. -/
theorem HasUniformlyLocallyContractibleFibers.restrictPreimage {X Y : Type*} [TopologicalSpace X]
    {F : X → Y} (hF : HasUniformlyLocallyContractibleFibers F) (B : Set Y) :
    HasUniformlyLocallyContractibleFibers (B.restrictPreimage F) := by
  intro x U' hU'
  obtain ⟨U, hU_nhds, hU_sub⟩ := (mem_nhds_subtype (F ⁻¹' B) x U').mp hU'
  obtain ⟨V, hV_nhds, hVU, hV_fib⟩ := hF x.val hU_nhds
  let V' : Set ↥(F ⁻¹' B) := Subtype.val ⁻¹' V
  refine ⟨V', (mem_nhds_subtype (F ⁻¹' B) x V').mpr ⟨V, hV_nhds, Subset.rfl⟩,
    (preimage_mono hVU).trans hU_sub, fun y ⟨z₀, hz₀⟩ ↦ ?_⟩
  obtain ⟨hsub, c, hc⟩ := hV_fib y.val ⟨z₀.val, congrArg Subtype.val hz₀.1, hz₀.2⟩
  have hsub' : B.restrictPreimage F ⁻¹' {y} ∩ V' ⊆ B.restrictPreimage F ⁻¹' {y} ∩ U' :=
    fun _ hz ↦ ⟨hz.1, hU_sub (hVU hz.2)⟩
  let g₁ : C(↥(B.restrictPreimage F ⁻¹' {y} ∩ V'), ↥(F ⁻¹' {y.val} ∩ V)) :=
    ⟨fun z ↦ ⟨z.val.val, congrArg Subtype.val z.property.1, z.property.2⟩, by fun_prop⟩
  let g₂ : C(↥(F ⁻¹' {y.val} ∩ U), ↥(B.restrictPreimage F ⁻¹' {y} ∩ U')) :=
    ⟨fun z ↦ ⟨⟨z.val, by
        have hzB : F z.val = y.val := z.property.1
        exact mem_preimage.mpr (hzB.symm ▸ y.property)⟩,
      Subtype.ext z.property.1, hU_sub z.property.2⟩, by fun_prop⟩
  have hfac : ContinuousMap.inclusion hsub' =
      g₂.comp ((ContinuousMap.inclusion hsub).comp g₁) := by ext; rfl
  refine ⟨hsub', g₂ c, ?_⟩
  rw [hfac]; exact (ContinuousMap.Homotopic.refl g₂).comp (hc.comp (.refl g₁))

/-- Every open ball `ball x r` (`0 < r`) in a $\mathrm{CAT}(0)$ metric space is contractible. -/
theorem contractibleSpace_ball_of_isCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (x : X) {r : ℝ} (hr : 0 < r) : ContractibleSpace ↥(ball x r) := by
  have hmem : ∀ (t : unitInterval) (y : ↥(ball x r)),
      TauCeti.catZeroGeodesic x y.val (t : ℝ) ∈ ball x r := fun t y ↦ by
    rw [mem_ball, dist_comm,
      (TauCeti.isGeodesicSegment_catZeroGeodesic x y.val).dist_source_apply t.property]
    exact (mul_le_mul_of_nonneg_right t.property.2 dist_nonneg).trans_lt
      (by simpa [one_mul, dist_comm] using mem_ball.mp y.property)
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨⟨x, mem_ball_self hr⟩,
    ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p ↦ ⟨TauCeti.catZeroGeodesic x p.2.val (p.1 : ℝ), hmem p.1 p.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y ↦ Subtype.ext (TauCeti.catZeroGeodesic_zero x y.val)
      map_one_left := fun y ↦ Subtype.ext (TauCeti.catZeroGeodesic_one x y.val) }⟩⟩

/-- Every $\mathrm{CAT}(0)$ metric space is uniformly locally contractible with `(r₀, id)` for any
`0 < r₀`. -/
theorem isUniformlyLocallyContractibleWith_id_of_isCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsUniformlyLocallyContractibleWith r₀ id X := by
  refine ⟨isContractibilityFunction_id hr₀, fun x {r} hr _ ↦ ⟨Subset.rfl, ?_⟩⟩
  have : ContractibleSpace ↥(ball x r) := contractibleSpace_ball_of_isCATZeroSpace x hr
  change (ContinuousMap.id ↥(ball x r)).Nullhomotopic
  exact id_nullhomotopic ↥(ball x r)

/-- Positive witness: `ℝ` is uniformly locally contractible with `(1, id)`. -/
theorem isUniformlyLocallyContractibleWith_id_real :
    IsUniformlyLocallyContractibleWith 1 id ℝ :=
  isUniformlyLocallyContractibleWith_id_of_isCATZeroSpace one_pos

/-- Negative witness: `ℚ` is not uniformly locally contractible with any `(r₀, ρ)`. -/
theorem not_isUniformlyLocallyContractibleWith_rat (r₀ : ℝ) (ρ : ℝ → ℝ) :
    ¬ IsUniformlyLocallyContractibleWith r₀ ρ ℚ := by
  rintro ⟨⟨hr₀, -, -, -⟩, hballs⟩
  have hr_pos : 0 < r₀ / 2 := half_pos hr₀
  obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn hr_pos
  have hq_mem : q ∈ ball (0 : ℚ) (r₀ / 2) := by
    rw [mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]; exact hqr
  obtain ⟨hsub, c, ⟨H⟩⟩ := hballs 0 hr_pos (half_lt_self hr₀)
  let p₀ : ↥(ball (0 : ℚ) (r₀ / 2)) := ⟨0, mem_ball_self hr_pos⟩
  let pq : ↥(ball (0 : ℚ) (r₀ / 2)) := ⟨q, hq_mem⟩
  have : TotallyDisconnectedSpace ↥(ball (0 : ℚ) (ρ (r₀ / 2))) := Subtype.totallyDisconnectedSpace
  have h0_eq : ContinuousMap.inclusion hsub p₀ = c := by
    simpa using TotallyDisconnectedSpace.eq_of_continuous
      (fun t : unitInterval ↦ H (t, p₀)) (by fun_prop) 0 1
  have hq_eq : ContinuousMap.inclusion hsub pq = c := by
    simpa using TotallyDisconnectedSpace.eq_of_continuous
      (fun t : unitInterval ↦ H (t, pq)) (by fun_prop) 0 1
  exact (Rat.cast_pos.mp hq0).ne'
    (by simpa [p₀, pq] using congrArg Subtype.val (hq_eq.trans h0_eq.symm))

/-- Non-vacuity witness: `[Nontrivial]` metric space uniformly locally contractible with `(1, id)`.
-/
theorem exists_nontrivial_isUniformlyLocallyContractibleWith :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X),
      IsUniformlyLocallyContractibleWith 1 id X :=
  ⟨ℝ, inferInstance, inferInstance, isUniformlyLocallyContractibleWith_id_real⟩

/-- Non-tautology witness: `[Nontrivial]` metric space not ULC for any `(r₀, ρ)`. -/
theorem exists_nontrivial_not_isUniformlyLocallyContractibleWith :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X),
      ∀ (r₀ : ℝ) (ρ : ℝ → ℝ), ¬ IsUniformlyLocallyContractibleWith r₀ ρ X :=
  ⟨ℚ, inferInstance, inferInstance, not_isUniformlyLocallyContractibleWith_rat⟩

/-- Uniform local contractibility of all fibers with a common `(r₀, ρ)` implies
`HasUniformlyLocallyContractibleFibers`. -/
theorem hasUniformlyLocallyContractibleFibers_of_uniform {X Y : Type*} [PseudoMetricSpace X]
    {F : X → Y} {r₀ : ℝ} {ρ : ℝ → ℝ} (hρ : IsContractibilityFunction r₀ ρ)
    (hfib : ∀ y : Y, IsUniformlyLocallyContractibleWith r₀ ρ ↥(F ⁻¹' {y})) :
    HasUniformlyLocallyContractibleFibers F := by
  obtain ⟨hr₀, hρ0, hρ_cont, -⟩ := hρ
  intro x U hU
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hρ_cont (ε / 2) (half_pos hε)
  set s : ℝ := min (r₀ / 2) (min (δ / 2) (ε / 2))
  have hs_pos : 0 < s := lt_min (half_pos hr₀) (lt_min (half_pos hδ) (half_pos hε))
  have hs_lt_r₀ : s < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hρs_lt : ρ s < ε / 2 := by
    have := hδ_prop ⟨hs_pos.le, hs_lt_r₀⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
    rw [hρ0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hr_pos : 0 < s / 2 := half_pos hs_pos
  have hr_lt_ε2 : s / 2 < ε / 2 :=
    (half_lt_self hs_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr_lt_ε : s / 2 < ε := hr_lt_ε2.trans (half_lt_self hε)
  refine ⟨ball x (s / 2), ball_mem_nhds x hr_pos, (ball_subset_ball hr_lt_ε.le).trans hballU,
    fun y ⟨z₀, hz₀_fib, hz₀_ball⟩ ↦ ?_⟩
  let z : ↥(F ⁻¹' {y}) := ⟨z₀, hz₀_fib⟩
  obtain ⟨hball_sub, c, hc⟩ := (hfib y).2 z hs_pos hs_lt_r₀
  have hV_sub_U : F ⁻¹' {y} ∩ ball x (s / 2) ⊆ F ⁻¹' {y} ∩ U :=
    inter_subset_inter_right _ ((ball_subset_ball hr_lt_ε.le).trans hballU)
  let g₁ : C(↥(F ⁻¹' {y} ∩ ball x (s / 2)), ↥(ball z s)) :=
    ⟨fun w ↦ ⟨⟨w.val, w.property.1⟩, mem_ball.mpr <| by
      change dist w.val z₀ < s
      linarith [dist_triangle w.val x z₀, mem_ball.mp w.property.2,
        show dist x z₀ < s / 2 by simpa [dist_comm] using mem_ball.mp hz₀_ball]⟩, by fun_prop⟩
  let g₂ : C(↥(ball z (ρ s)), ↥(F ⁻¹' {y} ∩ U)) :=
    ⟨fun u ↦ ⟨u.val.val, u.val.property, hballU (mem_ball.mpr <| by
      have hu_dist : dist u.val.val z₀ < ρ s := mem_ball.mp u.property
      linarith [dist_triangle u.val.val z₀ x, hu_dist, mem_ball.mp hz₀_ball])⟩, by fun_prop⟩
  have hfac : ContinuousMap.inclusion hV_sub_U =
      g₂.comp ((ContinuousMap.inclusion hball_sub).comp g₁) := by ext; rfl
  refine ⟨hV_sub_U, g₂ c, ?_⟩
  rw [hfac]; exact (ContinuousMap.Homotopic.refl g₂).comp (hc.comp (.refl g₁))

/-- **Compact equivalence of uniform local contractibility of fibers**: on a compact pseudometric
space `X`, `HasUniformlyLocallyContractibleFibers F` holds iff there exists `(r₀, ρ)` making all
fibers `↥(F ⁻¹' {y})` uniformly locally contractible with `(r₀, ρ)`. -/
theorem hasUniformlyLocallyContractibleFibers_iff_uniform_of_compact {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] (F : X → Y) :
    HasUniformlyLocallyContractibleFibers F ↔
      ∃ (r₀ : ℝ) (ρ : ℝ → ℝ), IsContractibilityFunction r₀ ρ ∧
        ∀ y : Y, IsUniformlyLocallyContractibleWith r₀ ρ ↥(F ⁻¹' {y}) := by
  classical
  refine ⟨fun hF ↦ ?_, fun ⟨_, _, hρ, hfib⟩ ↦
    hasUniformlyLocallyContractibleFibers_of_uniform hρ hfib⟩
  have hleb : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ (y : Y) (z : ↥(F ⁻¹' {y})) {r : ℝ}, 0 < r → r ≤ δ →
        IsNullhomotopicIn (ball z r) (ball z ε) := by
    intro ε hε
    have hex : ∀ x : X, ∃ (V : Set X) (η : ℝ), 0 < η ∧ η ≤ ε / 4 ∧ ball x (2 * η) ⊆ V ∧
        ∀ y : Y, (F ⁻¹' {y} ∩ V).Nonempty →
          IsNullhomotopicIn (F ⁻¹' {y} ∩ V) (F ⁻¹' {y} ∩ ball x (ε / 2)) := fun x ↦ by
      obtain ⟨V, hV_nhds, _, hV_fib⟩ := hF x (ball_mem_nhds x (half_pos hε))
      obtain ⟨r_x, hr_x, hball_V⟩ := Metric.mem_nhds_iff.mp hV_nhds
      exact ⟨V, min (r_x / 3) (ε / 4), lt_min (by positivity) (by positivity), min_le_right _ _,
        (ball_subset_ball (by linarith [min_le_left (r_x / 3) (ε / 4)])).trans hball_V, hV_fib⟩
    choose V η hη_pos hη_le hball_V hV_fib using hex
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X ↦ ball x (η x)) (fun _ ↦ isOpen_ball)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (hη_pos x)⟩)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨ε / 2, half_pos hε, (half_lt_self hε).le,
        fun _ z ↦ False.elim (by simpa using hs_cov (mem_univ z.val))⟩
    · set δ : ℝ := min ε (s.inf' hs_ne η)
      refine ⟨δ, lt_min hε ((Finset.lt_inf'_iff _).mpr fun x _ ↦ hη_pos x), min_le_left _ _,
        fun y z {r} hr_pos hr_le ↦ ?_⟩
      obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp (hs_cov (mem_univ z.val))
      have hδ_le_η : δ ≤ η x := (min_le_right _ _).trans (Finset.inf'_le η hxs)
      have hzx_dist : dist z.val x < η x := mem_ball.mp hzx
      obtain ⟨hsub_x, c, hc⟩ := hV_fib x y
        ⟨z.val, z.property, hball_V x (mem_ball.mpr (by linarith [hη_pos x]))⟩
      have hball_r_ε : ball z r ⊆ ball z ε := ball_subset_ball (hr_le.trans (min_le_left _ _))
      let g₁ : C(↥(ball z r), ↥(F ⁻¹' {y} ∩ V x)) :=
        ⟨fun w ↦ ⟨w.val.val, w.val.property, hball_V x (mem_ball.mpr <| by
          have hw_dist : dist w.val.val z.val < r := mem_ball.mp w.property
          linarith [dist_triangle w.val.val z.val x, hw_dist])⟩, by fun_prop⟩
      let g₂ : C(↥(F ⁻¹' {y} ∩ ball x (ε / 2)), ↥(ball z ε)) :=
        ⟨fun u ↦ ⟨⟨u.val, u.property.1⟩, mem_ball.mpr <| by
          change dist u.val z.val < ε
          linarith [dist_triangle u.val x z.val, mem_ball.mp u.property.2, hη_le x,
            show dist x z.val < η x by simpa [dist_comm] using hzx_dist]⟩, by fun_prop⟩
      have hfac : ContinuousMap.inclusion hball_r_ε =
          g₂.comp ((ContinuousMap.inclusion hsub_x).comp g₁) := by ext; rfl
      refine ⟨hball_r_ε, g₂ c, ?_⟩
      rw [hfac]; exact (ContinuousMap.Homotopic.refl g₂).comp (hc.comp (.refl g₁))
  choose δ₀ hδ₀_pos hδ₀_le hδ₀_null using fun n : ℕ ↦ hleb (1 / ((n : ℝ) + 1)) (by positivity)
  let d : ℕ → ℝ := Nat.rec (δ₀ 0) fun n prev ↦ min (prev / 2) (δ₀ (n + 1))
  have hd_pos : ∀ n, 0 < d n := fun n ↦ by
    induction n with
    | zero => exact hδ₀_pos 0
    | succ n ih => exact lt_min (half_pos ih) (hδ₀_pos (n + 1))
  have hd_le_δ₀ : ∀ n, d n ≤ δ₀ n := fun n ↦ by cases n <;> [exact le_rfl; exact min_le_right _ _]
  have hd_anti : StrictAnti d :=
    strictAnti_nat_of_succ_lt fun n ↦ (min_le_left _ _).trans_lt (half_lt_self (hd_pos n))
  have hd_le_inv : ∀ n, d n ≤ 1 / ((n : ℝ) + 1) := fun n ↦ (hd_le_δ₀ n).trans (hδ₀_le n)
  have hex_find : ∀ {t : ℝ}, 0 < t → ∃ k : ℕ, d k ≤ t := fun {t} ht ↦
    let ⟨k, hk⟩ := exists_nat_one_div_lt ht; ⟨k, (hd_le_inv k).trans hk.le⟩
  let idx (t : ℝ) (ht : 0 < t) : ℕ :=
    @Nat.find (fun k ↦ d k ≤ t) (Classical.decPred _) (hex_find ht)
  have idx_spec {t : ℝ} (ht : 0 < t) : d (idx t ht) ≤ t :=
    @Nat.find_spec (fun k ↦ d k ≤ t) (Classical.decPred _) (hex_find ht)
  have idx_min {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : m < idx t ht) : t < d m :=
    not_le.mp (@Nat.find_min (fun k ↦ d k ≤ t) (Classical.decPred _) (hex_find ht) m hm)
  set r₀ : ℝ := d 0
  let ρ (t : ℝ) : ℝ :=
    @dite ℝ (t ≤ 0) (Classical.propDecidable _) (fun _ ↦ 0) fun ht0 ↦
      @ite ℝ (t < r₀) (Classical.propDecidable _)
        (1 / (((idx t (not_le.mp ht0) - 1 : ℕ) : ℝ) + 1)) t
  have hρ_zero : ρ 0 = 0 := by
    dsimp only [ρ]
    split_ifs with h
    · rfl
    · exact absurd le_rfl h
  have hρ_mem : ∀ {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < r₀),
      1 ≤ idx t ht_pos ∧ d (idx t ht_pos) ≤ t ∧ t < d (idx t ht_pos - 1) ∧
        ρ t = 1 / (((idx t ht_pos - 1 : ℕ) : ℝ) + 1) := fun {t} ht_pos ht_lt ↦ by
    have hk_spec := idx_spec ht_pos
    have hk_ge : 1 ≤ idx t ht_pos :=
      Nat.one_le_iff_ne_zero.mpr fun hk0 ↦
        not_lt_of_ge (by change d 0 ≤ t; rw [← hk0]; exact hk_spec) ht_lt
    refine ⟨hk_ge, hk_spec, idx_min ht_pos (by omega), ?_⟩
    dsimp only [ρ]
    split_ifs with h1
    · exact absurd ht_pos (not_lt.mpr h1)
    · rfl
  have hρ_ge : ∀ t ∈ Ico 0 r₀, t ≤ ρ t := fun t ⟨ht0, htr⟩ ↦
    (eq_or_lt_of_le ht0).elim (fun h ↦ by simp [← h, hρ_zero]) fun ht_pos ↦ by
      obtain ⟨-, -, hprev, hρ_eq⟩ := hρ_mem ht_pos htr
      exact hρ_eq ▸ hprev.le.trans (hd_le_inv _)
  have hρ_cont : ContinuousWithinAt ρ (Ico 0 r₀) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨d N, hd_pos N, fun t ht hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [hρ_zero] using hε
    · have ht_lt_dN : t < d N := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist
      obtain ⟨_, hk_spec, -, hρ_eq⟩ := hρ_mem ht_pos ht.2
      have hN_lt_k : N < idx t ht_pos := by
        by_contra hle
        exact not_lt_of_ge (hd_anti.antitone (not_lt.mp hle)) (lt_of_le_of_lt hk_spec ht_lt_dN)
      have hρ_pos : 0 < ρ t := by rw [hρ_eq]; positivity
      rw [hρ_zero, Real.dist_eq, sub_zero, abs_of_pos hρ_pos, hρ_eq]
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (show N ≤ idx t ht_pos - 1 by omega) 1)).trans_lt hN
  have hcf : IsContractibilityFunction r₀ ρ := ⟨hd_pos 0, hρ_zero, hρ_cont, hρ_ge⟩
  refine ⟨r₀, ρ, hcf, fun y ↦ ⟨hcf, fun z {r} hr_pos hr_lt ↦ ?_⟩⟩
  obtain ⟨-, -, hprev, hρ_eq⟩ := hρ_mem hr_pos hr_lt
  exact hρ_eq ▸ hδ₀_null (idx r hr_pos - 1) y z hr_pos (hprev.le.trans (hd_le_δ₀ _))

end Metric

end PaperLib
