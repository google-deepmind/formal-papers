module

public import PaperLib.Meta.Megatheorem
public import PaperLib.SetTheory.FineStructureDeterminacy.CombinatorialPrinciples
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.ForcingAxioms
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelCombinatorics

import PaperLib.SetTheory.FineStructureDeterminacy.JensenGCH
import PaperLib.SetTheory.IteratedProperForcing.ModelCardArith
import PaperLib.SetTheory.IteratedProperForcing.ModelReflection
import PaperLib.SetTheory.IteratedProperForcing.PfaForcingExt
import PaperLib.SetTheory.IteratedProperForcing.ProperClasses

/-!
# Relativized Internal Topologies and Dow Compacta in Transitive $\mathrm{ZFC}$ Models

standard Lean axioms relativized general topology inside an arbitrary transitive class
`M : ZFClass.{u}` and canonical relative-consistency infrastructure for Dow compacta under
$\mathrm{MA} + (\mathfrak{c} = \aleph_2)$, built on
`PaperLib.SetTheory.IteratedProperForcing.ModelForcing.ForcingAxioms` and
`PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelCombinatorics`:

1. **Relativized internal topology in a transitive class `M : ZFClass.{u}`**:
   - `ZFClass.IsModelTopology`, `ZFClass.IsModelCompactSub`, `ZFClass.IsModelCompact`,
     `ZFClass.IsModelHausdorff`, `ZFClass.IsModelCountablyTight`,
     `ZFClass.IsModelFirstCountableAt`, `ZFClass.IsModelFirstCountable`,
     `ZFClass.IsModelOmegaOneFree`, `ZFClass.IsModelDenseSubspace`,
     `ZFClass.IsModelFirstCountableSubspace`,
     `ZFClass.IsModelInitiallyOmegaOneCompactSubspace`, and `ZFClass.IsModelDowCompactum`,
     each paired with its `_def` and `@[simp, grind =]` / `@[grind =]` `_iff` API.
2. **Internal topological deductions, base cases, and sharpness (unmarked, standard axioms)**:
   - Ambient finite intersections `ZFClass.modelInterIn` (`ZFClass.modelInterIn_def`,
     `ZFClass.mem_modelInterIn_iff`, `ZFClass.modelInterIn_empty`,
     `ZFClass.modelInterIn_insert`, `ZFClass.IsZFModel.modelInterIn_mem_of_isModelFinite`),
     first-order disjointness `ZFClass.isDef_disjoint`, closed-subset compactness
     `ZFClass.IsZFModel.isModelCompactSub_of_compl_open`, separation of points from compact
     subsets `ZFClass.IsZFModel.exists_disjoint_open_point_compact`, internal regularity of
     compact Hausdorff spaces
     `ZFClass.IsZFModel.exists_open_closure_subset_of_compact_hausdorff`, and dense-subspace
     local character transfer `ZFClass.IsZFModel.isModelFirstCountableAt_of_dense_subspace`.
   - Base-case and hypothesis-sharpness witnesses: the discrete one-point space `{∅}` in
     `Set.univ` satisfies `IsModelTopology`, `IsModelCompact`, `IsModelHausdorff`,
     `IsModelCountablyTight`, `IsModelFirstCountable`, and `IsModelOmegaOneFree`
     (`ZFClass.isModelTopology_singleton_univ_base`), while `∅ : ZFClass.{u}` is not a
     $\mathrm{ZFC}$ model and admits no generic extension modeling $\mathrm{ZFC}$
     (`ZFClass.not_isZFCModel_empty_and_genericExtension_sharpness`).
3. **Canonical $\mathrm{ZFC}$ megatheorem pillar and `@[megatheorem_corollary]` realization**:
   - `ZFClass.dow_exists_ma_continuum_aleph_two_dowCompactum` (Dow 2016, *Topology Appl.* 197,
     75–101, Corollary 5.5): over any transitive $\mathrm{ZFC} + \mathrm{GCH}$ model `M`, there
     exists an $M$-proper forcing poset in `M` whose generic extensions $M[G]$ model
     $(\mathfrak{c} = \aleph_2) + \mathrm{MA}$ and contain an internal Dow compactum.
   - `ZFClass.exists_countable_ma_continuum_aleph_two_dowCompactum`: countable transitive
     $\mathrm{ZFC}$ model realization obtained under standard Lean axioms by reflecting $L$ to a
     countable transitive elementary submodel modeling $\mathrm{ZFC} + \mathrm{GCH}$ and taking a
     generic filter via countable Rasiowa–Sikorski.

## Main declarations

- `ZFClass.IsModelTopology`, `ZFClass.IsModelCompactSub`, `ZFClass.IsModelCompact`,
  `ZFClass.IsModelHausdorff`, `ZFClass.IsModelCountablyTight`,
  `ZFClass.IsModelFirstCountableAt`, `ZFClass.IsModelFirstCountable`,
  `ZFClass.IsModelOmegaOneFree`, `ZFClass.IsModelDenseSubspace`,
  `ZFClass.IsModelFirstCountableSubspace`, `ZFClass.IsModelInitiallyOmegaOneCompactSubspace`,
  `ZFClass.IsModelDowCompactum`.
- `ZFClass.modelInterIn`, `ZFClass.modelInterIn_def`, `ZFClass.mem_modelInterIn_iff`,
  `ZFClass.modelInterIn_empty`, `ZFClass.modelInterIn_insert`,
  `ZFClass.IsZFModel.modelInterIn_mem_of_isModelFinite`, `ZFClass.isDef_disjoint`,
  `ZFClass.IsZFModel.isModelCompactSub_of_compl_open`,
  `ZFClass.IsZFModel.exists_disjoint_open_point_compact`,
  `ZFClass.IsZFModel.exists_open_closure_subset_of_compact_hausdorff`,
  `ZFClass.IsZFModel.isModelFirstCountableAt_of_dense_subspace`.
- `ZFClass.isModelTopology_singleton_univ_base`,
  `ZFClass.not_isZFCModel_empty_and_genericExtension_sharpness`.
- `ZFClass.dow_exists_ma_continuum_aleph_two_dowCompactum`,
  `ZFClass.exists_countable_ma_continuum_aleph_two_dowCompactum`.

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped Cardinal Ordinal
open Cardinal Order Ordinal

namespace ZFClass

/-! ### 1. Relativized Internal Topology in a Transitive Class `M` -/

section ModelTopologyDefs

/-- `M.IsModelTopology X τ` asserts that `(X, τ) ∈ M` is an internal topological space inside a
class `M`: every `U ∈ τ` is a subset of `X`, `∅ ∈ τ`, `X ∈ τ`, `τ` is closed under binary
intersections, and `τ` is closed under arbitrary unions `𝒰.sUnion` of subfamilies `𝒰 ∈ M` with
`𝒰 ⊆ τ`. -/
def IsModelTopology (M : ZFClass.{u}) (X τ : ZFSet.{u}) : Prop :=
  X ∈ M ∧ τ ∈ M ∧ (∀ U ∈ τ, U ⊆ X) ∧ ∅ ∈ τ ∧ X ∈ τ ∧
    (∀ U ∈ τ, ∀ V ∈ τ, U ∩ V ∈ τ) ∧
    ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → 𝒰.sUnion ∈ τ

/-- Definitional expansion of `ZFClass.IsModelTopology`. -/
theorem isModelTopology_def (M : ZFClass.{u}) (X τ : ZFSet.{u}) :
    M.IsModelTopology X τ =
      (X ∈ M ∧ τ ∈ M ∧ (∀ U ∈ τ, U ⊆ X) ∧ ∅ ∈ τ ∧ X ∈ τ ∧
        (∀ U ∈ τ, ∀ V ∈ τ, U ∩ V ∈ τ) ∧
        ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → 𝒰.sUnion ∈ τ) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelTopology`. -/
@[simp, grind =]
theorem isModelTopology_iff {M : ZFClass.{u}} {X τ : ZFSet.{u}} :
    M.IsModelTopology X τ ↔
      X ∈ M ∧ τ ∈ M ∧ (∀ U ∈ τ, U ⊆ X) ∧ ∅ ∈ τ ∧ X ∈ τ ∧
        (∀ U ∈ τ, ∀ V ∈ τ, U ∩ V ∈ τ) ∧
        ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → 𝒰.sUnion ∈ τ := by
  rfl

/-- `M.IsModelCompactSub X τ K` asserts that `K ⊆ X` is internally compact in `(X, τ)` inside `M`:
every open cover `𝒰 ∈ M` (`𝒰 ⊆ τ`, `K ⊆ 𝒰.sUnion`) admits an `M`-finite subcover `ℱ ∈ M`. -/
def IsModelCompactSub (M : ZFClass.{u}) (X τ K : ZFSet.{u}) : Prop :=
  K ⊆ X ∧ ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → K ⊆ 𝒰.sUnion →
    ∃ ℱ ∈ M, ℱ ⊆ 𝒰 ∧ M.IsModelFinite ℱ ∧ K ⊆ ℱ.sUnion

/-- Definitional expansion of `ZFClass.IsModelCompactSub`. -/
theorem isModelCompactSub_def (M : ZFClass.{u}) (X τ K : ZFSet.{u}) :
    M.IsModelCompactSub X τ K =
      (K ⊆ X ∧ ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → K ⊆ 𝒰.sUnion →
        ∃ ℱ ∈ M, ℱ ⊆ 𝒰 ∧ M.IsModelFinite ℱ ∧ K ⊆ ℱ.sUnion) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelCompactSub`. -/
@[simp, grind =]
theorem isModelCompactSub_iff {M : ZFClass.{u}} {X τ K : ZFSet.{u}} :
    M.IsModelCompactSub X τ K ↔
      K ⊆ X ∧ ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → K ⊆ 𝒰.sUnion →
        ∃ ℱ ∈ M, ℱ ⊆ 𝒰 ∧ M.IsModelFinite ℱ ∧ K ⊆ ℱ.sUnion := by
  rfl

/-- `M.IsModelCompact X τ` asserts that `(X, τ)` is internally compact in `M`. -/
def IsModelCompact (M : ZFClass.{u}) (X τ : ZFSet.{u}) : Prop :=
  M.IsModelCompactSub X τ X

/-- Definitional expansion of `ZFClass.IsModelCompact`. -/
theorem isModelCompact_def (M : ZFClass.{u}) (X τ : ZFSet.{u}) :
    M.IsModelCompact X τ = M.IsModelCompactSub X τ X := by
  rfl

/-- Logical characterization of `ZFClass.IsModelCompact`. -/
@[simp, grind =]
theorem isModelCompact_iff {M : ZFClass.{u}} {X τ : ZFSet.{u}} :
    M.IsModelCompact X τ ↔ M.IsModelCompactSub X τ X := by
  rfl

/-- `IsModelHausdorff X τ` asserts that `(X, τ)` satisfies the Hausdorff ($T_2$) separation axiom:
distinct points of `X` admit disjoint neighborhoods in `τ`. -/
def IsModelHausdorff (X τ : ZFSet.{u}) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ U ∈ τ, ∃ V ∈ τ, x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅

/-- Definitional expansion of `ZFClass.IsModelHausdorff`. -/
theorem isModelHausdorff_def (X τ : ZFSet.{u}) :
    IsModelHausdorff X τ =
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ U ∈ τ, ∃ V ∈ τ, x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelHausdorff`. -/
@[simp, grind =]
theorem isModelHausdorff_iff {X τ : ZFSet.{u}} :
    IsModelHausdorff X τ ↔
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ U ∈ τ, ∃ V ∈ τ, x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅ := by
  rfl

/-- `M.IsModelCountablyTight X τ` asserts that `(X, τ)` has countable tightness inside `M`: for
every `A ∈ M` with `A ⊆ X` and every `x ∈ X` in the `τ`-closure of `A`, there exists an
`M`-countable subset `B ∈ M` of `A` whose `τ`-closure still contains `x`. -/
def IsModelCountablyTight (M : ZFClass.{u}) (X τ : ZFSet.{u}) : Prop :=
  ∀ A ∈ M, A ⊆ X → ∀ x ∈ X, (∀ U ∈ τ, x ∈ U → (U ∩ A) ≠ ∅) →
    ∃ B ∈ M, B ⊆ A ∧ M.IsModelCountable B ∧ ∀ U ∈ τ, x ∈ U → (U ∩ B) ≠ ∅

/-- Definitional expansion of `ZFClass.IsModelCountablyTight`. -/
theorem isModelCountablyTight_def (M : ZFClass.{u}) (X τ : ZFSet.{u}) :
    M.IsModelCountablyTight X τ =
      (∀ A ∈ M, A ⊆ X → ∀ x ∈ X, (∀ U ∈ τ, x ∈ U → (U ∩ A) ≠ ∅) →
        ∃ B ∈ M, B ⊆ A ∧ M.IsModelCountable B ∧ ∀ U ∈ τ, x ∈ U → (U ∩ B) ≠ ∅) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelCountablyTight`. -/
@[grind =]
theorem isModelCountablyTight_iff {M : ZFClass.{u}} {X τ : ZFSet.{u}} :
    M.IsModelCountablyTight X τ ↔
      ∀ A ∈ M, A ⊆ X → ∀ x ∈ X, (∀ U ∈ τ, x ∈ U → (U ∩ A) ≠ ∅) →
        ∃ B ∈ M, B ⊆ A ∧ M.IsModelCountable B ∧ ∀ U ∈ τ, x ∈ U → (U ∩ B) ≠ ∅ := by
  rfl

/-- `M.IsModelFirstCountableAt X τ x` asserts that `x ∈ X` admits an `M`-countable open
neighborhood base `ℬ ∈ M` in `(X, τ)`. -/
def IsModelFirstCountableAt (M : ZFClass.{u}) (X τ x : ZFSet.{u}) : Prop :=
  x ∈ X ∧ ∃ ℬ ∈ M, ℬ ⊆ τ ∧ M.IsModelCountable ℬ ∧
    (∀ B ∈ ℬ, x ∈ B) ∧ ∀ U ∈ τ, x ∈ U → ∃ B ∈ ℬ, B ⊆ U

/-- Definitional expansion of `ZFClass.IsModelFirstCountableAt`. -/
theorem isModelFirstCountableAt_def (M : ZFClass.{u}) (X τ x : ZFSet.{u}) :
    M.IsModelFirstCountableAt X τ x =
      (x ∈ X ∧ ∃ ℬ ∈ M, ℬ ⊆ τ ∧ M.IsModelCountable ℬ ∧
        (∀ B ∈ ℬ, x ∈ B) ∧ ∀ U ∈ τ, x ∈ U → ∃ B ∈ ℬ, B ⊆ U) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelFirstCountableAt`. -/
@[grind =]
theorem isModelFirstCountableAt_iff {M : ZFClass.{u}} {X τ x : ZFSet.{u}} :
    M.IsModelFirstCountableAt X τ x ↔
      x ∈ X ∧ ∃ ℬ ∈ M, ℬ ⊆ τ ∧ M.IsModelCountable ℬ ∧
        (∀ B ∈ ℬ, x ∈ B) ∧ ∀ U ∈ τ, x ∈ U → ∃ B ∈ ℬ, B ⊆ U := by
  rfl

/-- `M.IsModelFirstCountable X τ` asserts that `(X, τ)` is internally first-countable at every
point `x ∈ X` inside `M`. -/
def IsModelFirstCountable (M : ZFClass.{u}) (X τ : ZFSet.{u}) : Prop :=
  ∀ x ∈ X, M.IsModelFirstCountableAt X τ x

/-- Definitional expansion of `ZFClass.IsModelFirstCountable`. -/
theorem isModelFirstCountable_def (M : ZFClass.{u}) (X τ : ZFSet.{u}) :
    M.IsModelFirstCountable X τ = ∀ x ∈ X, M.IsModelFirstCountableAt X τ x := by
  rfl

/-- Logical characterization of `ZFClass.IsModelFirstCountable`. -/
@[simp, grind =]
theorem isModelFirstCountable_iff {M : ZFClass.{u}} {X τ : ZFSet.{u}} :
    M.IsModelFirstCountable X τ ↔ ∀ x ∈ X, M.IsModelFirstCountableAt X τ x := by
  rfl

/-- `M.IsModelOmegaOneFree X τ` asserts that `(X, τ)` is internally $\omega_1$-free inside `M`:
no injective $(\omega_1)^M$-sequence `s ∈ M` in `X` converges in `τ` to a point `x ∈ X`. -/
def IsModelOmegaOneFree (M : ZFClass.{u}) (X τ : ZFSet.{u}) : Prop :=
  ¬ ∃ s ∈ M, ∃ x ∈ X, ZFSet.IsZFInjection M.modelOmegaOne.toZFSet X s ∧
    ∀ U ∈ τ, x ∈ U → ∃ α < M.modelOmegaOne, ∀ β < M.modelOmegaOne, α ≤ β →
      ∀ y, ZFSet.pair β.toZFSet y ∈ s → y ∈ U

/-- Definitional expansion of `ZFClass.IsModelOmegaOneFree`. -/
theorem isModelOmegaOneFree_def (M : ZFClass.{u}) (X τ : ZFSet.{u}) :
    M.IsModelOmegaOneFree X τ =
      (¬ ∃ s ∈ M, ∃ x ∈ X, ZFSet.IsZFInjection M.modelOmegaOne.toZFSet X s ∧
        ∀ U ∈ τ, x ∈ U → ∃ α < M.modelOmegaOne, ∀ β < M.modelOmegaOne, α ≤ β →
          ∀ y, ZFSet.pair β.toZFSet y ∈ s → y ∈ U) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelOmegaOneFree`. -/
@[grind =]
theorem isModelOmegaOneFree_iff {M : ZFClass.{u}} {X τ : ZFSet.{u}} :
    M.IsModelOmegaOneFree X τ ↔
      ¬ ∃ s ∈ M, ∃ x ∈ X, ZFSet.IsZFInjection M.modelOmegaOne.toZFSet X s ∧
        ∀ U ∈ τ, x ∈ U → ∃ α < M.modelOmegaOne, ∀ β < M.modelOmegaOne, α ≤ β →
          ∀ y, ZFSet.pair β.toZFSet y ∈ s → y ∈ U := by
  rfl

/-- `IsModelDenseSubspace X τ Y` asserts that `Y ⊆ X` meets every nonempty open set `U ∈ τ`. -/
def IsModelDenseSubspace (X τ Y : ZFSet.{u}) : Prop :=
  Y ⊆ X ∧ ∀ U ∈ τ, U ≠ ∅ → U ∩ Y ≠ ∅

/-- Definitional expansion of `ZFClass.IsModelDenseSubspace`. -/
theorem isModelDenseSubspace_def (X τ Y : ZFSet.{u}) :
    IsModelDenseSubspace X τ Y = (Y ⊆ X ∧ ∀ U ∈ τ, U ≠ ∅ → U ∩ Y ≠ ∅) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelDenseSubspace`. -/
@[simp, grind =]
theorem isModelDenseSubspace_iff {X τ Y : ZFSet.{u}} :
    IsModelDenseSubspace X τ Y ↔ Y ⊆ X ∧ ∀ U ∈ τ, U ≠ ∅ → U ∩ Y ≠ ∅ := by
  rfl

/-- `M.IsModelFirstCountableSubspace X τ Y` asserts that the subspace `Y ⊆ X` of `(X, τ)` is
internally first-countable inside `M`. -/
def IsModelFirstCountableSubspace (M : ZFClass.{u}) (X τ Y : ZFSet.{u}) : Prop :=
  Y ⊆ X ∧ ∀ y ∈ Y, ∃ ℬ ∈ M, ℬ ⊆ τ ∧ M.IsModelCountable ℬ ∧
    (∀ B ∈ ℬ, y ∈ B) ∧ ∀ U ∈ τ, y ∈ U → ∃ B ∈ ℬ, B ∩ Y ⊆ U ∩ Y

/-- Definitional expansion of `ZFClass.IsModelFirstCountableSubspace`. -/
theorem isModelFirstCountableSubspace_def (M : ZFClass.{u}) (X τ Y : ZFSet.{u}) :
    M.IsModelFirstCountableSubspace X τ Y =
      (Y ⊆ X ∧ ∀ y ∈ Y, ∃ ℬ ∈ M, ℬ ⊆ τ ∧ M.IsModelCountable ℬ ∧
        (∀ B ∈ ℬ, y ∈ B) ∧ ∀ U ∈ τ, y ∈ U → ∃ B ∈ ℬ, B ∩ Y ⊆ U ∩ Y) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelFirstCountableSubspace`. -/
@[grind =]
theorem isModelFirstCountableSubspace_iff {M : ZFClass.{u}} {X τ Y : ZFSet.{u}} :
    M.IsModelFirstCountableSubspace X τ Y ↔
      Y ⊆ X ∧ ∀ y ∈ Y, ∃ ℬ ∈ M, ℬ ⊆ τ ∧ M.IsModelCountable ℬ ∧
        (∀ B ∈ ℬ, y ∈ B) ∧ ∀ U ∈ τ, y ∈ U → ∃ B ∈ ℬ, B ∩ Y ⊆ U ∩ Y := by
  rfl

/-- `M.IsModelInitiallyOmegaOneCompactSubspace X τ Y` asserts that `Y ⊆ X` and every open cover
`𝒰 ∈ M` of `Y` (`𝒰 ⊆ τ`, `Y ⊆ 𝒰.sUnion`) admitting an `M`-injection into `M.modelOmegaOne.toZFSet`
has an `M`-finite subcover `ℱ ∈ M`. -/
def IsModelInitiallyOmegaOneCompactSubspace (M : ZFClass.{u}) (X τ Y : ZFSet.{u}) : Prop :=
  Y ⊆ X ∧ ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → Y ⊆ 𝒰.sUnion →
    (∃ f ∈ M, ZFSet.IsZFInjection 𝒰 M.modelOmegaOne.toZFSet f) →
    ∃ ℱ ∈ M, ℱ ⊆ 𝒰 ∧ M.IsModelFinite ℱ ∧ Y ⊆ ℱ.sUnion

/-- Definitional expansion of `ZFClass.IsModelInitiallyOmegaOneCompactSubspace`. -/
theorem isModelInitiallyOmegaOneCompactSubspace_def (M : ZFClass.{u}) (X τ Y : ZFSet.{u}) :
    M.IsModelInitiallyOmegaOneCompactSubspace X τ Y =
      (Y ⊆ X ∧ ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → Y ⊆ 𝒰.sUnion →
        (∃ f ∈ M, ZFSet.IsZFInjection 𝒰 M.modelOmegaOne.toZFSet f) →
        ∃ ℱ ∈ M, ℱ ⊆ 𝒰 ∧ M.IsModelFinite ℱ ∧ Y ⊆ ℱ.sUnion) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelInitiallyOmegaOneCompactSubspace`. -/
@[grind =]
theorem isModelInitiallyOmegaOneCompactSubspace_iff {M : ZFClass.{u}} {X τ Y : ZFSet.{u}} :
    M.IsModelInitiallyOmegaOneCompactSubspace X τ Y ↔
      Y ⊆ X ∧ ∀ 𝒰 ∈ M, 𝒰 ⊆ τ → Y ⊆ 𝒰.sUnion →
        (∃ f ∈ M, ZFSet.IsZFInjection 𝒰 M.modelOmegaOne.toZFSet f) →
        ∃ ℱ ∈ M, ℱ ⊆ 𝒰 ∧ M.IsModelFinite ℱ ∧ Y ⊆ ℱ.sUnion := by
  rfl

/-- `M.IsModelDowCompactum X τ Y` asserts that `(X, τ)` is an internal Dow compactum in `M`
witnessed by the proper dense subspace `Y ∈ M`: `(X, τ)` is an internal compact Hausdorff space of
countable tightness in `M`, `Y ⊂ X` is a proper dense subspace that is internally first-countable
and initially $\omega_1$-compact in `M`, and every internally compact subset `K ∈ M` of `X`
disjoint from `Y` is `M`-finite. -/
def IsModelDowCompactum (M : ZFClass.{u}) (X τ Y : ZFSet.{u}) : Prop :=
  M.IsModelTopology X τ ∧
    M.IsModelCompact X τ ∧
    IsModelHausdorff X τ ∧
    M.IsModelCountablyTight X τ ∧
    Y ∈ M ∧
    Y ⊂ X ∧
    IsModelDenseSubspace X τ Y ∧
    M.IsModelFirstCountableSubspace X τ Y ∧
    M.IsModelInitiallyOmegaOneCompactSubspace X τ Y ∧
    ∀ K ∈ M, M.IsModelCompactSub X τ K → K ∩ Y = ∅ → M.IsModelFinite K

/-- Definitional expansion of `ZFClass.IsModelDowCompactum`. -/
theorem isModelDowCompactum_def (M : ZFClass.{u}) (X τ Y : ZFSet.{u}) :
    M.IsModelDowCompactum X τ Y =
      (M.IsModelTopology X τ ∧
        M.IsModelCompact X τ ∧
        IsModelHausdorff X τ ∧
        M.IsModelCountablyTight X τ ∧
        Y ∈ M ∧
        Y ⊂ X ∧
        IsModelDenseSubspace X τ Y ∧
        M.IsModelFirstCountableSubspace X τ Y ∧
        M.IsModelInitiallyOmegaOneCompactSubspace X τ Y ∧
        ∀ K ∈ M, M.IsModelCompactSub X τ K → K ∩ Y = ∅ → M.IsModelFinite K) := by
  rfl

/-- Logical characterization of `ZFClass.IsModelDowCompactum`. -/
@[grind =]
theorem isModelDowCompactum_iff {M : ZFClass.{u}} {X τ Y : ZFSet.{u}} :
    M.IsModelDowCompactum X τ Y ↔
      M.IsModelTopology X τ ∧
        M.IsModelCompact X τ ∧
        IsModelHausdorff X τ ∧
        M.IsModelCountablyTight X τ ∧
        Y ∈ M ∧
        Y ⊂ X ∧
        IsModelDenseSubspace X τ Y ∧
        M.IsModelFirstCountableSubspace X τ Y ∧
        M.IsModelInitiallyOmegaOneCompactSubspace X τ Y ∧
        ∀ K ∈ M, M.IsModelCompactSub X τ K → K ∩ Y = ∅ → M.IsModelFinite K := by
  rfl

end ModelTopologyDefs

/-! ### 2. Internal Topological Deductions in Transitive $\mathrm{ZF}$ Models -/

section InternalDeductions

/-- Ambient intersection of a family `ℱ : ZFSet.{u}` inside a carrier set `X : ZFSet.{u}`:
`{z ∈ X | ∀ F ∈ ℱ, z ∈ F}` (so the empty intersection equals `X`). -/
def modelInterIn (X ℱ : ZFSet.{u}) : ZFSet.{u} :=
  X.sep fun z ↦ ∀ F ∈ ℱ, z ∈ F

/-- Definitional expansion of `ZFClass.modelInterIn`. -/
theorem modelInterIn_def (X ℱ : ZFSet.{u}) :
    modelInterIn X ℱ = X.sep fun z ↦ ∀ F ∈ ℱ, z ∈ F := by
  rfl

/-- Membership characterization for `ZFClass.modelInterIn`. -/
@[simp, grind =]
theorem mem_modelInterIn_iff {X ℱ z : ZFSet.{u}} :
    z ∈ modelInterIn X ℱ ↔ z ∈ X ∧ ∀ F ∈ ℱ, z ∈ F := by
  exact ZFSet.mem_sep

/-- The ambient intersection of the empty family inside `X` is `X`. -/
@[simp]
theorem modelInterIn_empty (X : ZFSet.{u}) : modelInterIn X ∅ = X := by
  ext z
  simp [modelInterIn]

/-- Inserting a set `F` into `ℱ` intersects `modelInterIn X ℱ` with `F`. -/
@[simp]
theorem modelInterIn_insert (X F ℱ : ZFSet.{u}) :
    modelInterIn X (insert F ℱ) = F ∩ modelInterIn X ℱ := by
  ext z
  simp only [mem_modelInterIn_iff, ZFSet.mem_inter, ZFSet.mem_insert_iff]
  exact ⟨fun ⟨hzX, hall⟩ ↦ ⟨hall F (.inl rfl), hzX, fun G hG ↦ hall G (.inr hG)⟩,
    fun ⟨hzF, hzX, hall⟩ ↦ ⟨hzX, fun G hG ↦ hG.elim (· ▸ hzF) (hall G)⟩⟩

/-- Every `M`-finite open family `ℱ ⊆ τ` in an internal topological space `(X, τ)` in a transitive
$\mathrm{ZF}$ model `M` has open ambient intersection `modelInterIn X ℱ ∈ τ`. -/
theorem IsZFModel.modelInterIn_mem_of_isModelFinite {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {X τ ℱ : ZFSet.{u}} (htop : M.IsModelTopology X τ) (hℱsub : ℱ ⊆ τ)
    (hℱfin : M.IsModelFinite ℱ) : modelInterIn X ℱ ∈ τ := by
  obtain ⟨hℱM, hℱlt⟩ := hZF.isModelFinite_iff_card_lt_aleph0.mp hℱfin
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hℱlt
  clear hℱlt
  induction n generalizing ℱ with
  | zero =>
    have hℱ0 : ℱ = ∅ := by
      ext F
      refine ⟨fun hF ↦ ?_, fun hF ↦ (ZFSet.notMem_empty F hF).elim⟩
      have h1 : (1 : Cardinal.{u}) ≤ ℱ.card := by
        have hs : ({F} : ZFSet.{u}) ⊆ ℱ := fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ hF
        have hc := ZFSet.card_le_of_subset hs
        rwa [show ({F} : ZFSet.{u}) = insert F ∅ from rfl,
          ZFSet.card_insert_of_notMem (ZFSet.notMem_empty F), ZFSet.card_empty, zero_add] at hc
      rw [hn, Nat.cast_zero] at h1
      exact (not_le_of_gt zero_lt_one h1).elim
    rw [hℱ0, modelInterIn_empty]
    exact htop.2.2.2.2.1
  | succ m ih =>
    have hne : ∃ F, F ∈ ℱ := by
      by_contra h
      have hℱ0 : ℱ = ∅ := ZFSet.ext fun F ↦
        ⟨fun hF ↦ (h ⟨F, hF⟩).elim, fun hF ↦ (ZFSet.notMem_empty F hF).elim⟩
      rw [hℱ0, ZFSet.card_empty] at hn
      exact Nat.succ_ne_zero m (Nat.cast_injective (R := Cardinal.{u}) hn.symm)
    obtain ⟨F, hF⟩ := hne
    let ℱ' : ZFSet.{u} := ℱ \ {F}
    have hFM : F ∈ M := hZF.isTransitiveClass.mem_of_mem hℱM hF
    have hℱ'M : ℱ' ∈ M :=
      hZF.isRudimentaryClosed.sdiff_mem hℱM (hZF.isRudimentaryClosed.singleton_mem hFM)
    have hFnot : F ∉ ℱ' := fun h ↦ (ZFSet.mem_sdiff.mp h).2 (ZFSet.mem_singleton.mpr rfl)
    have hins : insert F ℱ' = ℱ := by
      ext G
      simp only [ZFSet.mem_insert_iff, ℱ', ZFSet.mem_sdiff, ZFSet.mem_singleton]
      exact ⟨fun h ↦ h.elim (· ▸ hF) And.left, fun hG ↦ (em (G = F)).imp id (⟨hG, ·⟩)⟩
    have hℱ'card : ℱ'.card = (m : Cardinal.{u}) := by
      have h1 : ℱ'.card + 1 = ((m + 1 : ℕ) : Cardinal.{u}) := by
        rw [← ZFSet.card_insert_of_notMem hFnot, hins, hn]
      have hlt : ℱ'.card < ℵ₀ := (le_self_add.trans_eq h1).trans_lt Cardinal.natCast_lt_aleph0
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hlt
      rw [hk, ← Nat.cast_add_one] at h1
      have hkm : k = m := Nat.succ.inj (Nat.cast_injective h1)
      rw [hk, hkm]
    have hℱ'sub : ℱ' ⊆ τ := fun G hG ↦ hℱsub (ZFSet.mem_sdiff.mp hG).1
    have hℱ'fin : M.IsModelFinite ℱ' :=
      hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hℱ'M, hℱ'card ▸ Cardinal.natCast_lt_aleph0⟩
    rw [← hins, modelInterIn_insert]
    exact htop.2.2.2.2.2.1 F (hℱsub hF) _ (ih hℱ'sub hℱ'fin hℱ'M hℱ'card)

/-- Disjointness `U ∩ V = ∅` is first-order definable (`StDef`) over any transitive class `M`. -/
theorem isDef_disjoint {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.StDef 2 (fun xs ↦ (xs 0).val ∩ (xs 1).val = ∅) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h z hz0 hz1 ↦ ZFSet.notMem_empty z.val (h ▸ ZFSet.mem_inter.mpr ⟨hz0, hz1⟩),
      fun h ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩⟩
    obtain ⟨hz0, hz1⟩ := ZFSet.mem_inter.mp hz
    exact (h ⟨z, hM.mem_of_mem (xs 0).property hz0⟩ hz0 hz1).elim) <|
    StDef.all ((StDef.of_mem 0 1).imp ((StDef.of_mem 0 2).imp StDef.of_false))

/-- Internal closed-subset compactness: if `(X, τ)` is internally compact in a transitive
$\mathrm{ZF}$ model `M` and `X \ K ∈ τ` for `K ⊆ X`, then `K` is internally compact
(`M.IsModelCompactSub X τ K`). -/
theorem IsZFModel.isModelCompactSub_of_compl_open {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {X τ K : ZFSet.{u}} (htop : M.IsModelTopology X τ) (hcomp : M.IsModelCompact X τ)
    (hKsub : K ⊆ X) (hKopen : X \ K ∈ τ) : M.IsModelCompactSub X τ K := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  refine ⟨hKsub, fun 𝒰 h𝒰M h𝒰sub hKcov ↦ ?_⟩
  have hKM : X \ K ∈ M := htr.mem_of_mem htop.2.1 hKopen
  let 𝒰' : ZFSet.{u} := insert (X \ K) 𝒰
  have h𝒰'M : 𝒰' ∈ M := hrud.insert_mem hKM h𝒰M
  have h𝒰'sub : 𝒰' ⊆ τ := fun W hW ↦
    (ZFSet.mem_insert_iff.mp hW).elim (· ▸ hKopen) (h𝒰sub ·)
  have hXcov : X ⊆ 𝒰'.sUnion := fun z hzX ↦ by
    by_cases hzK : z ∈ K
    · obtain ⟨U, hU𝒰, hzU⟩ := ZFSet.mem_sUnion.mp (hKcov hzK)
      exact ZFSet.mem_sUnion.mpr ⟨U, ZFSet.mem_insert_of_mem _ hU𝒰, hzU⟩
    · exact ZFSet.mem_sUnion.mpr
        ⟨X \ K, ZFSet.mem_insert_iff.mpr (.inl rfl), ZFSet.mem_sdiff.mpr ⟨hzX, hzK⟩⟩
  obtain ⟨ℱ', hℱ'M, hℱ'sub, hℱ'fin, hXℱ'⟩ := hcomp.2 𝒰' h𝒰'M h𝒰'sub hXcov
  let ℱ : ZFSet.{u} := ℱ' ∩ 𝒰
  have hℱM : ℱ ∈ M := hrud.inter_mem hℱ'M h𝒰M
  refine ⟨ℱ, hℱM, fun U hU ↦ (ZFSet.mem_inter.mp hU).2,
    hZF.isModelFinite_mono hℱM (fun U hU ↦ (ZFSet.mem_inter.mp hU).1) hℱ'fin, fun z hzK ↦ ?_⟩
  obtain ⟨U, hUℱ', hzU⟩ := ZFSet.mem_sUnion.mp (hXℱ' (hKsub hzK))
  rcases ZFSet.mem_insert_iff.mp (hℱ'sub hUℱ') with rfl | hU𝒰
  · exact ((ZFSet.mem_sdiff.mp hzU).2 hzK).elim
  · exact ZFSet.mem_sUnion.mpr ⟨U, ZFSet.mem_inter.mpr ⟨hUℱ', hU𝒰⟩, hzU⟩

/-- Internal separation of a point from a disjoint compact subset in an internal Hausdorff space:
if `K` is internally compact in `(X, τ)` inside a transitive $\mathrm{ZF}$ model `M` and
`x ∈ X \ K`, there exist disjoint `U, V ∈ τ` with `x ∈ U` and `K ⊆ V`. -/
theorem IsZFModel.exists_disjoint_open_point_compact {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {X τ K x : ZFSet.{u}} (htop : M.IsModelTopology X τ) (hhaus : IsModelHausdorff X τ)
    (hKcomp : M.IsModelCompactSub X τ K) (hxX : x ∈ X) (hxK : x ∉ K) :
    ∃ U ∈ τ, ∃ V ∈ τ, x ∈ U ∧ K ⊆ V ∧ U ∩ V = ∅ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hxM : x ∈ M := htr.mem_of_mem htop.1 hxX
  let 𝒰 : ZFSet.{u} := τ.sep fun W ↦ ∃ O ∈ τ, x ∈ O ∧ O ∩ W = ∅
  have h𝒰M : 𝒰 ∈ M := by
    refine (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨O, hOτ, hxO, hdisj⟩ ↦ ⟨⟨O, htr.mem_of_mem htop.2.1 hOτ⟩, hOτ, hxO, hdisj⟩,
        fun ⟨O, hOτ, hxO, hdisj⟩ ↦ ⟨O.val, hOτ, hxO, hdisj⟩⟩) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨τ, htop.2.1⟩).and
        ((StDef.of_const_mem ⟨x, hxM⟩ 0).and ((isDef_disjoint htr).relabel ![0, 1])))).sep_mem
      htr hZF.satisfiesComprehension htop.2.1
  have hKcov : K ⊆ 𝒰.sUnion := fun y hyK ↦ by
    have hyX : y ∈ X := hKcomp.1 hyK
    have hxy : x ≠ y := fun hEq ↦ hxK (hEq ▸ hyK)
    obtain ⟨O, hOτ, W, hWτ, hxO, hyW, hdisj⟩ := hhaus x hxX y hyX hxy
    exact ZFSet.mem_sUnion.mpr ⟨W, ZFSet.mem_sep.mpr ⟨hWτ, O, hOτ, hxO, hdisj⟩, hyW⟩
  obtain ⟨ℱ, hℱM, hℱsub, hℱfin, hKℱ⟩ := hKcomp.2 𝒰 h𝒰M ZFSet.sep_subset hKcov
  let V : ZFSet.{u} := ℱ.sUnion
  have hVτ : V ∈ τ := htop.2.2.2.2.2.2 ℱ hℱM (fun W hW ↦ ZFSet.sep_subset (hℱsub hW))
  let sepOpen : ZFSet.{u} → ZFSet.{u} := fun W ↦
    (τ.sep fun O ↦ x ∈ O ∧ O ∩ W = ∅).sUnion
  have hsepOpenM : ∀ W ∈ M, sepOpen W ∈ M := fun W hWM ↦
    hrud.sUnion_mem <|
      (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one])
        ((StDef.of_const_mem ⟨x, hxM⟩ 0).and
          (((isDef_disjoint htr).relabel ![1, 0]).fix ⟨W, hWM⟩))).sep_mem
        htr hZF.satisfiesComprehension htop.2.1
  have hdefRel : M.StDef 2 (fun xs ↦ ∀ z : M, z.val ∈ (xs 1).val ↔
      ∃ O : M, O.val ∈ τ ∧ x ∈ O.val ∧ O.val ∩ (xs 0).val = ∅ ∧ z.val ∈ O.val) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      StDef.all ((StDef.of_mem 0 2).iff
        (StDef.ex ((StDef.of_mem_const 0 ⟨τ, htop.2.1⟩).and
          ((StDef.of_const_mem ⟨x, hxM⟩ 0).and
            (((isDef_disjoint htr).relabel ![0, 2]).and (StDef.of_mem 1 0))))))
  have hrelEq : ∀ w s : M, (∀ z : M, z.val ∈ s.val ↔
      ∃ O : M, O.val ∈ τ ∧ x ∈ O.val ∧ O.val ∩ w.val = ∅ ∧ z.val ∈ O.val) ↔
          s.val = sepOpen w.val := fun w s ↦
    ⟨fun hs ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sUnion]
      simp only [ZFSet.mem_sep]
      refine ⟨fun hz ↦ ?_, fun ⟨O, ⟨hOτ, hxO, hdisj⟩, hzO⟩ ↦ ?_⟩
      · obtain ⟨O, hOτ, hxO, hdisj, hzO⟩ := (hs ⟨z, htr.mem_of_mem s.property hz⟩).mp hz
        exact ⟨O.val, ⟨hOτ, hxO, hdisj⟩, hzO⟩
      · have hOM := htr.mem_of_mem htop.2.1 hOτ
        exact (hs ⟨z, htr.mem_of_mem hOM hzO⟩).mpr ⟨⟨O, hOM⟩, hOτ, hxO, hdisj, hzO⟩,
     fun hEq z ↦ by
      rw [hEq, ZFSet.mem_sUnion]
      simp only [ZFSet.mem_sep]
      exact ⟨fun ⟨O, ⟨hOτ, hxO, hdisj⟩, hzO⟩ ↦
          ⟨⟨O, htr.mem_of_mem htop.2.1 hOτ⟩, hOτ, hxO, hdisj, hzO⟩,
        fun ⟨O, hOτ, hxO, hdisj, hzO⟩ ↦ ⟨O.val, ⟨hOτ, hxO, hdisj⟩, hzO⟩⟩⟩
  obtain ⟨𝒢, h𝒢M, h𝒢⟩ := hdefRel.replacement hZF.satisfiesReplacement hℱM fun w _ ↦
    ⟨⟨_, hsepOpenM w.val w.property⟩, (hrelEq w _).mpr rfl, fun s hs ↦ Subtype.ext
        ((hrelEq w s).mp hs)⟩
  have h𝒢_iff : ∀ G, G ∈ 𝒢 ↔ ∃ W ∈ ℱ, G = sepOpen W := fun G ↦ by
    rw [h𝒢]
    exact ⟨fun ⟨_, w, hwℱ, hs⟩ ↦ ⟨w.val, hwℱ, (hrelEq w _).mp hs⟩,
      fun ⟨W, hwℱ, hEq⟩ ↦
        let hwM := htr.mem_of_mem hℱM hwℱ
        ⟨hEq ▸ hsepOpenM W hwM, ⟨W, hwM⟩, hwℱ, (hrelEq ⟨W, hwM⟩ _).mpr hEq⟩⟩
  have h𝒢sub : 𝒢 ⊆ τ := fun G hG ↦ by
    obtain ⟨W, hwℱ, rfl⟩ := (h𝒢_iff G).mp hG
    have hwM := htr.mem_of_mem hℱM hwℱ
    refine htop.2.2.2.2.2.2 _ ?_ ZFSet.sep_subset
    exact (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one])
      ((StDef.of_const_mem ⟨x, hxM⟩ 0).and
        (((isDef_disjoint htr).relabel ![1, 0]).fix ⟨W, hwM⟩))).sep_mem
      htr hZF.satisfiesComprehension htop.2.1
  have h𝒢fin : M.IsModelFinite 𝒢 := by
    obtain ⟨_, hℱlt⟩ := hZF.isModelFinite_iff_card_lt_aleph0.mp hℱfin
    refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨h𝒢M, ?_⟩
    have hle : 𝒢.card ≤ ℱ.card := by
      apply Cardinal.lift_le.{u + 1, u}.mp
      rw [← ZFSet.cardinalMk_coe_sort, ← ZFSet.cardinalMk_coe_sort]
      classical
      have hexW : ∀ g : ↥𝒢, ∃ w : ↥ℱ, g.val = sepOpen w.val := fun g ↦ by
        obtain ⟨W, hw, hEq⟩ := (h𝒢_iff g.val).mp g.property
        exact ⟨⟨W, hw⟩, hEq⟩
      refine Cardinal.mk_le_of_injective (f := fun g : ↥𝒢 ↦ Classical.choose (hexW g))
        fun g₁ g₂ hEq ↦ Subtype.ext ?_
      exact (Classical.choose_spec (hexW g₁)).trans
        ((congrArg (fun w : ↥ℱ ↦ sepOpen w.val) hEq).trans (Classical.choose_spec (hexW g₂)).symm)
    exact hle.trans_lt hℱlt
  let U : ZFSet.{u} := modelInterIn X 𝒢
  have hUτ : U ∈ τ := hZF.modelInterIn_mem_of_isModelFinite htop h𝒢sub h𝒢fin
  refine ⟨U, hUτ, V, hVτ, mem_modelInterIn_iff.mpr ⟨hxX, fun G hG ↦ ?_⟩, hKℱ, ?_⟩
  · obtain ⟨W, hwℱ, rfl⟩ := (h𝒢_iff G).mp hG
    obtain ⟨_, O, hOτ, hxO, hdisj⟩ := ZFSet.mem_sep.mp (hℱsub hwℱ)
    exact ZFSet.mem_sUnion.mpr ⟨O, ZFSet.mem_sep.mpr ⟨hOτ, hxO, hdisj⟩, hxO⟩
  · ext z
    simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]
    rintro ⟨hzU, hzV⟩
    obtain ⟨W, hwℱ, hzW⟩ := ZFSet.mem_sUnion.mp hzV
    have hzSW : z ∈ sepOpen W :=
      (mem_modelInterIn_iff.mp hzU).2 _ ((h𝒢_iff _).mpr ⟨W, hwℱ, rfl⟩)
    obtain ⟨O, hOsep, hzO⟩ := ZFSet.mem_sUnion.mp hzSW
    have hdisj : O ∩ W = ∅ := (ZFSet.mem_sep.mp hOsep).2.2
    exact ZFSet.notMem_empty z (hdisj ▸ ZFSet.mem_inter.mpr ⟨hzO, hzW⟩)

/-- Internal regularity of compact Hausdorff spaces: for every `x ∈ U` (`U ∈ τ`) in an internal
compact Hausdorff space `(X, τ)` in a transitive $\mathrm{ZF}$ model `M`, there exists `W ∈ τ` with
`x ∈ W` whose `τ`-closure `{z ∈ X | ∀ O ∈ τ, z ∈ O → O ∩ W ≠ ∅}` lies inside `U`. -/
theorem IsZFModel.exists_open_closure_subset_of_compact_hausdorff {M : ZFClass.{u}}
    (hZF : M.IsZFModel) {X τ U x : ZFSet.{u}} (htop : M.IsModelTopology X τ)
    (hcomp : M.IsModelCompact X τ) (hhaus : IsModelHausdorff X τ) (hUτ : U ∈ τ) (hxU : x ∈ U) :
    ∃ W ∈ τ, x ∈ W ∧ ∀ z ∈ X, (∀ O ∈ τ, z ∈ O → O ∩ W ≠ ∅) → z ∈ U := by
  have hxX : x ∈ X := htop.2.2.1 U hUτ hxU
  let K : ZFSet.{u} := X \ U
  have hKsub : K ⊆ X := fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1
  have hKcompl : X \ K = U := by
    ext z
    simp only [K, ZFSet.mem_sdiff]
    exact ⟨fun ⟨hzX, hnot⟩ ↦ by_contra fun hzU ↦ hnot ⟨hzX, hzU⟩,
      fun hzU ↦ ⟨htop.2.2.1 U hUτ hzU, fun h ↦ h.2 hzU⟩⟩
  have hKcomp : M.IsModelCompactSub X τ K :=
    hZF.isModelCompactSub_of_compl_open htop hcomp hKsub (hKcompl.symm ▸ hUτ)
  have hxK : x ∉ K := fun h ↦ (ZFSet.mem_sdiff.mp h).2 hxU
  obtain ⟨W, hWτ, V, hVτ, hxW, hKV, hdisj⟩ :=
    hZF.exists_disjoint_open_point_compact htop hhaus hKcomp hxX hxK
  refine ⟨W, hWτ, hxW, fun z hzX hzcl ↦ by_contra fun hzU ↦ ?_⟩
  have hzV : z ∈ V := hKV (ZFSet.mem_sdiff.mpr ⟨hzX, hzU⟩)
  exact hzcl V hVτ hzV (ZFSet.ext fun u ↦ by simp only [ZFSet.mem_inter, ← hdisj, and_comm])

/-- Local character transfer from a dense subspace in an internal compact Hausdorff space: if `Y` is
dense in `(X, τ)` and internally first-countable at `y ∈ Y`, then `(X, τ)` is internally
first-countable at `y` (`M.IsModelFirstCountableAt X τ y`). -/
theorem IsZFModel.isModelFirstCountableAt_of_dense_subspace {M : ZFClass.{u}}
    (hZF : M.IsZFModel) {X τ Y y : ZFSet.{u}} (htop : M.IsModelTopology X τ)
    (hcomp : M.IsModelCompact X τ) (hhaus : IsModelHausdorff X τ)
    (hdense : IsModelDenseSubspace X τ Y) (hfc : M.IsModelFirstCountableSubspace X τ Y)
    (hyY : y ∈ Y) : M.IsModelFirstCountableAt X τ y := by
  obtain ⟨ℬ, hℬM, hℬsub, hℬcnt, hyℬ, hℬbase⟩ := hfc.2 y hyY
  refine ⟨hdense.1 hyY, ℬ, hℬM, hℬsub, hℬcnt, hyℬ, fun U hUτ hyU ↦ ?_⟩
  obtain ⟨W, hWτ, hyW, hWcl⟩ :=
    hZF.exists_open_closure_subset_of_compact_hausdorff htop hcomp hhaus hUτ hyU
  obtain ⟨B, hBℬ, hBW⟩ := hℬbase W hWτ hyW
  refine ⟨B, hBℬ, fun z hzB ↦ ?_⟩
  have hBτ : B ∈ τ := hℬsub hBℬ
  refine hWcl z (htop.2.2.1 B hBτ hzB) fun O hOτ hzO hOW ↦ ?_
  have hOBτ : O ∩ B ∈ τ := htop.2.2.2.2.2.1 O hOτ B hBτ
  have hOBne : O ∩ B ≠ ∅ := fun h0 ↦ ZFSet.notMem_empty z (h0 ▸ ZFSet.mem_inter.mpr ⟨hzO, hzB⟩)
  have hOBY : (O ∩ B) ∩ Y ≠ ∅ := hdense.2 (O ∩ B) hOBτ hOBne
  have ⟨q, hq⟩ : ∃ q, q ∈ (O ∩ B) ∩ Y := by
    by_contra h
    exact hOBY (ZFSet.ext fun q ↦
      ⟨fun hq ↦ (h ⟨q, hq⟩).elim, fun hq ↦ (ZFSet.notMem_empty q hq).elim⟩)
  obtain ⟨hqOB, hqY⟩ := ZFSet.mem_inter.mp hq
  obtain ⟨hqO, hqB⟩ := ZFSet.mem_inter.mp hqOB
  have hqW : q ∈ W := (ZFSet.mem_inter.mp (hBW (ZFSet.mem_inter.mpr ⟨hqB, hqY⟩))).1
  exact ZFSet.notMem_empty q (hOW ▸ ZFSet.mem_inter.mpr ⟨hqO, hqW⟩)

end InternalDeductions

/-! ### 3. standard Lean axioms Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndSharpness

/-- standard Lean axioms base case: in `Set.univ : ZFClass.{u}`, the one-point carrier `{∅}`
  equipped
with the discrete topology `insert ∅ {{∅}}` satisfies `IsModelTopology`, `IsModelCompact`,
`IsModelHausdorff`, `IsModelCountablyTight`, `IsModelFirstCountable`, and `IsModelOmegaOneFree`. -/
theorem isModelTopology_singleton_univ_base :
    let X : ZFSet.{u} := {∅}
    let τ : ZFSet.{u} := insert ∅ {X}
    IsModelTopology (Set.univ : ZFClass.{u}) X τ ∧
      IsModelCompact (Set.univ : ZFClass.{u}) X τ ∧
      IsModelHausdorff X τ ∧
      IsModelCountablyTight (Set.univ : ZFClass.{u}) X τ ∧
      IsModelFirstCountable (Set.univ : ZFClass.{u}) X τ ∧
      IsModelOmegaOneFree (Set.univ : ZFClass.{u}) X τ := by
  intro X τ
  have hZFC : IsZFCModel (Set.univ : ZFClass.{u}) := isZFCModel_univ
  have hZF : IsZFModel (Set.univ : ZFClass.{u}) := hZFC.isZFModel
  have h0X : (∅ : ZFSet.{u}) ∈ X := ZFSet.mem_singleton.mpr rfl
  have h0τ : (∅ : ZFSet.{u}) ∈ τ := ZFSet.mem_insert_iff.mpr (.inl rfl)
  have hXτ : X ∈ τ := ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))
  have hmemτ : ∀ U, U ∈ τ ↔ U = ∅ ∨ U = X := fun U ↦ by
    simp [τ, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  have htop : IsModelTopology (Set.univ : ZFClass.{u}) X τ := by
    refine ⟨trivial, trivial, fun U hU z hz ↦ ?_, h0τ, hXτ, fun U hU V hV ↦ ?_,
      fun 𝒰 _ h𝒰sub ↦ ?_⟩
    · rcases (hmemτ U).mp hU with rfl | rfl
      · exact (ZFSet.notMem_empty z hz).elim
      · exact hz
    · rcases (hmemτ U).mp hU with rfl | rfl <;> rcases (hmemτ V).mp hV with rfl | rfl <;>
        simp [h0τ, hXτ]
    · by_cases h0 : (∅ : ZFSet.{u}) ∈ 𝒰.sUnion
      · have hEq : 𝒰.sUnion = X := by
          ext z
          refine ⟨fun hz ↦ ?_, fun hz ↦ ZFSet.mem_singleton.mp hz ▸ h0⟩
          obtain ⟨U, hU, hzU⟩ := ZFSet.mem_sUnion.mp hz
          rcases (hmemτ U).mp (h𝒰sub hU) with rfl | rfl
          · exact (ZFSet.notMem_empty z hzU).elim
          · exact hzU
        exact hEq ▸ hXτ
      · have hEq : 𝒰.sUnion = ∅ := by
          ext z
          refine ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
          obtain ⟨U, hU, hzU⟩ := ZFSet.mem_sUnion.mp hz
          rcases (hmemτ U).mp (h𝒰sub hU) with rfl | rfl
          · exact (ZFSet.notMem_empty z hzU).elim
          · exact (h0 (ZFSet.mem_singleton.mp hzU ▸ hz)).elim
        exact hEq ▸ h0τ
  have hcomp : IsModelCompact (Set.univ : ZFClass.{u}) X τ := by
    refine ⟨fun _ h ↦ h, fun 𝒰 _ h𝒰sub hcov ↦ ?_⟩
    obtain ⟨U, hU𝒰, h0U⟩ := ZFSet.mem_sUnion.mp (hcov h0X)
    have hUX : U = X := by
      rcases (hmemτ U).mp (h𝒰sub hU𝒰) with rfl | rfl
      · exact (ZFSet.notMem_empty _ h0U).elim
      · rfl
    refine ⟨{X}, trivial, fun V hV ↦ ZFSet.mem_singleton.mp hV ▸ hUX ▸ hU𝒰, ?_, fun z hz ↦
      ZFSet.mem_sUnion.mpr ⟨X, ZFSet.mem_singleton.mpr rfl, hz⟩⟩
    simpa only [show ({X} : ZFSet.{u}) = insert X ∅ from rfl] using
      hZF.isModelFinite_insert (a := X) trivial hZF.isModelFinite_empty
  have hhaus : IsModelHausdorff X τ := fun x hx y hy hxy ↦
    (hxy ((ZFSet.mem_singleton.mp hx).trans (ZFSet.mem_singleton.mp hy).symm)).elim
  have htight : IsModelCountablyTight (Set.univ : ZFClass.{u}) X τ := by
    intro A _ hAX x _ hxcl
    refine ⟨A, trivial, fun _ h ↦ h, isModelCountable_univ_iff.mpr ?_, hxcl⟩
    have hle : A.card ≤ X.card := ZFSet.card_le_of_subset hAX
    have hXcard : X.card = 1 := by
      change ZFSet.card (insert (∅ : ZFSet.{u}) ∅) = 1
      rw [ZFSet.card_insert_of_notMem (ZFSet.notMem_empty _), ZFSet.card_empty, zero_add]
    exact hle.trans (hXcard ▸ Cardinal.natCast_le_aleph0 (n := 1))
  have hfc : IsModelFirstCountable (Set.univ : ZFClass.{u}) X τ := by
    intro x hx
    have hx0 : x = ∅ := ZFSet.mem_singleton.mp hx
    refine ⟨hx, {X}, trivial, fun B hB ↦ ZFSet.mem_singleton.mp hB ▸ hXτ,
      hZFC.isModelCountable_singleton trivial,
      fun B hB ↦ ZFSet.mem_singleton.mp hB ▸ hx0 ▸ h0X, fun U hU hxU ↦ ?_⟩
    rcases (hmemτ U).mp hU with rfl | rfl
    · exact (ZFSet.notMem_empty x hxU).elim
    · exact ⟨X, ZFSet.mem_singleton.mpr rfl, fun _ h ↦ h⟩
  have hfree : IsModelOmegaOneFree (Set.univ : ZFClass.{u}) X τ := by
    rintro ⟨s, _, _, _, hsinj, _⟩
    have hω1 : Ordinal.omega0 < modelOmegaOne (Set.univ : ZFClass.{u}) :=
      hZF.pfa_omegaOne_spec.1
    have h0lt : (0 : Ordinal.{u}) < modelOmegaOne (Set.univ : ZFClass.{u}) :=
      Ordinal.omega0_pos.trans hω1
    have h1lt : (1 : Ordinal.{u}) < modelOmegaOne (Set.univ : ZFClass.{u}) :=
      (by simp : (1 : Ordinal.{u}) < Ordinal.omega0).trans hω1
    obtain ⟨y₀, hy₀, _⟩ := hsinj.1.2 (0 : Ordinal.{u}).toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr h0lt)
    obtain ⟨y₁, hy₁, _⟩ := hsinj.1.2 (1 : Ordinal.{u}).toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr h1lt)
    have hy₀0 : y₀ = ∅ :=
      ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp (hsinj.1.1 hy₀)).2
    have hy₁0 : y₁ = ∅ :=
      ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp (hsinj.1.1 hy₁)).2
    have hEq := hsinj.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h0lt) _
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr h1lt) ∅ (hy₀0 ▸ hy₀) (hy₁0 ▸ hy₁)
    exact zero_ne_one (Ordinal.toZFSet_injective hEq)
  exact ⟨htop, hcomp, hhaus, htight, hfc, hfree⟩

/-- Hypothesis-sharpness witness for `dow_exists_ma_continuum_aleph_two_dowCompactum`: the empty
class `∅ : ZFClass.{u}` fails `IsZFCModel`, satisfies `genericExtension (∅ : ZFClass.{u}) G = ∅`,
and admits no generic extension modeling $\mathrm{ZFC}$ for any filter `G : Set ZFSet.{u}`. -/
theorem not_isZFCModel_empty_and_genericExtension_sharpness :
    ¬ IsZFCModel (∅ : ZFClass.{u}) ∧
      ∀ (pSet leSet one : ZFSet.{u}) (G : Set ZFSet.{u}),
        ¬ IsModelProper (∅ : ZFClass.{u}) pSet leSet one ∧
          ¬ IsZFCModel (genericExtension (∅ : ZFClass.{u}) G) := by
  refine ⟨not_isZFCModel_empty, fun pSet leSet one G ↦ ⟨fun h ↦ h.2.1, ?_⟩⟩
  have hgen : genericExtension (∅ : ZFClass.{u}) G = ∅ := by
    ext y
    simp [mem_genericExtension_iff]
  rw [hgen]
  exact not_isZFCModel_empty

end BaseCasesAndSharpness

/-! ### 4. Dow's $\mathrm{MA} + (\mathfrak{c} = \aleph_2)$ Compactum Pillar and Realization -/

section MegatheoremAndCorollaries

/-- **Dow's Relative Consistency of a Dow Compactum**
(A. Dow, *Generalized side-conditions and Moore–Mrówka*, Topology Appl. 197 (2016), 75–101,
Corollary 5.5 [MR3426909]): over any transitive $\mathrm{ZFC} + \mathrm{GCH}$ ground model `M`,
there exists an $M$-proper forcing poset `(pSet, leSet, one)` in `M` whose generic extensions
$M[G]$ satisfy $(2^{\aleph_0})^{M[G]} = (\omega_2)^{M[G]}$, Martin's Axiom $\mathrm{MA}$, and
contain an internal Dow compactum `(X, τ, Y)`. -/
megatheorem dow_exists_ma_continuum_aleph_two_dowCompactum
    {M : ZFClass.{u}} (hM : M.IsZFCModel) (hgch : M.SatisfiesGCH) :
    ∃ pSet leSet one : ZFSet.{u},
      M.IsModelProper pSet leSet one ∧
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        (M.genericExtension G).HasModelContinuumEq (M.genericExtension G).modelOmegaTwo ∧
        (M.genericExtension G).SatisfiesModelMA ∧
        ∃ X τ Y : ZFSet.{u}, (M.genericExtension G).IsModelDowCompactum X τ Y

/-- Uniform first-order definability of `ZFClass.SatisfiesGCH` across transitive $\mathrm{ZF}$
models, used to reflect $\mathrm{GCH}$ from $L$ to a countable transitive elementary submodel. -/
private lemma uDef_satisfiesGCH :
    UniformDef IsZFModel.{u} 0 (fun M _ ↦ M.SatisfiesGCH) := by
  have hchar : ∀ {M : ZFClass.{u}} (hM : M.IsZFModel),
      M.SatisfiesGCH ↔
        ∀ x om : M, M.IsModelCardinalSet x.val → om.val = Ordinal.omega0.toZFSet →
          (om.val = x.val ∨ om.val ∈ x.val) →
          ∃ p b f : M, p.val = powersetM M x.val ∧
            M.IsModelCardinalSet b.val ∧ x.val ∈ b.val ∧
            (∀ y : M, y.val ∈ b.val → x.val ∈ y.val → ¬ M.IsModelCardinalSet y.val) ∧
            ZFSet.IsZFBijection p.val b.val f.val := fun {M} hM ↦ by
    have htr := hM.isTransitiveClass
    constructor
    · intro hgch x om hxCard hom hle
      have hxEq : x.val = x.val.rank.toZFSet := hxCard.1.toZFSet_rank_eq.symm
      have hαM : x.val.rank.toZFSet ∈ M := hxEq ▸ x.property
      have hαCard : M.IsInnerModelCardinal x.val.rank :=
        (isModelCardinalSet_toZFSet_iff hαM).mp (hxEq ▸ hxCard)
      have hωle : Ordinal.omega0 ≤ x.val.rank := by
        rcases hle with hEq | hmem
        · exact (Ordinal.toZFSet_injective (hom.symm.trans (hEq.trans hxEq))).le
        · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp (hom ▸ hxEq ▸ hmem)).le
      obtain ⟨f, hfM, hfBij⟩ := hgch x.val.rank hωle hαCard
      have hsp := hM.pfa_ordSucc_spec hαM
      have hpowEq : x.val.rank.toZFSet.powerset.sep (· ∈ M) = powersetM M x.val := by
        ext z
        rw [ZFSet.mem_sep, ZFSet.mem_powerset, mem_powersetM_iff, ← hxEq]
      have hmem_succ : x.val ∈ (M.innerModelOrdSucc x.val.rank).toZFSet := by
        have h0 := Ordinal.toZFSet_mem_toZFSet_iff.mpr hsp.1
        rwa [← hxEq] at h0
      have hbij' : ZFSet.IsZFBijection (powersetM M x.val)
          (M.innerModelOrdSucc x.val.rank).toZFSet f := hpowEq ▸ hfBij
      refine ⟨⟨powersetM M x.val, hM.powersetM_mem x.property⟩, ⟨_, hsp.2.1.1⟩, ⟨f, hfM⟩, rfl,
        (isModelCardinalSet_toZFSet_iff hsp.2.1.1).mpr hsp.2.1,
        hmem_succ, fun y hyb hxy hyCard ↦ ?_, hbij'⟩
      obtain ⟨β, hβlt, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp hyb
      rw [← hyEq] at hxy hyCard
      have hαβ : x.val.rank < β := Ordinal.toZFSet_mem_toZFSet_iff.mp (hxEq ▸ hxy)
      have hβCard : M.IsInnerModelCardinal β :=
        (isModelCardinalSet_toZFSet_iff (htr.mem_of_mem hsp.2.1.1 (hyEq ▸ hyb))).mp hyCard
      exact not_le_of_gt hβlt (hsp.2.2 β hαβ hβCard)
    · intro hall α hωα hαCard
      have hle : Ordinal.omega0.toZFSet = α.toZFSet ∨ Ordinal.omega0.toZFSet ∈ α.toZFSet :=
        hωα.eq_or_lt.imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr
      obtain ⟨p, b, f, hpEq, hbCard, hαb, hbmin, hfBij⟩ :=
        hall ⟨α.toZFSet, hαCard.1⟩ ⟨Ordinal.omega0.toZFSet, hM.pfa_omega0_mem⟩
          ((isModelCardinalSet_toZFSet_iff hαCard.1).mpr hαCard) rfl hle
      have hsp := hM.pfa_ordSucc_spec hαCard.1
      have hbEq : b.val = b.val.rank.toZFSet := hbCard.1.toZFSet_rank_eq.symm
      have hbRankCard : M.IsInnerModelCardinal b.val.rank :=
        (isModelCardinalSet_toZFSet_iff (hbEq ▸ b.property)).mp (hbEq ▸ hbCard)
      have hαlt : α < b.val.rank := Ordinal.toZFSet_mem_toZFSet_iff.mp (hbEq ▸ hαb)
      have hsuccLe : M.innerModelOrdSucc α ≤ b.val.rank := hsp.2.2 _ hαlt hbRankCard
      have hbSucc : b.val = (M.innerModelOrdSucc α).toZFSet := by
        rcases lt_or_eq_of_le hsuccLe with hlt | hEq
        · exfalso
          exact hbmin ⟨_, hsp.2.1.1⟩ (hbEq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hsp.1)
            ((isModelCardinalSet_toZFSet_iff hsp.2.1.1).mpr hsp.2.1)
        · exact hbEq.trans (congrArg Ordinal.toZFSet hEq.symm)
      have hpowEq : α.toZFSet.powerset.sep (· ∈ M) = p.val := by
        rw [hpEq]
        ext z
        rw [ZFSet.mem_sep, ZFSet.mem_powerset, mem_powersetM_iff]
      exact ⟨f.val, f.property, hpowEq ▸ hbSucc ▸ hfBij⟩
  have hmin : UniformDef IsTransitiveClass.{u} 2 (fun M xs ↦
      ∀ y : M, y.val ∈ (xs 1).val → (xs 0).val ∈ y.val → ¬ M.IsModelCardinalSet y.val) :=
    UniformDef.all ((UniformDef.of_mem 0 2).imp
      ((UniformDef.of_mem 1 0).imp (uDef_isModelCardinalSet.relabel ![0]).not))
  have hexBody : UniformDef IsTransitiveClass.{u} 4 (fun M xs ↦
      (xs 2).val = powersetM M (xs 3).val ∧
        M.IsModelCardinalSet (xs 1).val ∧ (xs 3).val ∈ (xs 1).val ∧
        (∀ y : M, y.val ∈ (xs 1).val → (xs 3).val ∈ y.val → ¬ M.IsModelCardinalSet y.val) ∧
        ZFSet.IsZFBijection (xs 2).val (xs 1).val (xs 0).val) :=
    (uDef_isPowersetM.relabel ![3, 2]).and <|
      (uDef_isModelCardinalSet.relabel ![1]).and <|
      (UniformDef.of_mem 3 1).and <|
      (hmin.relabel ![3, 1]).and (uDef_isBij.relabel ![2, 1, 0])
  have hallBody : UniformDef IsTransitiveClass.{u} 2 (fun M xs ↦
      M.IsModelCardinalSet (xs 1).val → (xs 0).val = Ordinal.omega0.toZFSet →
        ((xs 0).val = (xs 1).val ∨ (xs 0).val ∈ (xs 1).val) →
        ∃ p b f : M, p.val = powersetM M (xs 1).val ∧
          M.IsModelCardinalSet b.val ∧ (xs 1).val ∈ b.val ∧
          (∀ y : M, y.val ∈ b.val → (xs 1).val ∈ y.val → ¬ M.IsModelCardinalSet y.val) ∧
          ZFSet.IsZFBijection p.val b.val f.val) :=
    UniformDef.congr (fun M _ xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Subtype.ext_iff]) <|
      (uDef_isModelCardinalSet.relabel ![1]).imp <|
      (uDef_isOmega.relabel ![0]).imp <|
      ((UniformDef.of_eq 0 1).or (UniformDef.of_mem 0 1)).imp <|
      UniformDef.ex (UniformDef.ex (UniformDef.ex
        (hexBody.relabel ![0, 1, 2, 4])))
  exact UniformDef.congr (fun M hM _ ↦ by
    simpa [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hchar hM) <|
    (UniformDef.all (UniformDef.all hallBody)).mono fun _ h ↦ h.isTransitiveClass

/-- **Countable Transitive $\mathrm{ZFC}$ Model Realization of a Dow Compactum**: in pure
$\mathrm{ZFC}$, there exist a countable transitive $\mathrm{ZFC}$ model `N : ZFClass.{u}` and sets
`X, τ, Y : ZFSet.{u}` such that `N` satisfies $(2^{\aleph_0})^N = (\omega_2)^N$ and Martin's Axiom
$\mathrm{MA}$, and `(X, τ, Y)` is an internal Dow compactum in `N`. -/
@[megatheorem_corollary]
theorem exists_countable_ma_continuum_aleph_two_dowCompactum :
    ∃ (N : ZFClass.{u}) (X τ Y : ZFSet.{u}),
      N.Countable ∧
      N.IsTransitiveClass ∧
      N.IsZFCModel ∧
      N.HasModelContinuumEq N.modelOmegaTwo ∧
      N.SatisfiesModelMA ∧
      N.IsModelDowCompactum X τ Y := by
  have hLZFC : ZFSet.constructibleClass.{u}.IsZFCModel :=
    ZFSet.isInnerModelZFC_constructibleClass_aux.isZFCModel
  have hLGCH : ZFSet.constructibleClass.{u}.SatisfiesGCH :=
    ZFSet.satisfiesGCH_constructibleClass_aux
  obtain ⟨M₀, j, hM₀cnt, hM₀ZFC, hj, _⟩ := hLZFC.exists_countable_elementary_collapse Fin.elim0
  have hM₀GCH : M₀.SatisfiesGCH :=
    (uDef_satisfiesGCH.iff_of_isElementaryEmbedding hM₀ZFC.isZFModel hLZFC.isZFModel
      hj Fin.elim0).mpr hLGCH
  obtain ⟨pSet, leSet, one, hprop, hgen⟩ :=
    dow_exists_ma_continuum_aleph_two_dowCompactum hM₀ZFC hM₀GCH
  obtain ⟨G, _, hG⟩ := exists_isGenericFilter_of_countable hM₀cnt hprop.1 hprop.1.1
  have hNZFC : (M₀.genericExtension G).IsZFCModel :=
    genericExtension_isZFCModel hM₀ZFC hprop.1 hprop.2.1 hprop.2.2.1 hG
  obtain ⟨hcont, hMA, X, τ, Y, hdow⟩ := hgen G hG
  exact ⟨M₀.genericExtension G, X, τ, Y, countable_genericExtension_of_countable hM₀cnt G,
    hNZFC.isZFModel.isTransitiveClass, hNZFC, hcont, hMA, hdow⟩

end MegatheoremAndCorollaries

end ZFClass
