/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cellular.Cochain
public import PaperLib.AlgebraicTopology.Cellular.IncidenceIntegrality
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Minimal CW Complexes and Minimal Topological Spaces

This module formalizes **minimal CW complexes** and **minimal topological spaces** (in the sense of
Papadima–Suciu and d'Antonio–Delucchi): CW complexes of finite type in Hausdorff spaces whose cell
counts in every degree equal their rational singular Betti numbers, and topological spaces homotopy
equivalent to such complexes.

## Main declarations

- **Definitions and equivalence invariance**:
  - `PaperLib.TopologicalSpace.IsMinimalCWComplex`,
    `PaperLib.TopologicalSpace.isMinimalCWComplex_def`,
    `PaperLib.TopologicalSpace.isMinimalCWComplex_iff`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.finiteType`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.finite_cell`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.card_cell_eq_bettiNumber`.
  - `PaperLib.TopologicalSpace.IsMinimalCWSpace`,
    `PaperLib.TopologicalSpace.isMinimalCWSpace_def`,
    `PaperLib.TopologicalSpace.isMinimalCWSpace_iff`,
    `PaperLib.TopologicalSpace.isMinimalCWSpace_iff_exists_isMinimalCWComplex`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.isMinimalCWSpace`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.isMinimalCWSpace_univ`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.cwType`.
  - `PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace`,
    `PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace_iff`,
    `PaperLib.Homeomorph.isMinimalCWSpace`, `PaperLib.Homeomorph.isMinimalCWSpace_iff`,
    `PaperLib.Diffeomorph.isMinimalCWSpace`, `PaperLib.Diffeomorph.isMinimalCWSpace_iff`.
- **Universal vanishing of cellular differentials**:
  - `PaperLib.TopologicalSpace.IsMinimalCWComplex.universalCellularIncidence_eq_zero`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.cellularIncidence_eq_zero`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.cellularDifferential_eq_zero`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.cellularChainComplex_d_eq_zero`,
    `PaperLib.TopologicalSpace.IsMinimalCWComplex.cellularCochainComplex_d_eq_zero`.
- **Freeness and torsion-freeness of singular homology and cohomology**:
  - `PaperLib.TopologicalSpace.IsMinimalCWSpace.nonempty_singularHomology_linearEquiv`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.free_singularHomology`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.finite_singularHomology`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.nonempty_singularCohomology_linearEquiv`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.free_singularCohomology`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.finite_singularCohomology`.
  - `PaperLib.TopologicalSpace.IsMinimalCWSpace.free_singularHomology_uliftInt`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.isTorsionFree_singularHomology_uliftInt`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.free_singularCohomology_uliftInt`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.isTorsionFree_singularCohomology_uliftInt`.
  - `PaperLib.TopologicalSpace.IsMinimalCWSpace.free_singularHomology_int`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.isTorsionFree_singularHomology_int`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.free_singularCohomology_int`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace.isTorsionFree_singularCohomology_int`.
- **Canonical witnesses and sharpness counterexample**:
  - `PaperLib.TopologicalSpace.isMinimalCWSpace_of_isEmpty`,
    `PaperLib.TopologicalSpace.isMinimalCWSpace_of_contractibleSpace`,
    `PaperLib.TopologicalSpace.isMinimalCWComplex_sphereCWComplex`,
    `PaperLib.TopologicalSpace.isMinimalCWSpace_sphere`,
    `PaperLib.TopologicalSpace.isMinimalCWSpace_topCatSphere`,
    `PaperLib.TopologicalSpace.isMinimalCWComplex_complexProjectiveSpace`,
    `PaperLib.TopologicalSpace.isMinimalCWSpace_complexProjectiveSpace`.
  - `PaperLib.TopologicalSpace.not_isTorsionFree_singularCohomology_realProjectiveSpace_two`,
    `PaperLib.TopologicalSpace.not_isMinimalCWSpace_realProjectiveSpace_two`.

## References

* Elia Saini, *Centering toric arrangements of maximal rank*, arXiv:2209.03044 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Topology
open scoped Manifold ContDiff

universe u

/-! ### 1. Minimal CW complexes and minimal topological spaces -/

namespace PaperLib.TopologicalSpace

/-- A classical CW complex `C` in a topological space `Y` is **minimal** if it is of finite type
(finitely many cells in each dimension) and, in every degree `k : ℕ`, the cardinality of its
`k`-cells equals its `k`-th rational singular Betti number. -/
def IsMinimalCWComplex {Y : Type u} [TopologicalSpace Y]
    (C : Set Y) [CWComplex C] : Prop :=
  RelCWComplex.FiniteType C ∧
    ∀ k : ℕ, Nat.card (RelCWComplex.cell C k) = TauCeti.bettiNumber (ULift.{u} ℚ) C k

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsMinimalCWComplex`. -/
theorem isMinimalCWComplex_def {Y : Type u} [TopologicalSpace Y]
    (C : Set Y) [CWComplex C] :
    IsMinimalCWComplex C =
      (RelCWComplex.FiniteType C ∧
        ∀ k : ℕ, Nat.card (RelCWComplex.cell C k) = TauCeti.bettiNumber (ULift.{u} ℚ) C k) :=
  (rfl)

/-- Characterization of `PaperLib.TopologicalSpace.IsMinimalCWComplex` by finite type and equality
between `k`-cell counts and `k`-th rational Betti numbers. -/
@[grind =]
theorem isMinimalCWComplex_iff {Y : Type u} [TopologicalSpace Y]
    {C : Set Y} [CWComplex C] :
    IsMinimalCWComplex C ↔
      RelCWComplex.FiniteType C ∧
        ∀ k : ℕ, Nat.card (RelCWComplex.cell C k) = TauCeti.bettiNumber (ULift.{u} ℚ) C k :=
  Iff.rfl

/-- Every minimal CW complex has finite type (finitely many cells in each degree). -/
theorem IsMinimalCWComplex.finiteType {Y : Type u} [TopologicalSpace Y]
    {C : Set Y} [CWComplex C] (hC : IsMinimalCWComplex C) :
    RelCWComplex.FiniteType C :=
  hC.1

/-- In every degree `k`, the `k`-cells of a minimal CW complex form a finite type. -/
theorem IsMinimalCWComplex.finite_cell {Y : Type u} [TopologicalSpace Y]
    {C : Set Y} [CWComplex C] (hC : IsMinimalCWComplex C) (k : ℕ) :
    Finite (RelCWComplex.cell C k) :=
  let _ := hC.finiteType
  RelCWComplex.FiniteType.finite_cell k

/-- In every degree `k`, the number of `k`-cells of a minimal CW complex equals its `k`-th rational
Betti number. -/
theorem IsMinimalCWComplex.card_cell_eq_bettiNumber {Y : Type u} [TopologicalSpace Y]
    {C : Set Y} [CWComplex C] (hC : IsMinimalCWComplex C) (k : ℕ) :
    Nat.card (RelCWComplex.cell C k) = TauCeti.bettiNumber (ULift.{u} ℚ) C k :=
  hC.2 k

/-- A topological space `X` is a **minimal topological space** (or **minimal CW space**) if it is
homotopy equivalent to a CW complex `C` of finite type in a Hausdorff space `Y` in the same
universe whose number of `k`-cells equals the `k`-th rational singular Betti number of `X` for
every `k : ℕ`. -/
def IsMinimalCWSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
    (_ : CWComplex C) (_ : RelCWComplex.FiniteType C),
    Nonempty (ContinuousMap.HomotopyEquiv X C) ∧
      ∀ k : ℕ, Nat.card (RelCWComplex.cell C k) = TauCeti.bettiNumber (ULift.{u} ℚ) X k

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsMinimalCWSpace`. -/
theorem isMinimalCWSpace_def (X : Type u) [TopologicalSpace X] :
    IsMinimalCWSpace X =
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
        (_ : CWComplex C) (_ : RelCWComplex.FiniteType C),
        Nonempty (ContinuousMap.HomotopyEquiv X C) ∧
          ∀ k : ℕ, Nat.card (RelCWComplex.cell C k) = TauCeti.bettiNumber (ULift.{u} ℚ) X k :=
  (rfl)

/-- Existential characterization of `PaperLib.TopologicalSpace.IsMinimalCWSpace` via homotopy
equivalence to a finite-type Hausdorff CW complex matching rational Betti numbers in every
degree. -/
@[grind =]
theorem isMinimalCWSpace_iff {X : Type u} [TopologicalSpace X] :
    IsMinimalCWSpace X ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
        (_ : CWComplex C) (_ : RelCWComplex.FiniteType C),
        Nonempty (ContinuousMap.HomotopyEquiv X C) ∧
          ∀ k : ℕ, Nat.card (RelCWComplex.cell C k) = TauCeti.bettiNumber (ULift.{u} ℚ) X k :=
  Iff.rfl

/-- A topological space `X` is a minimal CW space if and only if it is homotopy equivalent to a
minimal CW complex in a Hausdorff space in the same universe. -/
theorem isMinimalCWSpace_iff_exists_isMinimalCWComplex {X : Type u} [TopologicalSpace X] :
    IsMinimalCWSpace X ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
        (_ : CWComplex C),
        IsMinimalCWComplex C ∧ Nonempty (ContinuousMap.HomotopyEquiv X C) := by
  rw [isMinimalCWSpace_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, tY, hT2, C, hCW, hFT, ⟨e⟩, hcard⟩
    refine ⟨Y, tY, hT2, C, hCW, ⟨hFT, fun k ↦ ?_⟩, ⟨e⟩⟩
    rw [hcard k, e.bettiNumber_eq (ULift.{u} ℚ) k]
  · rintro ⟨Y, tY, hT2, C, hCW, ⟨hFT, hcard⟩, ⟨e⟩⟩
    refine ⟨Y, tY, hT2, C, hCW, hFT, ⟨e⟩, fun k ↦ ?_⟩
    rw [hcard k, e.bettiNumber_eq (ULift.{u} ℚ) k]

/-- Every minimal CW complex is a minimal topological space. -/
theorem IsMinimalCWComplex.isMinimalCWSpace {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {C : Set Y} [CWComplex C] (hC : IsMinimalCWComplex C) :
    IsMinimalCWSpace C :=
  isMinimalCWSpace_iff_exists_isMinimalCWComplex.mpr ⟨Y, ‹_›, ‹_›, C, ‹_›, hC, ⟨.refl C⟩⟩

/-- Every minimal topological space has CW type. -/
theorem IsMinimalCWSpace.cwType {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) : TauCeti.CWType X := by
  obtain ⟨Y, tY, hT2, C, hCW, -, he⟩ := isMinimalCWSpace_iff_exists_isMinimalCWComplex.mp hX
  exact ⟨⟨Y, tY, hT2, C, hCW, he⟩⟩

end PaperLib.TopologicalSpace

/-! ### 2. Homotopy, homeomorphism, and diffeomorphism invariance -/

namespace PaperLib.ContinuousMap.HomotopyEquiv

/-- Minimality of a topological space pushes forward along any homotopy equivalence. -/
theorem isMinimalCWSpace {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : _root_.ContinuousMap.HomotopyEquiv X Y)
    (hX : PaperLib.TopologicalSpace.IsMinimalCWSpace X) :
    PaperLib.TopologicalSpace.IsMinimalCWSpace Y := by
  obtain ⟨Z, tZ, hT2, C, hCW, hC, ⟨e'⟩⟩ :=
    PaperLib.TopologicalSpace.isMinimalCWSpace_iff_exists_isMinimalCWComplex.mp hX
  exact PaperLib.TopologicalSpace.isMinimalCWSpace_iff_exists_isMinimalCWComplex.mpr
    ⟨Z, tZ, hT2, C, hCW, hC, ⟨e.symm.trans e'⟩⟩

/-- Two homotopy equivalent spaces are minimal CW spaces simultaneously. -/
theorem isMinimalCWSpace_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : _root_.ContinuousMap.HomotopyEquiv X Y) :
    PaperLib.TopologicalSpace.IsMinimalCWSpace X ↔
      PaperLib.TopologicalSpace.IsMinimalCWSpace Y :=
  ⟨isMinimalCWSpace e, isMinimalCWSpace e.symm⟩

end PaperLib.ContinuousMap.HomotopyEquiv

namespace PaperLib.Homeomorph

/-- Minimality of a topological space pushes forward along any homeomorphism. -/
theorem isMinimalCWSpace {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : PaperLib.TopologicalSpace.IsMinimalCWSpace X) :
    PaperLib.TopologicalSpace.IsMinimalCWSpace Y :=
  PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace e.toHomotopyEquiv hX

/-- Two homeomorphic spaces are minimal CW spaces simultaneously. -/
theorem isMinimalCWSpace_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    PaperLib.TopologicalSpace.IsMinimalCWSpace X ↔
      PaperLib.TopologicalSpace.IsMinimalCWSpace Y :=
  PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace_iff e.toHomotopyEquiv

end PaperLib.Homeomorph

namespace PaperLib.Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- Minimality of a charted space pushes forward along any `C^n`-diffeomorphism (possibly with
corners). -/
theorem isMinimalCWSpace (e : M ≃ₘ^n⟮I, J⟯ N)
    (hM : PaperLib.TopologicalSpace.IsMinimalCWSpace M) :
    PaperLib.TopologicalSpace.IsMinimalCWSpace N :=
  PaperLib.Homeomorph.isMinimalCWSpace e.toHomeomorph hM

/-- Two `C^n`-diffeomorphic charted spaces (possibly with corners) are minimal CW spaces
simultaneously. -/
theorem isMinimalCWSpace_iff (e : M ≃ₘ^n⟮I, J⟯ N) :
    PaperLib.TopologicalSpace.IsMinimalCWSpace M ↔
      PaperLib.TopologicalSpace.IsMinimalCWSpace N :=
  PaperLib.Homeomorph.isMinimalCWSpace_iff e.toHomeomorph

end PaperLib.Diffeomorph

namespace PaperLib.TopologicalSpace

/-- A Hausdorff space carrying a minimal CW complex structure on `Set.univ` is a minimal
topological space. -/
theorem IsMinimalCWComplex.isMinimalCWSpace_univ {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (hX : IsMinimalCWComplex (Set.univ : Set X)) :
    IsMinimalCWSpace X :=
  PaperLib.Homeomorph.isMinimalCWSpace (Homeomorph.Set.univ X) hX.isMinimalCWSpace

/-! ### 3. Universal vanishing of cellular incidence numbers and differentials -/

section DifferentialVanishing

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {C : Set Y} [CWComplex C]

private lemma cellularChainComplex_d_rat_eq_zero (hC : IsMinimalCWComplex C) (k : ℕ) :
    (TauCeti.cellularChainComplex C (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).d (k + 1) k =
      0 := by
  let Q := ULift.{u} ℚ
  let MQ : ModuleCat.{u} Q := ModuleCat.of Q Q
  let K := TauCeti.cellularChainComplex C MQ
  have hFT : RelCWComplex.FiniteType C := hC.finiteType
  have hfinX (m : ℕ) : Module.Finite Q (K.X m) := by
    have : Finite (RelCWComplex.cell C m) := RelCWComplex.FiniteType.finite_cell m
    exact TauCeti.finite_cellularChainComplex_X C MQ m
  have hdimX (m : ℕ) : Module.finrank Q (K.X m) = Nat.card (RelCWComplex.cell C m) := by
    have : Finite (RelCWComplex.cell C m) := RelCWComplex.FiniteType.finite_cell m
    have h1 : Module.finrank Q MQ = 1 := Module.finrank_self Q
    exact (TauCeti.finrank_cellularChainComplex_X C MQ m).trans (by rw [h1, mul_one])
  have hdimH (m : ℕ) : Module.finrank Q (K.homology m) = TauCeti.bettiNumber Q C m := by
    rw [TauCeti.bettiNumber_def]
    exact (TauCeti.cellularSingularHomologyIsoOfCWComplex C MQ m).toLinearEquiv.finrank_eq
  have hsucc : Module.finrank Q (K.X (k + 1)) =
      Module.finrank Q (K.homology (k + 1)) +
        Module.finrank Q (LinearMap.range (K.d (k + 2) (k + 1)).hom) +
        Module.finrank Q (LinearMap.range (K.d (k + 1) k).hom) := by
    have : Module.Finite Q (K.X (k + 1)) := hfinX (k + 1)
    exact K.finrank_X_succ k
  have hcard : Module.finrank Q (K.X (k + 1)) = Module.finrank Q (K.homology (k + 1)) := by
    rw [hdimX (k + 1), hdimH (k + 1), hC.card_cell_eq_bettiNumber (k + 1)]
  have hrange_fin : Module.finrank Q (LinearMap.range (K.d (k + 1) k).hom) = 0 := by omega
  have : Module.Finite Q (K.X k) := hfinX k
  have hsub : Subsingleton (LinearMap.range (K.d (k + 1) k).hom) :=
    Module.finrank_zero_iff.mp hrange_fin
  apply ModuleCat.hom_ext
  ext x
  exact congrArg Subtype.val
    (hsub.elim ⟨(K.d (k + 1) k).hom x, LinearMap.mem_range_self _ x⟩ 0)

/-- For a minimal CW complex `C`, every universal integer cellular incidence number
`[j : i]_ℤ ∈ ℤ` vanishes. -/
theorem IsMinimalCWComplex.universalCellularIncidence_eq_zero (hC : IsMinimalCWComplex C)
    (k : ℕ) (i : RelCWComplex.cell C k) (j : RelCWComplex.cell C (k + 1)) :
    TauCeti.universalCellularIncidence C k i j = 0 := by
  let Q := ULift.{u} ℚ
  have hd := cellularChainComplex_d_rat_eq_zero hC k
  rw [TauCeti.cellularChainComplex_d] at hd
  have hdiff : TauCeti.cellularDifferential C (ModuleCat.of Q Q) k = 0 := by
    simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using hd
  have hincQ : TauCeti.cellularIncidence C Q k i j = 0 :=
    (TauCeti.cellularDifferential_eq_zero_iff C Q k).mp hdiff i j
  rw [TauCeti.cellularIncidence_eq_intCast C Q k i j] at hincQ
  have hcast : ((TauCeti.universalCellularIncidence C k i j : ℤ) : ℚ) = 0 :=
    (map_intCast (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ)
      (TauCeti.universalCellularIncidence C k i j)).symm.trans
      (by rw [hincQ, map_zero])
  exact Int.cast_eq_zero.mp hcast

/-- For a minimal CW complex `C`, every cellular incidence coefficient `[j : i]_R` over any unital
ring `R` vanishes. -/
theorem IsMinimalCWComplex.cellularIncidence_eq_zero (hC : IsMinimalCWComplex C)
    (R : Type u) [Ring R] (k : ℕ) (i : RelCWComplex.cell C k) (j : RelCWComplex.cell C (k + 1)) :
    TauCeti.cellularIncidence C R k i j = 0 := by
  rw [TauCeti.cellularIncidence_eq_intCast C R k i j,
    hC.universalCellularIncidence_eq_zero k i j, Int.cast_zero]

/-- For a minimal CW complex `C`, the cellular boundary operator `∂_{k+1}^R` vanishes in every
degree `k` over any unital ring `R`. -/
theorem IsMinimalCWComplex.cellularDifferential_eq_zero (hC : IsMinimalCWComplex C)
    (R : Type u) [Ring R] (k : ℕ) :
    TauCeti.cellularDifferential C (ModuleCat.of R R) k = 0 :=
  (TauCeti.cellularDifferential_eq_zero_iff C R k).mpr (hC.cellularIncidence_eq_zero R k)

/-- For a minimal CW complex `C`, every differential of the cellular chain complex
`C_*^cell(C; R)` vanishes over any unital ring `R`. -/
theorem IsMinimalCWComplex.cellularChainComplex_d_eq_zero (hC : IsMinimalCWComplex C)
    (R : Type u) [Ring R] (i j : ℕ) :
    (TauCeti.cellularChainComplex C (ModuleCat.of R R)).d i j = 0 := by
  by_cases hij : i = j + 1
  · subst hij
    rw [TauCeti.cellularChainComplex_d, hC.cellularDifferential_eq_zero R j, zero_comp, comp_zero]
  · exact (TauCeti.cellularChainComplex C (ModuleCat.of R R)).shape i j
      (by simp [ComplexShape.down_Rel]; omega)

/-- For a minimal CW complex `C`, every coboundary of the cellular cochain complex
`C_cell^*(C; R, M)` vanishes over any commutative ring `R` and `R`-module `M`. -/
theorem IsMinimalCWComplex.cellularCochainComplex_d_eq_zero (hC : IsMinimalCWComplex C)
    (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (i j : ℕ) :
    (TauCeti.cellularCochainComplex C (ModuleCat.of R R) R M).d i j = 0 := by
  ext (φ : (TauCeti.cellularChainComplex C (ModuleCat.of R R)).X i ⟶ M)
  exact (TauCeti.cellularCochainComplex_d_apply C (ModuleCat.of R R) R M i j φ).trans
    (by rw [hC.cellularChainComplex_d_eq_zero R j i, zero_comp]; rfl)

end DifferentialVanishing

/-! ### 4. Freeness and torsion-freeness of singular homology and cohomology -/

section HomologyCohomology

private def minimalCWChainToSingularEquiv {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {C : Set Y} [CWComplex C] (hC : IsMinimalCWComplex C)
    {X : Type u} [TopologicalSpace X] (e : ContinuousMap.HomotopyEquiv X C)
    (R : Type u) [Ring R] (k : ℕ) :
    (TauCeti.cellularChainGroup C (ModuleCat.of R R) k : ModuleCat.{u} R) ≃ₗ[R]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of X)) :=
  let K := TauCeti.cellularChainComplex C (ModuleCat.of R R)
  (eqToIso (TauCeti.cellularChainComplex_X C (ModuleCat.of R R) k).symm ≪≫
    K.XIsoHomologyOfDEqZero k
      (hC.cellularChainComplex_d_eq_zero R _ k)
      (hC.cellularChainComplex_d_eq_zero R k _) ≪≫
    TauCeti.cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) k ≪≫
    (e.singularHomologyIso (ModuleCat.of R R) k).symm).toLinearEquiv

/-- For every minimal topological space `X`, unital ring `R`, and degree `k`, the singular homology
module `H_k(X; R)` is `R`-linearly isomorphic to `Fin (b_k(X)) → R`. -/
theorem IsMinimalCWSpace.nonempty_singularHomology_linearEquiv {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (R : Type u) [Ring R] (k : ℕ) :
    Nonempty
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of X)) ≃ₗ[R]
          (Fin (TauCeti.bettiNumber (ULift.{u} ℚ) X k) → R)) := by
  obtain ⟨Y, tY, hT2, C, hCW, hFT, ⟨e⟩, hcard⟩ := isMinimalCWSpace_iff.mp hX
  have hC : IsMinimalCWComplex C :=
    ⟨hFT, fun m ↦ (hcard m).trans (e.bettiNumber_eq (ULift.{u} ℚ) m)⟩
  have : Finite (RelCWComplex.cell C k) := RelCWComplex.FiniteType.finite_cell k
  let _ : Fintype (RelCWComplex.cell C k) := Fintype.ofFinite (RelCWComplex.cell C k)
  let eFin : RelCWComplex.cell C k ≃ Fin (TauCeti.bettiNumber (ULift.{u} ℚ) X k) :=
    Finite.equivFinOfCardEq (hcard k)
  exact ⟨(minimalCWChainToSingularEquiv hC e R k).symm ≪≫ₗ
    (TauCeti.cellularChainBasis C R k).equivFun ≪≫ₗ
    LinearEquiv.funCongrLeft R R eFin.symm⟩

/-- Over any unital ring `R`, the singular homology `H_k(X; R)` of a minimal topological space `X`
is a free `R`-module in every degree `k`. -/
theorem IsMinimalCWSpace.free_singularHomology {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (R : Type u) [Ring R] (k : ℕ) :
    Module.Free R
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of X)) := by
  obtain ⟨φ⟩ := hX.nonempty_singularHomology_linearEquiv R k
  exact Module.Free.of_basis ((Pi.basisFun R _).map φ.symm)

/-- Over any unital ring `R`, the singular homology `H_k(X; R)` of a minimal topological space `X`
is a finitely generated `R`-module in every degree `k`. -/
theorem IsMinimalCWSpace.finite_singularHomology {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (R : Type u) [Ring R] (k : ℕ) :
    Module.Finite R
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of X)) := by
  obtain ⟨φ⟩ := hX.nonempty_singularHomology_linearEquiv R k
  exact Module.Finite.equiv φ.symm

/-- For every minimal topological space `X`, commutative ring `R`, and degree `k`, the singular
cohomology module `H^k(X; R)` is `R`-linearly isomorphic to `Fin (b_k(X)) → R`. -/
theorem IsMinimalCWSpace.nonempty_singularCohomology_linearEquiv {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (R : Type u) [CommRing R] (k : ℕ) :
    Nonempty
      (((TopCat.of X).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) ≃ₗ[R]
        (Fin (TauCeti.bettiNumber (ULift.{u} ℚ) X k) → R)) := by
  have hProj : ∀ n : ℕ, Projective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of X)) := fun n ↦ by
    have : Module.Free R
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).obj (TopCat.of X)) :=
      hX.free_singularHomology R n
    exact ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨φ⟩ := hX.nonempty_singularHomology_linearEquiv R k
  let b := (Pi.basisFun R (Fin (TauCeti.bettiNumber (ULift.{u} ℚ) X k))).map φ.symm
  exact ⟨(TopCat.of X).singularKroneckerEquivOfProjectiveHomology
      (ModuleCat.of R R) (ModuleCat.of R R) k ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ
    (b.constr R).symm⟩

/-- Over any commutative ring `R`, the singular cohomology `H^k(X; R)` of a minimal topological
space `X` is a free `R`-module in every degree `k`. -/
theorem IsMinimalCWSpace.free_singularCohomology {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (R : Type u) [CommRing R] (k : ℕ) :
    Module.Free R
      ((TopCat.of X).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) := by
  obtain ⟨ψ⟩ := hX.nonempty_singularCohomology_linearEquiv R k
  exact Module.Free.of_basis ((Pi.basisFun R _).map ψ.symm)

/-- Over any commutative ring `R`, the singular cohomology `H^k(X; R)` of a minimal topological
space `X` is a finitely generated `R`-module in every degree `k`. -/
theorem IsMinimalCWSpace.finite_singularCohomology {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (R : Type u) [CommRing R] (k : ℕ) :
    Module.Finite R
      ((TopCat.of X).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) := by
  obtain ⟨ψ⟩ := hX.nonempty_singularCohomology_linearEquiv R k
  exact Module.Finite.equiv ψ.symm

/-- For every minimal topological space `X : Type u` and degree `k : ℕ`, the universe-lifted
integral singular homology `H_k(X; ULift.{u} ℤ)` is a free `ULift.{u} ℤ`-module. -/
theorem IsMinimalCWSpace.free_singularHomology_uliftInt {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.Free (ULift.{u} ℤ)
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) k).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  hX.free_singularHomology (ULift.{u} ℤ) k

/-- For every minimal topological space `X : Type u` and degree `k : ℕ`, the universe-lifted
integral singular homology `H_k(X; ULift.{u} ℤ)` is torsion-free over `ULift.{u} ℤ`. -/
theorem IsMinimalCWSpace.isTorsionFree_singularHomology_uliftInt {X : Type u}
    [TopologicalSpace X] (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.IsTorsionFree (ULift.{u} ℤ)
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) k).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  have := hX.free_singularHomology_uliftInt k
  inferInstance

/-- For every minimal topological space `X : Type u` and degree `k : ℕ`, the universe-lifted
integral singular cohomology `H^k(X; ULift.{u} ℤ)` is a free `ULift.{u} ℤ`-module. -/
theorem IsMinimalCWSpace.free_singularCohomology_uliftInt {X : Type u} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.Free (ULift.{u} ℤ)
      ((TopCat.of X).singularCohomology
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (ULift.{u} ℤ)
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) k) :=
  hX.free_singularCohomology (ULift.{u} ℤ) k

/-- For every minimal topological space `X : Type u` and degree `k : ℕ`, the universe-lifted
integral singular cohomology `H^k(X; ULift.{u} ℤ)` is torsion-free over `ULift.{u} ℤ`. -/
theorem IsMinimalCWSpace.isTorsionFree_singularCohomology_uliftInt {X : Type u}
    [TopologicalSpace X] (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.IsTorsionFree (ULift.{u} ℤ)
      ((TopCat.of X).singularCohomology
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (ULift.{u} ℤ)
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) k) :=
  have := hX.free_singularCohomology_uliftInt k
  inferInstance

/-- For every minimal topological space `X : Type` and degree `k : ℕ`, the integral singular
homology `H_k(X; ℤ)` is a free `ℤ`-module. -/
theorem IsMinimalCWSpace.free_singularHomology_int {X : Type} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.Free ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  hX.free_singularHomology ℤ k

/-- For every minimal topological space `X : Type` and degree `k : ℕ`, the integral singular
homology `H_k(X; ℤ)` is torsion-free over `ℤ`. -/
theorem IsMinimalCWSpace.isTorsionFree_singularHomology_int {X : Type}
    [TopologicalSpace X] (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.IsTorsionFree ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  have := hX.free_singularHomology_int k
  inferInstance

/-- For every minimal topological space `X : Type` and degree `k : ℕ`, the integral singular
cohomology `H^k(X; ℤ)` is a free `ℤ`-module. -/
theorem IsMinimalCWSpace.free_singularCohomology_int {X : Type} [TopologicalSpace X]
    (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.Free ℤ
      ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  hX.free_singularCohomology ℤ k

/-- For every minimal topological space `X : Type` and degree `k : ℕ`, the integral singular
cohomology `H^k(X; ℤ)` is torsion-free over `ℤ`. -/
theorem IsMinimalCWSpace.isTorsionFree_singularCohomology_int {X : Type}
    [TopologicalSpace X] (hX : IsMinimalCWSpace X) (k : ℕ) :
    Module.IsTorsionFree ℤ
      ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  have := hX.free_singularCohomology_int k
  inferInstance

end HomologyCohomology

/-! ### 5. Positive witnesses and sharpness counterexample -/

section Witnesses

/-- Every empty topological space is a minimal topological space. -/
theorem isMinimalCWSpace_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X] :
    IsMinimalCWSpace X := by
  have : DiscreteTopology X := Subsingleton.discreteTopology
  have hmin : IsMinimalCWComplex (Set.univ : Set X) := by
    refine ⟨inferInstance, fun k ↦ ?_⟩
    have : Finite (RelCWComplex.cell (Set.univ : Set X) k) :=
      RelCWComplex.FiniteType.finite_cell k
    have hempty : IsEmpty (RelCWComplex.cell (Set.univ : Set X) k) := by
      cases k with
      | zero =>
        exact (Nat.card_eq_zero.mp
          ((TauCeti.nat_card_cell_univ_zero (X := X)).trans Nat.card_of_isEmpty)).resolve_right
          (not_infinite_iff_finite.mpr inferInstance)
      | succ m => exact TauCeti.isEmpty_cell_univ_succ m
    have hZ : IsZero
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) k).obj
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj
          (TopCat.of (Set.univ : Set X))) :=
      TauCeti.isZero_singularHomology_of_isEmpty_cell (Set.univ : Set X)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) k
    have : Subsingleton
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) k).obj
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj
          (TopCat.of (Set.univ : Set X))) :=
      ModuleCat.isZero_iff_subsingleton.mp hZ
    rw [Nat.card_of_isEmpty, TauCeti.bettiNumber_def, Module.finrank_zero_of_subsingleton]
  exact hmin.isMinimalCWSpace_univ

/-- Every contractible topological space is a minimal topological space. -/
theorem isMinimalCWSpace_of_contractibleSpace {X : Type u} [TopologicalSpace X]
    [ContractibleSpace X] : IsMinimalCWSpace X := by
  let pt : Set PUnit.{u + 1} := Set.univ
  have hpt : IsMinimalCWComplex pt := by
    refine ⟨inferInstance, fun k ↦ ?_⟩
    rw [TauCeti.bettiNumber_def,
      ModuleCat.finrank_singularHomology_of_contractibleSpace
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (TopCat.of pt) k]
    cases k with
    | zero =>
      simpa [pt, Module.finrank_self (ULift.{u} ℚ)] using
        TauCeti.nat_card_cell_univ_zero (X := PUnit.{u + 1})
    | succ m =>
      have : IsEmpty (RelCWComplex.cell pt (m + 1)) :=
        TauCeti.isEmpty_cell_univ_succ m
      simp [Nat.card_of_isEmpty]
  exact PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace
    (ContractibleSpace.hequiv pt X).some hpt.isMinimalCWSpace

/-- The polar CW structure `TauCeti.sphereCWComplex` on the unit sphere of an `(n + 1)`-dimensional
Euclidean space is a minimal CW complex. -/
theorem isMinimalCWComplex_sphereCWComplex {ι : Type u} [Fintype ι] {n : ℕ}
    (h : Fintype.card ι = n + 1) :
    @IsMinimalCWComplex _ _ (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
      (TauCeti.sphereCWComplex h) := by
  let _ : CWComplex (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := TauCeti.sphereCWComplex h
  have hfin : RelCWComplex.Finite (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
    TauCeti.finite_sphereCWComplex h
  refine ⟨hfin.toFiniteType, fun k ↦ ?_⟩
  have hcard : Nat.card (RelCWComplex.cell (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) k) =
      (if k = 0 then 1 else 0) + if k = n then 1 else 0 :=
    TauCeti.nat_card_cell_sphereCWComplex h k
  have hE : Module.finrank ℝ (EuclideanSpace ℝ ι) = n + 1 := by simp [h]
  rw [hcard, TauCeti.bettiNumber_def,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) hE k]
  have hQ : Module.finrank (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) = 1 :=
    Module.finrank_self (ULift.{u} ℚ)
  rw [hQ, add_comm]

private def unitSphereHomeomorphSphere {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere x r where
  toFun y := ⟨r • y.val + x, by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mem_sphere_zero_iff_norm.mp y.property, mul_one]⟩
  invFun z := ⟨r⁻¹ • (z.val - x), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      ← dist_eq_norm, Metric.mem_sphere.mp z.property, inv_mul_cancel₀ hr.ne']⟩
  left_inv y := Subtype.ext <| by simp [hr.ne']
  right_inv z := Subtype.ext <| by simp [hr.ne']
  continuous_toFun := ((continuous_const.smul continuous_subtypeVal).add
    continuous_const).subtype_mk _
  continuous_invFun := (continuous_const.smul (continuous_subtypeVal.sub
    continuous_const)).subtype_mk _

/-- Every metric sphere `Metric.sphere x r` in a finite-dimensional real normed vector space `E` is
a minimal topological space. -/
theorem isMinimalCWSpace_sphere {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {r : ℝ} :
    IsMinimalCWSpace (Metric.sphere x r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have : IsEmpty (Metric.sphere x r) := by
      rw [Metric.sphere_eq_empty_of_neg hr]
      infer_instance
    exact isMinimalCWSpace_of_isEmpty
  · have hsub : Subsingleton (Metric.sphere x (0 : ℝ)) :=
      ⟨fun a b ↦ Subtype.ext <|
        (dist_eq_zero.mp (Metric.mem_sphere.mp a.property)).trans
          (dist_eq_zero.mp (Metric.mem_sphere.mp b.property)).symm⟩
    have : Unique (Metric.sphere x (0 : ℝ)) := uniqueOfSubsingleton ⟨x, by simp⟩
    exact isMinimalCWSpace_of_contractibleSpace
  · suffices hunit : IsMinimalCWSpace (Metric.sphere (0 : E) 1) from
      PaperLib.Homeomorph.isMinimalCWSpace (unitSphereHomeomorphSphere x hr) hunit
    rcases (Module.finrank ℝ E).eq_zero_or_pos with hE | hE
    · have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hE
      have : IsEmpty (Metric.sphere (0 : E) 1) :=
        ⟨fun v ↦ by
          have hv0 : v.val = 0 := hsubE.elim v.val 0
          have hv1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
          rw [hv0, norm_zero] at hv1
          exact zero_ne_one hv1⟩
      exact isMinimalCWSpace_of_isEmpty
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hE.ne'
      have hcard : Fintype.card (ULift.{u} (Fin (n + 1))) = n + 1 := by simp
      let _ : CWComplex (Metric.sphere
          (0 : EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) 1) :=
        TauCeti.sphereCWComplex hcard
      have hmin := isMinimalCWComplex_sphereCWComplex hcard
      exact PaperLib.Homeomorph.isMinimalCWSpace
        (TauCeti.sphereHomeomorphOfFinrankEq
          (F := EuclideanSpace ℝ (ULift.{u} (Fin (n + 1))))
          (by simp [hn])).symm hmin.isMinimalCWSpace

/-- For every `n : ℕ`, the categorical `n`-sphere `TopCat.sphere.{u} n` is a minimal topological
space. -/
theorem isMinimalCWSpace_topCatSphere (n : ℕ) :
    IsMinimalCWSpace (TopCat.sphere.{u} n) :=
  PaperLib.Homeomorph.isMinimalCWSpace (TauCeti.diskBoundaryHomeomorph (n + 1)).symm
    isMinimalCWSpace_sphere

/-- The Schubert CW structure `TauCeti.ComplexProjectiveSpace.cwComplex n` on complex projective
space `ℂPⁿ` is a minimal CW complex. -/
theorem isMinimalCWComplex_complexProjectiveSpace (n : ℕ) :
    @IsMinimalCWComplex _ _ (Set.univ : Set (TauCeti.ComplexProjectiveSpace n))
      (TauCeti.ComplexProjectiveSpace.cwComplex n) := by
  let _ : CWComplex (Set.univ : Set (TauCeti.ComplexProjectiveSpace n)) :=
    TauCeti.ComplexProjectiveSpace.cwComplex n
  have hfin := TauCeti.ComplexProjectiveSpace.finite_cwComplex (n := n)
  refine ⟨hfin.toFiniteType, fun k ↦ ?_⟩
  let Q := ULift.{0} ℚ
  let MQ : ModuleCat.{0} Q := ModuleCat.of Q Q
  have hcard : Nat.card (RelCWComplex.cell (Set.univ : Set (TauCeti.ComplexProjectiveSpace n)) k) =
      if Even k ∧ k ≤ 2 * n then 1 else 0 :=
    TauCeti.ComplexProjectiveSpace.nat_card_cell_cwComplex k
  have hbetti : TauCeti.bettiNumber Q (TauCeti.ComplexProjectiveSpace n) k =
      if Even k ∧ k ≤ 2 * n then 1 else 0 := by
    rw [TauCeti.bettiNumber_def]
    split_ifs with hk
    · obtain ⟨⟨i, hi⟩, hkn⟩ := hk
      have rfl_k : k = 2 * i := by omega
      subst rfl_k
      have hin : i ≤ n := by omega
      exact (TauCeti.ComplexProjectiveSpace.singularHomologyIso MQ hin).toLinearEquiv.finrank_eq
        |>.trans (Module.finrank_self Q)
    · rcases Nat.even_or_odd k with hev | hodd
      · have hgt : 2 * n < k := Nat.lt_of_not_le fun hle ↦ hk ⟨hev, hle⟩
        have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) k).obj
            MQ).obj (TopCat.of (TauCeti.ComplexProjectiveSpace n))) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt MQ hgt)
        exact Module.finrank_zero_of_subsingleton
      · have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) k).obj
            MQ).obj (TopCat.of (TauCeti.ComplexProjectiveSpace n))) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd MQ hodd)
        exact Module.finrank_zero_of_subsingleton
  rw [hcard, (Homeomorph.Set.univ (TauCeti.ComplexProjectiveSpace n)).toHomotopyEquiv.bettiNumber_eq
    Q k, hbetti]

/-- For every `n : ℕ`, complex projective space `ℂPⁿ` is a minimal topological space. -/
theorem isMinimalCWSpace_complexProjectiveSpace (n : ℕ) :
    IsMinimalCWSpace (TauCeti.ComplexProjectiveSpace n) := by
  let _ : CWComplex (Set.univ : Set (TauCeti.ComplexProjectiveSpace n)) :=
    TauCeti.ComplexProjectiveSpace.cwComplex n
  exact (isMinimalCWComplex_complexProjectiveSpace n).isMinimalCWSpace_univ

/-- The second integral singular cohomology group `H^2(ℝP²; ℤ) ≅ ℤ/2ℤ` of the real projective
plane is not torsion-free over `ℤ`. -/
theorem not_isTorsionFree_singularCohomology_realProjectiveSpace_two :
    ¬ Module.IsTorsionFree ℤ
      ((TopCat.of (TauCeti.RealProjectiveSpace 2)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) := by
  intro hTF
  let e := TauCeti.RealProjectiveSpace.singularCohomologyIntLinearEquivOfEven
    (N := 2) (k := 2) (by decide) (by decide) (by decide)
  have : Module.IsTorsionFree ℤ (ZMod 2) :=
    Function.Injective.moduleIsTorsionFree e.symm e.symm.injective e.symm.map_smul
  have hreg : IsRegular (2 : ℤ) := IsRegular.of_ne_zero (by decide)
  exact one_ne_zero
    (hreg.isSMulRegular (by decide : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2)))

/-- The real projective plane `ℝP²` is not a minimal topological space: any minimal CW model would
force `H^2(ℝP²; ℤ)` to be torsion-free over `ℤ`, contradicting `H^2(ℝP²; ℤ) ≅ ℤ/2ℤ`. -/
theorem not_isMinimalCWSpace_realProjectiveSpace_two :
    ¬ IsMinimalCWSpace (TauCeti.RealProjectiveSpace 2) :=
  fun h ↦ not_isTorsionFree_singularCohomology_realProjectiveSpace_two
    (h.isTorsionFree_singularCohomology_int 2)

end Witnesses

end PaperLib.TopologicalSpace
