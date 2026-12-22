module

public import PaperLib.AlgebraicTopology.Cellular.MinimalSpace
public import PaperLib.Geometry.ToricArrangement.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles

import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
import TauCeti.AlgebraicTopology.Singular.Torus.Basic
import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.Topology.Homotopy.Punctured.StarConvex
import PaperLib.Meta.Megatheorem

/-!
# Minimality of Complexified Toric Arrangements, Integral Cohomology, and Sharpness

This module states the published minimality pillar of d'Antonio and Delucchi for complexified toric
arrangements (`ToricArrangement.IsComplexified.isMinimalCWSpace_complement`), derives its standard
homotopy, homeomorphism, diffeomorphism, and integral homology/cohomology freeness and
torsion-freeness corollaries, and establishes five unconditional base-case and hypothesis-sharpness
witnesses under standard Lean axioms.

## Main declarations

- **Published minimality pillar**:
  - `ToricArrangement.IsComplexified.isMinimalCWSpace_complement`: for any complexified toric
    arrangement `A : ToricArrangement m n` (`‖(A.param i : ℂ)‖ = 1` for all `i`), the complement
    manifold `A.complement` is a minimal topological space (Giacomo d'Antonio and Emanuele Delucchi,
    *Minimality of toric arrangements*, J. Eur. Math. Soc. 17 (2015), no. 3, 483–521, Corollary 93).
- **Centered, invariance, and integral cohomology corollaries (`@[megatheorem_corollary]`)**:
  - `ToricArrangement.IsCentered.isMinimalCWSpace_complement`,
    `ToricArrangement.isMinimalCWSpace_complement_centered`: centered complements are minimal.
  - `ToricArrangement.IsComplexified.isMinimalCWSpace_of_homotopyEquiv`,
    `ToricArrangement.IsComplexified.isMinimalCWSpace_of_homeomorph`,
    `ToricArrangement.IsComplexified.isMinimalCWSpace_of_diffeomorph`,
    `ToricArrangement.IsCentered.isMinimalCWSpace_of_diffeomorph`: transfer of minimality across
    homotopy equivalences, homeomorphisms, and `C^r` diffeomorphisms.
  - `ToricArrangement.IsComplexified.free_singularHomology_complement_int`,
    `ToricArrangement.IsComplexified.isTorsionFree_singularHomology_complement_int`,
    `ToricArrangement.IsComplexified.free_singularCohomology_complement_int`,
    `ToricArrangement.IsComplexified.isTorsionFree_singularCohomology_complement_int`,
    `ToricArrangement.IsCentered.free_singularCohomology_complement_int`,
    `ToricArrangement.IsCentered.isTorsionFree_singularCohomology_complement_int`: freeness and
    torsion-freeness of integral singular homology and cohomology of complexified and centered
    complements.
- **Unconditional base cases and hypothesis-sharpness witnesses (under standard Lean axioms)**:
  - `ToricArrangement.isMinimalCWSpace_torus`,
    `ToricArrangement.isMinimalCWSpace_complement_of_isEmpty`: the ambient complex algebraic torus
    `(Fin n → ℂ)ˣ` and every empty toric arrangement (`m = 0`) are minimal topological spaces.
  - `ToricArrangement.isMinimalCWSpace_complement_of_zero_row`: any arrangement with a zero row and
    unit parameter has empty (hence minimal) complement.
  - `ToricArrangement.isMinimalCWComplex_wedgeCircles_two`,
    `ToricArrangement.puncturedOneTorusArrangement`,
    `ToricArrangement.isMinimalCWSpace_complement_puncturedOneTorusArrangement`: the figure-eight
    wedge `S¹ ∨ S¹` is a minimal CW complex and the centered punctured one-torus `ℂˣ \ {1}` is
    homotopy equivalent to `S¹ ∨ S¹`, hence minimal.
  - `ToricArrangement.scaledOneTorusArrangement`,
    `ToricArrangement.not_isComplexified_scaledOneTorusArrangement`,
    `ToricArrangement.disjoint_subtorus_scaledOneTorusArrangement_unitTorus`,
    `ToricArrangement.scaledOneTorusComplementDiffeomorph`,
    `ToricArrangement.isMinimalCWSpace_complement_scaledOneTorusArrangement`: rank-one
    non-complexified arrangement `z₁ = 2` in `ℂˣ` whose subtorus misses the compact torus `S¹`, yet
    whose complement is `C^r` diffeomorphic to the centered punctured one-torus and minimal.
  - `ToricArrangement.parallelOneTorusArrangement`,
    `ToricArrangement.rank_matrix_parallelOneTorusArrangement`,
    `ToricArrangement.not_isComplexified_parallelOneTorusArrangement`,
    `ToricArrangement.subtorus_inter_parallelOneTorusArrangement`,
    `ToricArrangement.not_exists_isCentered_subtorus_equiv_parallelOneTorusArrangement`: non-maximal
    rank (`1 < 2`) arrangement of two parallel subtori `{1}` and `{2}` in `ℂˣ` that cannot be mapped
    subtorus-by-subtorus to any centered arrangement by any bijection of `ℂˣ`.

## References

* Elia Saini, *Centering toric arrangements of maximal rank*, arXiv:2209.03044 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Metric Set TopologicalSpace PaperLib.TopologicalSpace Topology
open scoped Manifold ContDiff unitInterval

namespace ToricArrangement

/-! ### 1. Published Minimality Pillar and Standard Corollaries -/

/-- **Minimality of complexified toric arrangement complements** (Giacomo d'Antonio and Emanuele
Delucchi, *Minimality of toric arrangements*, J. Eur. Math. Soc. 17 (2015), no. 3, 483–521,
Corollary 93): for every complexified toric arrangement `A : ToricArrangement m n` in
`(Fin n → ℂ)ˣ` (meaning `‖(A.param i : ℂ)‖ = 1` for all `i : Fin m`), the open complement manifold
`A.complement` is a minimal topological space. -/
megatheorem IsComplexified.isMinimalCWSpace_complement {m n : ℕ} {A : ToricArrangement m n}
    (hA : A.IsComplexified) : IsMinimalCWSpace A.complement

/-- Every centered toric arrangement has a minimal complement manifold. -/
@[megatheorem_corollary]
theorem IsCentered.isMinimalCWSpace_complement {m n : ℕ} {A : ToricArrangement m n}
    (hA : A.IsCentered) : IsMinimalCWSpace A.complement :=
  hA.isComplexified.isMinimalCWSpace_complement

/-- For any integer exponent matrix `M : Matrix (Fin m) (Fin n) ℤ`, the canonical centered
arrangement `(centered M).complement` is a minimal topological space. -/
@[megatheorem_corollary]
theorem isMinimalCWSpace_complement_centered {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    IsMinimalCWSpace (centered M).complement :=
  (isCentered_centered M).isMinimalCWSpace_complement

/-- Any topological space homotopy equivalent to the complement of a complexified toric arrangement
is a minimal topological space. -/
@[megatheorem_corollary]
theorem IsComplexified.isMinimalCWSpace_of_homotopyEquiv {m n : ℕ} {B : ToricArrangement m n}
    (hB : B.IsComplexified) {X : Type} [TopologicalSpace X]
    (e : ContinuousMap.HomotopyEquiv X B.complement) : IsMinimalCWSpace X :=
  PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace e.symm hB.isMinimalCWSpace_complement

/-- Any topological space homeomorphic to the complement of a complexified toric arrangement is a
minimal topological space. -/
@[megatheorem_corollary]
theorem IsComplexified.isMinimalCWSpace_of_homeomorph {m n : ℕ} {B : ToricArrangement m n}
    (hB : B.IsComplexified) {X : Type} [TopologicalSpace X] (e : X ≃ₜ B.complement) :
    IsMinimalCWSpace X :=
  PaperLib.Homeomorph.isMinimalCWSpace e.symm hB.isMinimalCWSpace_complement

/-- Any manifold `C^r` diffeomorphic to the complement of a complexified toric arrangement is a
minimal topological space. -/
@[megatheorem_corollary]
theorem IsComplexified.isMinimalCWSpace_of_diffeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*}
    [TopologicalSpace H] {IM : ModelWithCorners 𝕜 E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {r : ℕ∞ω} {m n : ℕ} {B : ToricArrangement m n} (hB : B.IsComplexified)
    (e : M ≃ₘ^r⟮IM, 𝓘(𝕜, Fin n → ℂ)⟯ B.complement) : IsMinimalCWSpace M :=
  PaperLib.Diffeomorph.isMinimalCWSpace e.symm hB.isMinimalCWSpace_complement

/-- Any manifold `C^r` diffeomorphic to the complement of a centered toric arrangement is a minimal
topological space. -/
@[megatheorem_corollary]
theorem IsCentered.isMinimalCWSpace_of_diffeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*}
    [TopologicalSpace H] {IM : ModelWithCorners 𝕜 E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {r : ℕ∞ω} {m n : ℕ} {B : ToricArrangement m n} (hB : B.IsCentered)
    (e : M ≃ₘ^r⟮IM, 𝓘(𝕜, Fin n → ℂ)⟯ B.complement) : IsMinimalCWSpace M :=
  hB.isComplexified.isMinimalCWSpace_of_diffeomorph e

/-- Integral singular homology `H_k(A.complement; ℤ)` of a complexified toric arrangement complement
is a free `ℤ`-module in every degree `k : ℕ`. -/
@[megatheorem_corollary]
theorem IsComplexified.free_singularHomology_complement_int {m n : ℕ} {A : ToricArrangement m n}
    (hA : A.IsComplexified) (k : ℕ) :
    Module.Free ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of A.complement)) :=
  hA.isMinimalCWSpace_complement.free_singularHomology_int k

/-- Integral singular homology `H_k(A.complement; ℤ)` of a complexified toric arrangement complement
is torsion-free over `ℤ` in every degree `k : ℕ`. -/
@[megatheorem_corollary]
theorem IsComplexified.isTorsionFree_singularHomology_complement_int {m n : ℕ}
    {A : ToricArrangement m n} (hA : A.IsComplexified) (k : ℕ) :
    Module.IsTorsionFree ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of A.complement)) :=
  hA.isMinimalCWSpace_complement.isTorsionFree_singularHomology_int k

/-- Integral singular cohomology `H^k(A.complement; ℤ)` of a complexified toric arrangement
complement is a free `ℤ`-module in every degree `k : ℕ`. -/
@[megatheorem_corollary]
theorem IsComplexified.free_singularCohomology_complement_int {m n : ℕ} {A : ToricArrangement m n}
    (hA : A.IsComplexified) (k : ℕ) :
    Module.Free ℤ
      ((TopCat.of A.complement).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  hA.isMinimalCWSpace_complement.free_singularCohomology_int k

/-- Integral singular cohomology `H^k(A.complement; ℤ)` of a complexified toric arrangement
complement is torsion-free over `ℤ` in every degree `k : ℕ`. -/
@[megatheorem_corollary]
theorem IsComplexified.isTorsionFree_singularCohomology_complement_int {m n : ℕ}
    {A : ToricArrangement m n} (hA : A.IsComplexified) (k : ℕ) :
    Module.IsTorsionFree ℤ
      ((TopCat.of A.complement).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  hA.isMinimalCWSpace_complement.isTorsionFree_singularCohomology_int k

/-- Integral singular cohomology `H^k(A.complement; ℤ)` of a centered toric arrangement complement
is a free `ℤ`-module in every degree `k : ℕ`. -/
@[megatheorem_corollary]
theorem IsCentered.free_singularCohomology_complement_int {m n : ℕ} {A : ToricArrangement m n}
    (hA : A.IsCentered) (k : ℕ) :
    Module.Free ℤ
      ((TopCat.of A.complement).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  hA.isComplexified.free_singularCohomology_complement_int k

/-- Integral singular cohomology `H^k(A.complement; ℤ)` of a centered toric arrangement complement
is torsion-free over `ℤ` in every degree `k : ℕ`. -/
@[megatheorem_corollary]
theorem IsCentered.isTorsionFree_singularCohomology_complement_int {m n : ℕ}
    {A : ToricArrangement m n} (hA : A.IsCentered) (k : ℕ) :
    Module.IsTorsionFree ℤ
      ((TopCat.of A.complement).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  hA.isComplexified.isTorsionFree_singularCohomology_complement_int k

/-! ### 2. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

/-! #### (1) Ambient Algebraic Torus `(Fin n → ℂ)ˣ` and Empty Arrangements (`m = 0`) -/

private def piUnitsHomeomorph (n : ℕ) : (Fin n → ℂ)ˣ ≃ₜ (Fin n → ℂˣ) where
  toEquiv := MulEquiv.piUnits.toEquiv
  continuous_toFun := continuous_pi fun j ↦
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      ((continuous_apply j).comp Units.continuous_val)
  continuous_invFun :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      (continuous_pi fun j ↦ Units.continuous_val.comp (continuous_apply j))

private def complexUnitsHomeomorphComplZero : ℂˣ ≃ₜ ({(0 : ℂ)}ᶜ : Set ℂ) where
  toFun u := ⟨(u : ℂ), u.ne_zero⟩
  invFun z := Units.mk0 z.val z.property
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := Units.continuous_val.subtype_mk _
  continuous_invFun :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr continuous_subtypeVal

private def complexUnitsHomotopyEquivTopCatSphere :
    ContinuousMap.HomotopyEquiv ℂˣ (TopCat.sphere.{0} 1) :=
  (complexUnitsHomeomorphComplZero.toHomotopyEquiv.trans
    (TauCeti.complSingletonHomotopyEquivSphere (0 : ℂ))).trans
    ((TauCeti.sphereHomeomorphOfFinrankEq (E := ℂ)
      (F := EuclideanSpace ℝ (ULift.{0} (Fin 2)))
      (by simp [Complex.finrank_real_complex])).trans
      (TauCeti.diskBoundaryHomeomorph (1 + 1)).symm).toHomotopyEquiv

private def finZeroArrowHomeomorphPUnit (α : Type*) [TopologicalSpace α] :
    (Fin 0 → α) ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := Fin.elim0
  left_inv _ := funext fun i ↦ Fin.elim0 i
  right_inv := fun ⟨⟩ ↦ rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_pi fun i ↦ Fin.elim0 i

private def piHomotopyEquiv :
    ∀ n : ℕ, ContinuousMap.HomotopyEquiv (Fin n → ℂˣ) (Fin n → TopCat.sphere.{0} 1)
  | 0 =>
    (finZeroArrowHomeomorphPUnit ℂˣ).toHomotopyEquiv.trans
      (finZeroArrowHomeomorphPUnit (TopCat.sphere.{0} 1)).symm.toHomotopyEquiv
  | n + 1 =>
    let splitX : (Fin (n + 1) → ℂˣ) ≃ₜ ℂˣ × (Fin n → ℂˣ) :=
      (Homeomorph.piCongrLeft (Y := fun _ ↦ ℂˣ) (finSuccEquiv n)).trans
        (TauCeti.piOptionEquivProdHomeomorph fun _ ↦ ℂˣ)
    let splitY : (Fin (n + 1) → TopCat.sphere.{0} 1) ≃ₜ
        TopCat.sphere.{0} 1 × (Fin n → TopCat.sphere.{0} 1) :=
      (Homeomorph.piCongrLeft (Y := fun _ ↦ TopCat.sphere.{0} 1) (finSuccEquiv n)).trans
        (TauCeti.piOptionEquivProdHomeomorph fun _ ↦ TopCat.sphere.{0} 1)
    (splitX.toHomotopyEquiv.trans
      (complexUnitsHomotopyEquivTopCatSphere.prodCongr (piHomotopyEquiv n))).trans
      splitY.symm.toHomotopyEquiv

private theorem exists_torus_minimalCW (n : ℕ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y) (_ : CWComplex C)
      (_ : RelCWComplex.Finite C),
      (∀ k : ℕ, Nat.card (RelCWComplex.cell C k) = n.choose k) ∧
        Nonempty ((Fin n → TopCat.sphere.{0} 1) ≃ₜ C) := by
  induction n with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, Set.univ, inferInstance, inferInstance, ?_, ?_⟩
    · intro k
      cases k with
      | zero => simpa using TauCeti.nat_card_cell_univ_zero (X := PUnit)
      | succ j =>
        have : IsEmpty (RelCWComplex.cell (Set.univ : Set PUnit) (j + 1)) :=
          TauCeti.isEmpty_cell_univ_succ j
        exact Nat.card_of_isEmpty
    · exact ⟨(finZeroArrowHomeomorphPUnit (TopCat.sphere.{0} 1)).trans
        (Homeomorph.Set.univ PUnit).symm⟩
  | succ n ih =>
    obtain ⟨Y, tY, hT2Y, C, hCWC, hFinC, hcardC, ⟨homeoC⟩⟩ := ih
    let S : Set (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
      sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 2))) 1
    have hcard2 : Fintype.card (ULift.{0} (Fin 2)) = 1 + 1 := by simp
    let _ : CWComplex S := TauCeti.sphereCWComplex hcard2
    let _ : RelCWComplex.Finite S := TauCeti.finite_sphereCWComplex hcard2
    refine ⟨EuclideanSpace ℝ (ULift.{0} (Fin 2)) × Y, inferInstance, inferInstance, S ×ˢ C,
      TauCeti.cwComplexProd, TauCeti.finite_cwComplexProd, ?_, ?_⟩
    · intro k
      have hprod : Nat.card (RelCWComplex.cell (S ×ˢ C) k) =
          ∑ pq ∈ Finset.antidiagonal k,
            Nat.card (RelCWComplex.cell S pq.1) * Nat.card (RelCWComplex.cell C pq.2) :=
        TauCeti.nat_card_cell_prod k
      have hS (p : ℕ) : Nat.card (RelCWComplex.cell S p) =
          (if p = 0 then 1 else 0) + if p = 1 then 1 else 0 :=
        TauCeti.nat_card_cell_sphereCWComplex hcard2 p
      rw [hprod]
      cases k with
      | zero => simp [hS, hcardC]
      | succ j =>
        rw [Finset.Nat.sum_antidiagonal_succ]
        simp only [hS, hcardC]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hzero : ∑ i ∈ Finset.range (j + 1),
            ((if i + 1 = 0 then 1 else 0) + if i + 1 = 1 then 1 else 0) * n.choose (j - i) =
            n.choose j := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb0
            simp [hb0]
          · simp
        rw [hzero]
        simpa [add_comm] using (Nat.choose_succ_succ n j).symm
    · let splitY : (Fin (n + 1) → TopCat.sphere.{0} 1) ≃ₜ
          TopCat.sphere.{0} 1 × (Fin n → TopCat.sphere.{0} 1) :=
        (Homeomorph.piCongrLeft (Y := fun _ ↦ TopCat.sphere.{0} 1) (finSuccEquiv n)).trans
          (TauCeti.piOptionEquivProdHomeomorph fun _ ↦ TopCat.sphere.{0} 1)
      let sphereHomeo : TopCat.sphere.{0} 1 ≃ₜ S := TauCeti.diskBoundaryHomeomorph (1 + 1)
      exact ⟨(splitY.trans (sphereHomeo.prodCongr homeoC)).trans (Homeomorph.Set.prod S C).symm⟩

/-- For every dimension `n : ℕ`, the ambient complex algebraic torus `(Fin n → ℂ)ˣ` is a minimal
topological space (proved unconditionally via radial deformation onto `(S¹)^n` and the iterated
product CW structure). -/
theorem isMinimalCWSpace_torus (n : ℕ) : IsMinimalCWSpace (Fin n → ℂ)ˣ := by
  obtain ⟨Y, tY, hT2Y, C, hCWC, hFinC, hcardC, ⟨homeoC⟩⟩ := exists_torus_minimalCW n
  have hminCW : IsMinimalCWComplex C := by
    refine isMinimalCWComplex_iff.mpr ⟨hFinC.toFiniteType, fun k ↦ ?_⟩
    rw [hcardC k,
      ← homeoC.toHomotopyEquiv.bettiNumber_eq (ULift.{0} ℚ) k,
      TauCeti.bettiNumber_def,
      ModuleCat.finrank_singularHomology_torus
        (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) (Fin n) k,
      Module.finrank_self (ULift.{0} ℚ), mul_one, Nat.card_fin]
  have hheq : ContinuousMap.HomotopyEquiv (Fin n → ℂ)ˣ C :=
    ((piUnitsHomeomorph n).toHomotopyEquiv.trans (piHomotopyEquiv n)).trans
      homeoC.toHomotopyEquiv
  exact PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace hheq.symm hminCW.isMinimalCWSpace

/-- Every empty toric arrangement (`IsEmpty (Fin m)`, i.e. `m = 0`) in `(Fin n → ℂ)ˣ` has a minimal
complement manifold. -/
theorem isMinimalCWSpace_complement_of_isEmpty {m n : ℕ} [IsEmpty (Fin m)]
    (A : ToricArrangement m n) : IsMinimalCWSpace A.complement := by
  have htop : (A.complement : Set (Fin n → ℂ)ˣ) = Set.univ :=
    congrArg SetLike.coe (A.complement_eq_top_of_isEmpty)
  let e : A.complement ≃ₜ (Fin n → ℂ)ˣ :=
    (Homeomorph.setCongr htop).trans (Homeomorph.Set.univ (Fin n → ℂ)ˣ)
  exact PaperLib.Homeomorph.isMinimalCWSpace e.symm (isMinimalCWSpace_torus n)

/-! #### (2) Degenerate Zero-Row Centered Arrangements -/

/-- If a toric arrangement `A` has a zero exponent row `A.matrix i = 0` with unit parameter
`A.param i = 1`, then `A.complement` is empty and hence a minimal topological space. -/
theorem isMinimalCWSpace_complement_of_zero_row {m n : ℕ} {A : ToricArrangement m n} (i : Fin m)
    (hrow : A.matrix i = 0) (hparam : A.param i = 1) : IsMinimalCWSpace A.complement := by
  have := A.isEmpty_complement_of_zero_row i hrow hparam
  exact PaperLib.TopologicalSpace.isMinimalCWSpace_of_isEmpty

/-! #### (3) Figure-Eight Wedge `S¹ ∨ S¹` and Centered Punctured One-Torus `ℂˣ \ {1}` -/

/-- The standard CW structure `TauCeti.WedgeSum.circleCWComplex` on the figure-eight wedge of two
circles `TauCeti.WedgeSum (fun _ : Fin 2 ↦ (1 : Circle))` is a minimal CW complex (`c_0 = 1 = b_0`,
`c_1 = 2 = b_1`, and `c_k = 0 = b_k` for `k ≥ 2`). -/
theorem isMinimalCWComplex_wedgeCircles_two :
    IsMinimalCWComplex
      (Set.univ : Set (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) := by
  let W := TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)
  let CW : Set W := Set.univ
  let Q := ULift.{0} ℚ
  let MQ : ModuleCat.{0} Q := ModuleCat.of Q Q
  have hfin : RelCWComplex.Finite CW := inferInstance
  have hcard0 : Nat.card (RelCWComplex.cell CW 0) = 1 := Nat.card_unique
  have hcard1 : Nat.card (RelCWComplex.cell CW 1) = 2 := by
    rw [Nat.card_congr (TauCeti.WedgeSum.circleCellOneEquiv (S := Fin 2)), Nat.card_fin]
  have hcard_ge2 (k : ℕ) (hk : 2 ≤ k) : Nat.card (RelCWComplex.cell CW k) = 0 := by
    have : IsEmpty (RelCWComplex.cell CW k) := TauCeti.WedgeSum.isEmpty_cell_circleCWComplex hk
    exact Nat.card_of_isEmpty
  have hb_ge2 (k : ℕ) (hk : 2 ≤ k) :
      Module.finrank Q (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) k).obj
        MQ).obj (TopCat.of CW)) = 0 := by
    have : IsEmpty (RelCWComplex.cell CW k) := TauCeti.WedgeSum.isEmpty_cell_circleCWComplex hk
    have hZ := TauCeti.isZero_singularHomology_of_isEmpty_cell CW MQ k
    have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) k).obj
        MQ).obj (TopCat.of CW)) := ModuleCat.isZero_iff_subsingleton.mp hZ
    exact Module.finrank_zero_of_subsingleton
  have hb0 : Module.finrank Q (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) 0).obj
      MQ).obj (TopCat.of CW)) = 1 := by
    have : PathConnectedSpace W := inferInstance
    have : PathConnectedSpace CW :=
      (Homeomorph.Set.univ W).symm.surjective.pathConnectedSpace
        (Homeomorph.Set.univ W).symm.continuous
    have hredZ : IsZero ((TauCeti.reducedSingularHomologyFunctor MQ 0).obj (TopCat.of CW)) :=
      TauCeti.isZero_reducedSingularHomologyFunctor_zero MQ (TopCat.of CW)
    have : Subsingleton ((TauCeti.reducedSingularHomologyFunctor MQ 0).obj (TopCat.of CW)) :=
      ModuleCat.isZero_iff_subsingleton.mp hredZ
    rw [ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add MQ 0,
      Module.finrank_zero_of_subsingleton, zero_add, ite_eq_left rfl, Module.finrank_self Q]
  have heuler := TauCeti.finsum_finrank_singularHomology_of_finite_cwComplex CW MQ
  have hlhs : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
      ↑(Module.finrank Q (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) i).obj
        MQ).obj (TopCat.of CW)))) =
      1 - (Module.finrank Q (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) 1).obj
        MQ).obj (TopCat.of CW)) : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, hb0]
      omega
    · intro i hi
      by_contra hmem
      have hi2 : 2 ≤ i := by simp at hmem; omega
      exact hi (by simp [hb_ge2 i hi2])
  have hrhs : (Module.finrank Q MQ : ℤ) * TauCeti.cwEulerChar CW = -1 := by
    rw [Module.finrank_self Q, Nat.cast_one, one_mul,
      TauCeti.cwEulerChar_eq_sum_range CW (N := 2)
        (fun m hm ↦ TauCeti.WedgeSum.isEmpty_cell_circleCWComplex hm),
      Finset.sum_range_succ, Finset.sum_range_one, hcard0, hcard1]
    norm_num
  have hb1 : Module.finrank Q (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Q) 1).obj
      MQ).obj (TopCat.of CW)) = 2 := by
    rw [hlhs, hrhs] at heuler
    omega
  refine isMinimalCWComplex_iff.mpr ⟨hfin.toFiniteType, fun k ↦ ?_⟩
  rw [TauCeti.bettiNumber_def]
  match k with
  | 0 => exact hcard0.trans hb0.symm
  | 1 => exact hcard1.trans hb1.symm
  | m + 2 => exact (hcard_ge2 (m + 2) (by omega)).trans (hb_ge2 (m + 2) (by omega)).symm

private def figureEightSet : Set ℂ :=
  sphere (-1 : ℂ) 1 ∪ sphere (1 : ℂ) 1

private theorem zero_mem_figureEightSet : (0 : ℂ) ∈ figureEightSet :=
  Or.inl (by simp [mem_sphere_iff_norm])

private def figureEightLeftLoop : C(Circle, figureEightSet) where
  toFun u := ⟨(-1 : ℂ) + (u : ℂ), Or.inl (by
    rw [mem_sphere_iff_norm, add_sub_cancel_left]
    exact Circle.norm_coe u)⟩
  continuous_toFun :=
    ((continuous_const (y := (-1 : ℂ))).add continuous_subtypeVal).subtype_mk _

@[simp]
private theorem coe_figureEightLeftLoop (u : Circle) :
    (figureEightLeftLoop u : ℂ) = (-1 : ℂ) + (u : ℂ) := rfl

private def figureEightRightLoop : C(Circle, figureEightSet) where
  toFun u := ⟨(1 : ℂ) - (u : ℂ), Or.inr (by
    rw [mem_sphere_iff_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact Circle.norm_coe u)⟩
  continuous_toFun :=
    ((continuous_const (y := (1 : ℂ))).sub continuous_subtypeVal).subtype_mk _

@[simp]
private theorem coe_figureEightRightLoop (u : Circle) :
    (figureEightRightLoop u : ℂ) = (1 : ℂ) - (u : ℂ) := rfl

private def figureEightLoopFamily (i : Fin 2) : C(Circle, figureEightSet) :=
  if (i : ℕ) = 0 then figureEightLeftLoop else figureEightRightLoop

@[simp]
private theorem figureEightLoopFamily_zero :
    figureEightLoopFamily 0 = figureEightLeftLoop := rfl

@[simp]
private theorem figureEightLoopFamily_one :
    figureEightLoopFamily 1 = figureEightRightLoop := rfl

private def wedgeCirclesToFigureEight :
    C(TauCeti.WedgeSum (fun _ : Fin 2 ↦ (1 : Circle)), figureEightSet) :=
  TauCeti.WedgeSum.lift figureEightLoopFamily ⟨0, zero_mem_figureEightSet⟩
    (fun i ↦ by fin_cases i <;> exact Subtype.ext (by simp))

@[simp]
private theorem coe_wedgeCirclesToFigureEight_base :
    (wedgeCirclesToFigureEight (TauCeti.WedgeSum.base (fun _ : Fin 2 ↦ (1 : Circle))) : ℂ) = 0 := by
  simp [wedgeCirclesToFigureEight]

@[simp]
private theorem coe_wedgeCirclesToFigureEight_incl_zero (u : Circle) :
    (wedgeCirclesToFigureEight
      (TauCeti.WedgeSum.incl (fun _ : Fin 2 ↦ (1 : Circle)) 0 u) : ℂ) = (-1 : ℂ) + (u : ℂ) := by
  simp [wedgeCirclesToFigureEight]

@[simp]
private theorem coe_wedgeCirclesToFigureEight_incl_one (u : Circle) :
    (wedgeCirclesToFigureEight
      (TauCeti.WedgeSum.incl (fun _ : Fin 2 ↦ (1 : Circle)) 1 u) : ℂ) = (1 : ℂ) - (u : ℂ) := by
  simp [wedgeCirclesToFigureEight]

private theorem compactSpace_wedgeCircles_two :
    CompactSpace (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) := by
  let q : Unit ⊕ (Fin 2 × Circle) → TauCeti.WedgeSum (fun _ : Fin 2 ↦ (1 : Circle)) :=
    Sum.elim (fun _ ↦ TauCeti.WedgeSum.base (fun _ : Fin 2 ↦ (1 : Circle)))
      (fun p ↦ TauCeti.WedgeSum.incl (fun _ : Fin 2 ↦ (1 : Circle)) p.1 p.2)
  have hprod : Continuous (fun p : Fin 2 × Circle ↦
      TauCeti.WedgeSum.incl (fun _ : Fin 2 ↦ (1 : Circle)) p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr fun i ↦
      (TauCeti.WedgeSum.incl (fun _ : Fin 2 ↦ (1 : Circle)) i).continuous
  have hcont : Continuous q := continuous_sum_dom.mpr ⟨continuous_const, hprod⟩
  have hsurj : Function.Surjective q := fun w ↦ by
    induction w using TauCeti.WedgeSum.ind with
    | base => exact ⟨Sum.inl (), rfl⟩
    | incl i u => exact ⟨Sum.inr (i, u), rfl⟩
  exact isCompact_univ_iff.mp ((isCompact_univ (X := Unit ⊕ (Fin 2 × Circle))).image hcont
    |> fun h ↦ by rwa [image_univ, hsurj.range_eq] at h)

private theorem bijective_wedgeCirclesToFigureEight :
    Function.Bijective wedgeCirclesToFigureEight := by
  have hinter : ∀ z : ℂ, z ∈ sphere (-1 : ℂ) 1 → z ∈ sphere (1 : ℂ) 1 → z = 0 := by
    intro z hz1 hz2
    rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz1
    rw [mem_sphere_iff_norm] at hz2
    have hsq1 : (z.re + 1) * (z.re + 1) + z.im * z.im = 1 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hz1
      rwa [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
        Complex.add_im, Complex.one_im, add_zero, one_pow] at this
    have hsq2 : (z.re - 1) * (z.re - 1) + z.im * z.im = 1 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hz2
      rwa [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero, one_pow] at this
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact Complex.ext hre him
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ heq
    have hval : (wedgeCirclesToFigureEight w₁ : ℂ) = (wedgeCirclesToFigureEight w₂ : ℂ) :=
      congrArg Subtype.val heq
    induction w₁ using TauCeti.WedgeSum.ind with
    | base =>
      induction w₂ using TauCeti.WedgeSum.ind with
      | base => rfl
      | incl j v =>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
        · rw [coe_wedgeCirclesToFigureEight_base, coe_wedgeCirclesToFigureEight_incl_zero] at hval
          have hv1 : (v : ℂ) = 1 := by linear_combination -hval
          have hv : v = 1 := Circle.ext hv1
          simp [hv]
        · rw [coe_wedgeCirclesToFigureEight_base, coe_wedgeCirclesToFigureEight_incl_one] at hval
          have hv1 : (v : ℂ) = 1 := by linear_combination hval
          have hv : v = 1 := Circle.ext hv1
          simp [hv]
    | incl i u =>
      induction w₂ using TauCeti.WedgeSum.ind with
      | base =>
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · rw [coe_wedgeCirclesToFigureEight_incl_zero, coe_wedgeCirclesToFigureEight_base] at hval
          have hu1 : (u : ℂ) = 1 := by linear_combination hval
          have hu : u = 1 := Circle.ext hu1
          simp [hu]
        · rw [coe_wedgeCirclesToFigureEight_incl_one, coe_wedgeCirclesToFigureEight_base] at hval
          have hu1 : (u : ℂ) = 1 := by linear_combination -hval
          have hu : u = 1 := Circle.ext hu1
          simp [hu]
      | incl j v =>
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
        · rw [coe_wedgeCirclesToFigureEight_incl_zero,
            coe_wedgeCirclesToFigureEight_incl_zero] at hval
          have huv : (u : ℂ) = (v : ℂ) := by linear_combination hval
          exact congrArg _ (Circle.ext huv)
        · rw [coe_wedgeCirclesToFigureEight_incl_zero,
            coe_wedgeCirclesToFigureEight_incl_one] at hval
          have hz0 : (-1 : ℂ) + (u : ℂ) = 0 := hinter ((-1 : ℂ) + (u : ℂ))
            (by rw [mem_sphere_iff_norm, add_sub_cancel_left]; exact Circle.norm_coe u)
            (by rw [hval, mem_sphere_iff_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
                exact Circle.norm_coe v)
          have hu1 : (u : ℂ) = 1 := by linear_combination hz0
          have hv1 : (v : ℂ) = 1 := by linear_combination hval - hz0
          have hu : u = 1 := Circle.ext hu1
          have hv : v = 1 := Circle.ext hv1
          simp [hu, hv]
        · rw [coe_wedgeCirclesToFigureEight_incl_one,
            coe_wedgeCirclesToFigureEight_incl_zero] at hval
          have hz0 : (1 : ℂ) - (u : ℂ) = 0 := hinter ((1 : ℂ) - (u : ℂ))
            (by rw [hval, mem_sphere_iff_norm, add_sub_cancel_left]; exact Circle.norm_coe v)
            (by rw [mem_sphere_iff_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
                exact Circle.norm_coe u)
          have hu1 : (u : ℂ) = 1 := by linear_combination -hz0
          have hv1 : (v : ℂ) = 1 := by linear_combination hz0 - hval
          have hu : u = 1 := Circle.ext hu1
          have hv : v = 1 := Circle.ext hv1
          simp [hu, hv]
        · rw [coe_wedgeCirclesToFigureEight_incl_one,
            coe_wedgeCirclesToFigureEight_incl_one] at hval
          have huv : (u : ℂ) = (v : ℂ) := by linear_combination -hval
          exact congrArg _ (Circle.ext huv)
  · rintro ⟨z, hz | hz⟩
    · rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
      let u : Circle := ⟨z + 1, mem_sphere_zero_iff_norm.mpr hz⟩
      refine ⟨TauCeti.WedgeSum.incl _ 0 u, ?_⟩
      apply Subtype.ext
      rw [coe_wedgeCirclesToFigureEight_incl_zero]
      change (-1 : ℂ) + (z + 1) = z
      ring
    · rw [mem_sphere_iff_norm] at hz
      have h1z : ‖1 - z‖ = 1 := by rwa [norm_sub_rev]
      let u : Circle := ⟨1 - z, mem_sphere_zero_iff_norm.mpr h1z⟩
      refine ⟨TauCeti.WedgeSum.incl _ 1 u, ?_⟩
      apply Subtype.ext
      rw [coe_wedgeCirclesToFigureEight_incl_one]
      change (1 : ℂ) - (1 - z) = z
      ring

private def wedgeCirclesHomeomorphFigureEight :
    TauCeti.WedgeSum (fun _ : Fin 2 ↦ (1 : Circle)) ≃ₜ figureEightSet :=
  let _ : CompactSpace (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) :=
    compactSpace_wedgeCircles_two
  let e : TauCeti.WedgeSum (fun _ : Fin 2 ↦ (1 : Circle)) ≃ figureEightSet :=
    Equiv.ofBijective wedgeCirclesToFigureEight bijective_wedgeCirclesToFigureEight
  Continuous.homeoOfEquivCompactToT2 (f := e) wedgeCirclesToFigureEight.continuous

private abbrev SymPuncturedPlane : Type := {z : ℂ // z ≠ -1 ∧ z ≠ 1}

private theorem figureEight_subset_symPuncturedPlane {z : ℂ} (hz : z ∈ figureEightSet) :
    z ≠ -1 ∧ z ≠ 1 := by
  rcases hz with hz | hz
  · rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
    refine ⟨fun h ↦ by subst h; norm_num at hz, fun h ↦ by subst h; norm_num at hz⟩
  · rw [mem_sphere_iff_norm] at hz
    refine ⟨fun h ↦ by subst h; norm_num at hz, fun h ↦ by subst h; norm_num at hz⟩

private def figureEightIncl : C(figureEightSet, SymPuncturedPlane) where
  toFun x := ⟨x.val, figureEight_subset_symPuncturedPlane x.property⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

@[simp]
private theorem coe_figureEightIncl (x : figureEightSet) :
    (figureEightIncl x : ℂ) = x.val := rfl

private def pinchIm (t : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, (1 - t * max 0 (1 - 2 * |z.re|)) * z.im⟩

private theorem continuous_pinchIm : Continuous (fun p : ℝ × ℂ ↦ pinchIm p.1 p.2) := by
  have hre : Continuous (fun p : ℝ × ℂ ↦ p.2.re) := Complex.continuous_re.comp continuous_snd
  have him : Continuous (fun p : ℝ × ℂ ↦ p.2.im) := Complex.continuous_im.comp continuous_snd
  have hcut : Continuous (fun p : ℝ × ℂ ↦ max (0 : ℝ) (1 - 2 * |p.2.re|)) :=
    continuous_const.max (continuous_const.sub (continuous_const.mul hre.abs))
  have him' : Continuous (fun p : ℝ × ℂ ↦ (1 - p.1 * max 0 (1 - 2 * |p.2.re|)) * p.2.im) :=
    (continuous_const.sub (continuous_fst.mul hcut)).mul him
  have heq : (fun p : ℝ × ℂ ↦ pinchIm p.1 p.2) =
      fun p : ℝ × ℂ ↦ (Complex.ofReal p.2.re) +
        (Complex.ofReal ((1 - p.1 * max 0 (1 - 2 * |p.2.re|)) * p.2.im)) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [pinchIm]
  rw [heq]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him').mul (continuous_const (y := Complex.I)))

private theorem pinchIm_re (t : ℝ) (z : ℂ) : (pinchIm t z).re = z.re := rfl

private theorem pinchIm_zero (z : ℂ) : pinchIm 0 z = z := by
  apply Complex.ext <;> simp [pinchIm]

private theorem pinchIm_of_re_zero (t : ℝ) (z : ℂ) (hz : z.re = 0)
    (h1 : t = 1 ∨ z.im = 0) : pinchIm t z = 0 := by
  rcases h1 with rfl | him
  · apply Complex.ext <;> simp [pinchIm, hz]
  · apply Complex.ext <;> simp [pinchIm, hz, him]

private theorem pinchIm_ne_neg_one {t : ℝ} {z : ℂ} (hz : z ≠ -1) : pinchIm t z ≠ -1 := by
  intro h
  have hre : z.re = -1 := by simpa [pinchIm] using congrArg Complex.re h
  have hmax : max (0 : ℝ) (1 - 2 * |z.re|) = 0 := by
    rw [hre, abs_neg, abs_one]
    exact max_eq_left (by norm_num)
  have him : z.im = 0 := by
    have := congrArg Complex.im h
    simpa [pinchIm, hmax] using this
  exact hz (Complex.ext (by simpa using hre) (by simpa using him))

private theorem pinchIm_ne_one {t : ℝ} {z : ℂ} (hz : z ≠ 1) : pinchIm t z ≠ 1 := by
  intro h
  have hre : z.re = 1 := by simpa [pinchIm] using congrArg Complex.re h
  have hmax : max (0 : ℝ) (1 - 2 * |z.re|) = 0 := by
    rw [hre, abs_one]
    exact max_eq_left (by norm_num)
  have him : z.im = 0 := by
    have := congrArg Complex.im h
    simpa [pinchIm, hmax] using this
  exact hz (Complex.ext (by simpa using hre) (by simpa using him))

private def leftCircleProj (w : ℂ) : ℂ :=
  -1 + (‖w + 1‖⁻¹ : ℝ) • (w + 1)

private def rightCircleProj (w : ℂ) : ℂ :=
  1 + (‖w - 1‖⁻¹ : ℝ) • (w - 1)

private theorem continuous_leftCircleProj_comp {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) (hne : ∀ a, f a ≠ -1) :
    Continuous (fun a ↦ leftCircleProj (f a)) := by
  have hadd : Continuous (fun a ↦ f a + (1 : ℂ)) := hf.add (continuous_const (y := (1 : ℂ)))
  have hinv : Continuous (fun a ↦ ‖f a + (1 : ℂ)‖⁻¹) :=
    hadd.norm.inv₀ fun a ↦ norm_ne_zero_iff.mpr fun h ↦ hne a (by linear_combination h)
  exact (continuous_const (y := (-1 : ℂ))).add (hinv.smul hadd)

private theorem continuous_rightCircleProj_comp {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) (hne : ∀ a, f a ≠ 1) :
    Continuous (fun a ↦ rightCircleProj (f a)) := by
  have hsub : Continuous (fun a ↦ f a - (1 : ℂ)) := hf.sub (continuous_const (y := (1 : ℂ)))
  have hinv : Continuous (fun a ↦ ‖f a - (1 : ℂ)‖⁻¹) :=
    hsub.norm.inv₀ fun a ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne a))
  exact (continuous_const (y := (1 : ℂ))).add (hinv.smul hsub)

private theorem leftCircleProj_mem_figureEight {w : ℂ} (hw : w ≠ -1) :
    leftCircleProj w ∈ figureEightSet := by
  refine Or.inl ?_
  have hne : w + 1 ≠ 0 := fun h ↦ hw (by linear_combination h)
  have hsub : leftCircleProj w - (-1 : ℂ) = (‖w + 1‖⁻¹ : ℝ) • (w + 1) := by
    dsimp [leftCircleProj]
    ring
  rw [mem_sphere_iff_norm, hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private theorem rightCircleProj_mem_figureEight {w : ℂ} (hw : w ≠ 1) :
    rightCircleProj w ∈ figureEightSet := by
  refine Or.inr ?_
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  rw [mem_sphere_iff_norm, rightCircleProj, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private theorem leftCircleProj_zero : leftCircleProj 0 = 0 := by
  simp [leftCircleProj]

private theorem rightCircleProj_zero : rightCircleProj 0 = 0 := by
  simp [rightCircleProj]

private def symPuncturedRetractVal (t : ℝ) (z : SymPuncturedPlane) : ℂ :=
  if (z : ℂ).re ≤ 0 then leftCircleProj (pinchIm t z.val) else rightCircleProj (pinchIm t z.val)

private theorem continuous_symPuncturedRetractVal_one :
    Continuous (fun z : SymPuncturedPlane ↦ symPuncturedRetractVal 1 z) := by
  have hp : Continuous (fun z : SymPuncturedPlane ↦ pinchIm 1 z.val) :=
    continuous_pinchIm.comp (continuous_const.prodMk continuous_subtypeVal)
  refine Continuous.if_le
    (continuous_leftCircleProj_comp hp fun z ↦ pinchIm_ne_neg_one z.property.1)
    (continuous_rightCircleProj_comp hp fun z ↦ pinchIm_ne_one z.property.2)
    (Complex.continuous_re.comp continuous_subtypeVal)
    (continuous_const (y := (0 : ℝ)))
    (fun z hz ↦ ?_)
  rw [pinchIm_of_re_zero 1 z.val hz (Or.inl rfl), leftCircleProj_zero, rightCircleProj_zero]

private def symPuncturedToFigureEight : C(SymPuncturedPlane, figureEightSet) where
  toFun z := ⟨symPuncturedRetractVal 1 z, by
    dsimp only [symPuncturedRetractVal]
    split_ifs
    · exact leftCircleProj_mem_figureEight (pinchIm_ne_neg_one z.property.1)
    · exact rightCircleProj_mem_figureEight (pinchIm_ne_one z.property.2)⟩
  continuous_toFun :=
    Continuous.subtype_mk continuous_symPuncturedRetractVal_one fun z ↦ by
      dsimp only [symPuncturedRetractVal]
      split_ifs
      · exact leftCircleProj_mem_figureEight (pinchIm_ne_neg_one z.property.1)
      · exact rightCircleProj_mem_figureEight (pinchIm_ne_one z.property.2)

private theorem figureEight_re_le_zero_of_mem_left {z : ℂ} (hz : z ∈ sphere (-1 : ℂ) 1) :
    z.re ≤ 0 := by
  rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
  have hle : |z.re + 1| ≤ ‖z + 1‖ := by simpa using Complex.abs_re_le_norm (z + 1)
  rw [hz] at hle
  linarith [(abs_le.mp hle).2]

private theorem figureEight_re_nonneg_of_mem_right {z : ℂ} (hz : z ∈ sphere (1 : ℂ) 1) :
    0 ≤ z.re := by
  rw [mem_sphere_iff_norm] at hz
  have hle : |z.re - 1| ≤ ‖z - 1‖ := by simpa using Complex.abs_re_le_norm (z - 1)
  rw [hz] at hle
  linarith [(abs_le.mp hle).1]

private theorem figureEight_eq_zero_of_re_eq_zero {z : ℂ} (hz : z ∈ figureEightSet)
    (hre : z.re = 0) : z = 0 := by
  rcases hz with h | h
  · rw [mem_sphere_iff_norm, sub_neg_eq_add] at h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, hre, zero_add, add_zero, one_pow] at hsq
    have him : z.im = 0 := by nlinarith
    exact Complex.ext hre him
  · rw [mem_sphere_iff_norm] at h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, hre, zero_sub, sub_zero, one_pow] at hsq
    have him : z.im = 0 := by nlinarith
    exact Complex.ext hre him

private theorem homotopic_figureEight_left_inv :
    (symPuncturedToFigureEight.comp figureEightIncl).Homotopic
      (ContinuousMap.id figureEightSet) := by
  let Hval : I × figureEightSet → ℂ := fun p ↦
    if (p.2.val : ℂ).re ≤ 0 then
      leftCircleProj (pinchIm (1 - (p.1 : ℝ)) p.2.val)
    else
      rightCircleProj (pinchIm (1 - (p.1 : ℝ)) p.2.val)
  have hHmem (p : I × figureEightSet) : Hval p ∈ figureEightSet := by
    dsimp only [Hval]
    split_ifs
    · exact leftCircleProj_mem_figureEight
        (pinchIm_ne_neg_one (figureEight_subset_symPuncturedPlane p.2.property).1)
    · exact rightCircleProj_mem_figureEight
        (pinchIm_ne_one (figureEight_subset_symPuncturedPlane p.2.property).2)
  have hcont : Continuous Hval := by
    have hp : Continuous (fun p : I × figureEightSet ↦ pinchIm (1 - (p.1 : ℝ)) p.2.val) :=
      continuous_pinchIm.comp
        (((continuous_const (y := (1 : ℝ))).sub
          (continuous_subtypeVal.comp continuous_fst)).prodMk
          (continuous_subtypeVal.comp continuous_snd))
    refine Continuous.if_le
      (continuous_leftCircleProj_comp hp fun p ↦
        pinchIm_ne_neg_one (figureEight_subset_symPuncturedPlane p.2.property).1)
      (continuous_rightCircleProj_comp hp fun p ↦
        pinchIm_ne_one (figureEight_subset_symPuncturedPlane p.2.property).2)
      (Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_snd))
      (continuous_const (y := (0 : ℝ)))
      (fun p hp0 ↦ ?_)
    have hz0 : p.2.val = 0 := figureEight_eq_zero_of_re_eq_zero p.2.property hp0
    rw [hz0, pinchIm_of_re_zero _ 0 Complex.zero_re (Or.inr Complex.zero_im),
      leftCircleProj_zero, rightCircleProj_zero]
  refine ⟨{
    toFun := fun p ↦ ⟨Hval p, hHmem p⟩
    continuous_toFun := Continuous.subtype_mk hcont hHmem
    map_zero_left := fun x ↦ by
      apply Subtype.ext
      change Hval (0, x) = symPuncturedRetractVal 1 (figureEightIncl x)
      dsimp only [Hval, Set.Icc.coe_zero, symPuncturedRetractVal]
      rw [sub_zero, coe_figureEightIncl]
    map_one_left := fun x ↦ by
      apply Subtype.ext
      change Hval (1, x) = x.val
      dsimp only [Hval, Set.Icc.coe_one]
      rw [sub_self, pinchIm_zero]
      split_ifs with hre
      · rcases x.property with hx | hx
        · rw [mem_sphere_iff_norm, sub_neg_eq_add] at hx
          simp [leftCircleProj, hx]
        · have hre0 : x.val.re = 0 := le_antisymm hre (figureEight_re_nonneg_of_mem_right hx)
          have hx0 : x.val = 0 := figureEight_eq_zero_of_re_eq_zero x.property hre0
          rw [hx0, leftCircleProj_zero]
      · rcases x.property with hx | hx
        · exact False.elim (hre (figureEight_re_le_zero_of_mem_left hx))
        · rw [mem_sphere_iff_norm] at hx
          simp [rightCircleProj, hx] }⟩

private def radialLeftStep (s : ℝ) (w : ℂ) : ℂ :=
  -1 + ((1 - s) * ‖w + 1‖⁻¹ + s) • (w + 1)

private def radialRightStep (s : ℝ) (w : ℂ) : ℂ :=
  1 + ((1 - s) * ‖w - 1‖⁻¹ + s) • (w - 1)

private theorem radialLeftStep_mem_symPunctured {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {w : ℂ}
    (hw : w ≠ -1) (hwre : w.re ≤ 0) : radialLeftStep s w ≠ -1 ∧ radialLeftStep s w ≠ 1 := by
  have hadd : w + 1 ≠ 0 := fun h ↦ hw (by linear_combination h)
  have hnorm : 0 < ‖w + 1‖ := norm_pos_iff.mpr hadd
  have hcoeff : 0 < (1 - s) * ‖w + 1‖⁻¹ + s := by
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · simp
    · positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsmul : ((1 - s) * ‖w + 1‖⁻¹ + s) • (w + 1) = 0 := by
      dsimp only [radialLeftStep] at h
      linear_combination h
    exact hadd ((smul_eq_zero.mp hsmul).resolve_left hcoeff.ne')
  · have hre : (radialLeftStep s w).re ≤ 0 := by
      dsimp only [radialLeftStep]
      rw [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.one_re]
      rcases le_or_gt (w.re + 1) 0 with hle | hgt
      · have hnonpos : ((1 - s) * ‖w + 1‖⁻¹ + s) * (w.re + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcoeff.le hle
        linarith
      · have hle_norm : w.re + 1 ≤ ‖w + 1‖ := by
          have habs := Complex.abs_re_le_norm (w + 1)
          rw [Complex.add_re, Complex.one_re, abs_of_pos hgt] at habs
          exact habs
        have h1 : (‖w + 1‖⁻¹) * (w.re + 1) ≤ 1 := (inv_mul_le_iff₀ hnorm).mpr (by linarith)
        have h2 : w.re + 1 ≤ 1 := by linarith
        nlinarith
    have hre1 : (radialLeftStep s w).re = 1 := by simpa using congrArg Complex.re h
    linarith

private theorem radialRightStep_mem_symPunctured {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {w : ℂ}
    (hw : w ≠ 1) (hwre : 0 ≤ w.re) : radialRightStep s w ≠ -1 ∧ radialRightStep s w ≠ 1 := by
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hnorm : 0 < ‖w - 1‖ := norm_pos_iff.mpr hsub
  have hcoeff : 0 < (1 - s) * ‖w - 1‖⁻¹ + s := by
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · simp
    · positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre : 0 ≤ (radialRightStep s w).re := by
      dsimp only [radialRightStep]
      rw [Complex.add_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
      rcases le_or_gt 0 (w.re - 1) with hge | hlt
      · have hnonneg : 0 ≤ ((1 - s) * ‖w - 1‖⁻¹ + s) * (w.re - 1) :=
          mul_nonneg hcoeff.le hge
        linarith
      · have hle_norm : 1 - w.re ≤ ‖w - 1‖ := by
          have habs := Complex.abs_re_le_norm (w - 1)
          rw [Complex.sub_re, Complex.one_re, abs_of_neg hlt] at habs
          linarith
        have h1 : (‖w - 1‖⁻¹) * (1 - w.re) ≤ 1 := (inv_mul_le_iff₀ hnorm).mpr (by linarith)
        have h2 : 1 - w.re ≤ 1 := by linarith
        nlinarith
    have hre1 : (radialRightStep s w).re = -1 := by simpa using congrArg Complex.re h
    linarith
  · have hsmul : ((1 - s) * ‖w - 1‖⁻¹ + s) • (w - 1) = 0 := by
      dsimp only [radialRightStep] at h
      linear_combination h
    exact hsub ((smul_eq_zero.mp hsmul).resolve_left hcoeff.ne')

private theorem homotopic_figureEight_right_inv :
    (figureEightIncl.comp symPuncturedToFigureEight).Homotopic
      (ContinuousMap.id SymPuncturedPlane) := by
  let pinMap : C(SymPuncturedPlane, SymPuncturedPlane) :=
    ⟨fun z ↦ ⟨pinchIm 1 z.val, pinchIm_ne_neg_one z.property.1, pinchIm_ne_one z.property.2⟩,
      Continuous.subtype_mk
        (continuous_pinchIm.comp
          ((continuous_const (y := (1 : ℝ))).prodMk continuous_subtypeVal))
        fun z ↦ ⟨pinchIm_ne_neg_one z.property.1, pinchIm_ne_one z.property.2⟩⟩
  have hpin : pinMap.Homotopic (ContinuousMap.id SymPuncturedPlane) :=
    ⟨{ toFun := fun p ↦
        ⟨pinchIm (1 - (p.1 : ℝ)) p.2.val,
          pinchIm_ne_neg_one p.2.property.1, pinchIm_ne_one p.2.property.2⟩
       continuous_toFun :=
        Continuous.subtype_mk
          (continuous_pinchIm.comp
            (((continuous_const (y := (1 : ℝ))).sub
              (continuous_subtypeVal.comp continuous_fst)).prodMk
              (continuous_subtypeVal.comp continuous_snd)))
          fun p ↦ ⟨pinchIm_ne_neg_one p.2.property.1, pinchIm_ne_one p.2.property.2⟩
       map_zero_left := fun z ↦ Subtype.ext (by simp [pinMap])
       map_one_left := fun z ↦ Subtype.ext (by simp [pinchIm_zero]) }⟩
  have hrad : (figureEightIncl.comp symPuncturedToFigureEight).Homotopic pinMap := by
    let Gval : I × SymPuncturedPlane → ℂ := fun p ↦
      if (p.2.val : ℂ).re ≤ 0 then
        radialLeftStep (p.1 : ℝ) (pinchIm 1 p.2.val)
      else
        radialRightStep (p.1 : ℝ) (pinchIm 1 p.2.val)
    have hGmem (p : I × SymPuncturedPlane) : Gval p ≠ -1 ∧ Gval p ≠ 1 := by
      dsimp only [Gval]
      split_ifs with hre
      · exact radialLeftStep_mem_symPunctured p.1.property.1 p.1.property.2
          (pinchIm_ne_neg_one p.2.property.1) (by simpa [pinchIm_re] using hre)
      · exact radialRightStep_mem_symPunctured p.1.property.1 p.1.property.2
          (pinchIm_ne_one p.2.property.2) (by rw [pinchIm_re]; linarith)
    have hcont : Continuous Gval := by
      have hp : Continuous (fun p : I × SymPuncturedPlane ↦ pinchIm 1 p.2.val) :=
        continuous_pinchIm.comp
          ((continuous_const (y := (1 : ℝ))).prodMk (continuous_subtypeVal.comp continuous_snd))
      have hs : Continuous (fun p : I × SymPuncturedPlane ↦ (p.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have hleft : Continuous (fun p : I × SymPuncturedPlane ↦
          radialLeftStep (p.1 : ℝ) (pinchIm 1 p.2.val)) := by
        have hadd : Continuous (fun p : I × SymPuncturedPlane ↦ pinchIm 1 p.2.val + (1 : ℂ)) :=
          hp.add (continuous_const (y := (1 : ℂ)))
        have hinv := hadd.norm.inv₀ fun p ↦
          norm_ne_zero_iff.mpr fun h ↦ pinchIm_ne_neg_one p.2.property.1 (by linear_combination h)
        exact (continuous_const (y := (-1 : ℂ))).add
          (((((continuous_const (y := (1 : ℝ))).sub hs).mul hinv).add hs).smul hadd)
      have hright : Continuous (fun p : I × SymPuncturedPlane ↦
          radialRightStep (p.1 : ℝ) (pinchIm 1 p.2.val)) := by
        have hsub : Continuous (fun p : I × SymPuncturedPlane ↦ pinchIm 1 p.2.val - (1 : ℂ)) :=
          hp.sub (continuous_const (y := (1 : ℂ)))
        have hinv := hsub.norm.inv₀ fun p ↦
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr (pinchIm_ne_one p.2.property.2))
        exact (continuous_const (y := (1 : ℂ))).add
          (((((continuous_const (y := (1 : ℝ))).sub hs).mul hinv).add hs).smul hsub)
      refine Continuous.if_le hleft hright
        (Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_snd))
        (continuous_const (y := (0 : ℝ))) (fun p hp0 ↦ ?_)
      rw [pinchIm_of_re_zero 1 p.2.val hp0 (Or.inl rfl)]
      simp [radialLeftStep, radialRightStep]
    refine ⟨{
      toFun := fun p ↦ ⟨Gval p, hGmem p⟩
      continuous_toFun := Continuous.subtype_mk hcont hGmem
      map_zero_left := fun z ↦ by
        apply Subtype.ext
        change Gval (0, z) = symPuncturedRetractVal 1 z
        dsimp only [Gval, Set.Icc.coe_zero, symPuncturedRetractVal]
        split_ifs
        · simp [radialLeftStep, leftCircleProj]
        · simp [radialRightStep, rightCircleProj]
      map_one_left := fun z ↦ by
        apply Subtype.ext
        change Gval (1, z) = pinchIm 1 z.val
        dsimp only [Gval, Set.Icc.coe_one]
        split_ifs
        · simp [radialLeftStep]
        · simp [radialRightStep] }⟩
  exact hrad.trans hpin

private def figureEightHomotopyEquivSymPuncturedPlane :
    ContinuousMap.HomotopyEquiv figureEightSet SymPuncturedPlane where
  toFun := figureEightIncl
  invFun := symPuncturedToFigureEight
  left_inv := homotopic_figureEight_left_inv
  right_inv := homotopic_figureEight_right_inv

/-- The centered rank-one toric arrangement in `(Fin 1 → ℂ)ˣ` with
`matrix = Matrix.of (fun _ _ ↦ 1)` and `param = 1`, whose complement is `ℂˣ \ {1}`. -/
def puncturedOneTorusArrangement : ToricArrangement 1 1 :=
  centered (Matrix.of fun _ _ ↦ 1)

/-- Explicit unfolding of `ToricArrangement.puncturedOneTorusArrangement`. -/
theorem puncturedOneTorusArrangement_def :
    puncturedOneTorusArrangement = centered (Matrix.of fun _ _ ↦ 1) := rfl

@[simp]
theorem puncturedOneTorusArrangement_matrix :
    puncturedOneTorusArrangement.matrix = Matrix.of fun _ _ ↦ 1 := rfl

@[simp]
theorem puncturedOneTorusArrangement_param :
    puncturedOneTorusArrangement.param = 1 := rfl

private def puncturedOneTorusHomeomorphSymPunctured :
    puncturedOneTorusArrangement.complement ≃ₜ SymPuncturedPlane where
  toFun z := ⟨2 * (z.val : Fin 1 → ℂ) 0 - 1, by
    have hz0 : (z.val : Fin 1 → ℂ) 0 ≠ 0 := (MulEquiv.piUnits z.val 0).ne_zero
    have hz1 : (z.val : Fin 1 → ℂ) 0 ≠ 1 := by
      have hm := (mem_complement_iff.mp z.property) 0
      intro h1
      apply hm
      apply Units.ext
      rw [coe_evalCharacter, Fin.prod_univ_one]
      simp [h1]
    exact ⟨fun h ↦ hz0 (by linear_combination h / 2),
      fun h ↦ hz1 (by linear_combination h / 2)⟩⟩
  invFun w :=
    let c : ℂ := (w.val + 1) / 2
    have hc0 : c ≠ 0 := fun h ↦ w.property.1 (by dsimp [c] at h; linear_combination 2 * h)
    let u : (Fin 1 → ℂ)ˣ := MulEquiv.piUnits.symm fun _ ↦ Units.mk0 c hc0
    ⟨u, by
      rw [mem_complement_iff]
      intro i
      fin_cases i
      intro heval
      have hc1 : c = 1 := by
        have hval := congrArg Units.val heval
        rw [coe_evalCharacter, Fin.prod_univ_one] at hval
        simpa [u] using hval
      exact w.property.2 (by dsimp [c] at hc1; linear_combination 2 * hc1)⟩
  left_inv z := by
    apply Subtype.ext
    apply Units.ext
    ext j
    fin_cases j
    change ((2 * (z.val : Fin 1 → ℂ) 0 - 1) + 1) / 2 = (z.val : Fin 1 → ℂ) 0
    ring
  right_inv w := by
    apply Subtype.ext
    change 2 * ((w.val + 1) / 2) - 1 = w.val
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const (y := (2 : ℂ))).mul ((continuous_apply 0).comp
      (Units.continuous_val.comp continuous_subtypeVal))).sub (continuous_const (y := (1 : ℂ)))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr ?_
    exact continuous_pi fun _ ↦
      (continuous_subtypeVal.add (continuous_const (y := (1 : ℂ)))).div_const 2

/-- The complement of the centered punctured one-torus `puncturedOneTorusArrangement` (`ℂˣ \ {1}`)
is homotopy equivalent to `S¹ ∨ S¹` and is a minimal topological space (proved unconditionally in
standard Lean axioms). -/
theorem isMinimalCWSpace_complement_puncturedOneTorusArrangement :
    IsMinimalCWSpace puncturedOneTorusArrangement.complement := by
  have hW : IsMinimalCWSpace (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) :=
    isMinimalCWComplex_wedgeCircles_two.isMinimalCWSpace_univ
  have heq : ContinuousMap.HomotopyEquiv
      (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle))
      puncturedOneTorusArrangement.complement :=
    (wedgeCirclesHomeomorphFigureEight.toHomotopyEquiv.trans
      figureEightHomotopyEquivSymPuncturedPlane).trans
      puncturedOneTorusHomeomorphSymPunctured.symm.toHomotopyEquiv
  exact PaperLib.ContinuousMap.HomotopyEquiv.isMinimalCWSpace heq hW

/-! #### (4) Non-Complexified Rank-One Arrangement Disjoint from `(S¹)^1` -/

/-- The non-complexified rank-one toric arrangement in `(Fin 1 → ℂ)ˣ` defined by `z₁ = 2`. -/
def scaledOneTorusArrangement : ToricArrangement 1 1 where
  matrix := Matrix.of fun _ _ ↦ 1
  param := fun _ ↦ Units.mk0 2 two_ne_zero

/-- Explicit unfolding of `ToricArrangement.scaledOneTorusArrangement`. -/
theorem scaledOneTorusArrangement_def :
    scaledOneTorusArrangement =
      { matrix := Matrix.of fun _ _ ↦ 1
        param := fun _ ↦ Units.mk0 2 two_ne_zero } := rfl

@[simp]
theorem scaledOneTorusArrangement_matrix :
    scaledOneTorusArrangement.matrix = Matrix.of fun _ _ ↦ 1 := rfl

@[simp]
theorem scaledOneTorusArrangement_param (i : Fin 1) :
    scaledOneTorusArrangement.param i = Units.mk0 2 two_ne_zero := rfl

/-- `scaledOneTorusArrangement` is not complexified because `‖(2 : ℂ)‖ = 2 ≠ 1`. -/
theorem not_isComplexified_scaledOneTorusArrangement :
    ¬ scaledOneTorusArrangement.IsComplexified := by
  rw [isComplexified_iff]
  intro h
  have h0 := h 0
  simp at h0

/-- Unlike complexified arrangements, the subtorus `z₁ = 2` of `scaledOneTorusArrangement` is
disjoint from the compact real torus `{z : (Fin 1 → ℂ)ˣ | ∀ j, ‖(z : Fin 1 → ℂ) j‖ = 1}`. -/
theorem disjoint_subtorus_scaledOneTorusArrangement_unitTorus :
    Disjoint (scaledOneTorusArrangement.subtorus 0)
      {z : (Fin 1 → ℂ)ˣ | ∀ j : Fin 1, ‖(z : Fin 1 → ℂ) j‖ = 1} := by
  rw [Set.disjoint_left]
  intro z hz hunit
  rw [mem_subtorus_iff_val, Fin.prod_univ_one] at hz
  simp only [scaledOneTorusArrangement_matrix, Matrix.of_apply, zpow_one,
    scaledOneTorusArrangement_param, Units.val_mk0] at hz
  have hnorm := hunit 0
  rw [hz] at hnorm
  norm_num at hnorm

private theorem coe_twoScaleUnit_apply (j : Fin 1) :
    ((MulEquiv.piUnits.symm fun _ : Fin 1 ↦ Units.mk0 (2 : ℂ) two_ne_zero : (Fin 1 → ℂ)ˣ) :
      Fin 1 → ℂ) j = 2 := by
  change ((MulEquiv.piUnits
    (MulEquiv.piUnits.symm fun _ : Fin 1 ↦ Units.mk0 (2 : ℂ) two_ne_zero) j : ℂˣ) : ℂ) = 2
  simp

/-- Global `C^r` diffeomorphism over `𝕜` (including both smooth `𝕜 = ℝ, r = ∞` and biholomorphic
`𝕜 = ℂ, r = ω` specializations) from `scaledOneTorusArrangement.complement` onto the centered
complement `puncturedOneTorusArrangement.complement`. -/
def scaledOneTorusComplementDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) :
    scaledOneTorusArrangement.complement ≃ₘ^r⟮𝓘(𝕜, Fin 1 → ℂ), 𝓘(𝕜, Fin 1 → ℂ)⟯
      puncturedOneTorusArrangement.complement where
  toFun z := ⟨z.val * (MulEquiv.piUnits.symm fun _ ↦ Units.mk0 (2 : ℂ) two_ne_zero)⁻¹, by
    rw [mem_complement_iff]
    intro i
    obtain rfl : i = 0 := Fin.eq_zero i
    intro h
    apply (mem_complement_iff.mp z.property) 0
    apply Units.ext
    have hv := congrArg Units.val h
    rw [evalCharacter_mul, Units.val_mul, coe_evalCharacter, coe_evalCharacter, Fin.prod_univ_one,
      Fin.prod_univ_one] at hv
    rw [coe_evalCharacter, Fin.prod_univ_one]
    simp only [scaledOneTorusArrangement_matrix, puncturedOneTorusArrangement_matrix,
      Matrix.of_apply, zpow_one, Units.val_inv_eq_inv_val, Pi.inv_apply, coe_twoScaleUnit_apply,
      scaledOneTorusArrangement_param, puncturedOneTorusArrangement_param, Pi.one_apply,
      Units.val_one, Units.val_mk0] at hv ⊢
    linear_combination 2 * hv⟩
  invFun w := ⟨w.val * MulEquiv.piUnits.symm fun _ ↦ Units.mk0 (2 : ℂ) two_ne_zero, by
    rw [mem_complement_iff]
    intro i
    obtain rfl : i = 0 := Fin.eq_zero i
    intro h
    apply (mem_complement_iff.mp w.property) 0
    apply Units.ext
    have hv := congrArg Units.val h
    rw [evalCharacter_mul, Units.val_mul, coe_evalCharacter, coe_evalCharacter, Fin.prod_univ_one,
      Fin.prod_univ_one] at hv
    rw [coe_evalCharacter, Fin.prod_univ_one]
    simp only [scaledOneTorusArrangement_matrix, puncturedOneTorusArrangement_matrix,
      Matrix.of_apply, zpow_one, coe_twoScaleUnit_apply, scaledOneTorusArrangement_param,
      puncturedOneTorusArrangement_param, Pi.one_apply, Units.val_one, Units.val_mk0] at hv ⊢
    linear_combination hv / 2⟩
  left_inv z := Subtype.ext (inv_mul_cancel_right z.val _)
  right_inv w := Subtype.ext (mul_inv_cancel_right w.val _)
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff puncturedOneTorusArrangement.complement _).mp
      ((contMDiff_subtypeVal (U := scaledOneTorusArrangement.complement)).mul contMDiff_const)
  contMDiff_invFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff scaledOneTorusArrangement.complement _).mp
      ((contMDiff_subtypeVal (U := puncturedOneTorusArrangement.complement)).mul contMDiff_const)

/-- Despite failing `IsComplexified`, `scaledOneTorusArrangement.complement` is a minimal
topological space (proved unconditionally under standard Lean axioms). -/
theorem isMinimalCWSpace_complement_scaledOneTorusArrangement :
    IsMinimalCWSpace scaledOneTorusArrangement.complement :=
  PaperLib.Diffeomorph.isMinimalCWSpace (scaledOneTorusComplementDiffeomorph ℝ ∞).symm
    isMinimalCWSpace_complement_puncturedOneTorusArrangement

/-! #### (5) Non-Maximal Rank Arrangement (`m = 2, n = 1`) Refuting Centerability -/

/-- The toric arrangement of `m = 2` parallel subtori `z₁ = 1` and `z₁ = 2` in `(Fin 1 → ℂ)ˣ`,
whose `2 × 1` exponent matrix has rank `1 < 2`. -/
def parallelOneTorusArrangement : ToricArrangement 2 1 where
  matrix := Matrix.of fun _ _ ↦ 1
  param := ![1, Units.mk0 2 two_ne_zero]

/-- Explicit unfolding of `ToricArrangement.parallelOneTorusArrangement`. -/
theorem parallelOneTorusArrangement_def :
    parallelOneTorusArrangement =
      { matrix := Matrix.of fun _ _ ↦ 1
        param := ![1, Units.mk0 2 two_ne_zero] } := rfl

@[simp]
theorem parallelOneTorusArrangement_matrix :
    parallelOneTorusArrangement.matrix = Matrix.of fun _ _ ↦ 1 := rfl

@[simp]
theorem parallelOneTorusArrangement_param_zero :
    parallelOneTorusArrangement.param 0 = 1 := rfl

@[simp]
theorem parallelOneTorusArrangement_param_one :
    parallelOneTorusArrangement.param 1 = Units.mk0 2 two_ne_zero := rfl

/-- The `2 × 1` exponent matrix of `parallelOneTorusArrangement` has rank `1` (`< 2`). -/
theorem rank_matrix_parallelOneTorusArrangement :
    parallelOneTorusArrangement.matrix.rank = 1 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width parallelOneTorusArrangement.matrix
  · have hli : LinearIndependent ℤ parallelOneTorusArrangement.matrix.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      fin_cases j
      simpa using congrFun hg 0
    rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hli, Fintype.card_fin]

/-- `parallelOneTorusArrangement` is not complexified (`‖(2 : ℂ)‖ = 2 ≠ 1`). -/
theorem not_isComplexified_parallelOneTorusArrangement :
    ¬ parallelOneTorusArrangement.IsComplexified := by
  rw [isComplexified_iff]
  intro h
  have h1 := h 1
  simp at h1

/-- The two subtori `H_0 = {1}` and `H_1 = {2}` of `parallelOneTorusArrangement` have empty
intersection. -/
theorem subtorus_inter_parallelOneTorusArrangement :
    parallelOneTorusArrangement.subtorus 0 ∩ parallelOneTorusArrangement.subtorus 1 = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_subtorus_iff, mem_empty_iff_false, iff_false, not_and]
  intro hz0 hz1
  have hrow : parallelOneTorusArrangement.matrix 1 = parallelOneTorusArrangement.matrix 0 := rfl
  rw [hrow, hz0] at hz1
  have hval := congrArg Units.val hz1
  norm_num at hval

/-- **Sharpness of the maximal-rank hypothesis for subtorus centering**: for
`parallelOneTorusArrangement` (`m = 2, n = 1, rank = 1 < m`), there does not exist any centered
arrangement `B : ToricArrangement 2 1` and bijection `F : (Fin 1 → ℂ)ˣ ≃ (Fin 1 → ℂ)ˣ` (in
particular, no composition of coordinate permutations, unimodular monomial maps, and torus
translations) carrying each `parallelOneTorusArrangement.subtorus i` onto `B.subtorus i`. -/
theorem not_exists_isCentered_subtorus_equiv_parallelOneTorusArrangement :
    ¬ ∃ (B : ToricArrangement 2 1) (F : (Fin 1 → ℂ)ˣ ≃ (Fin 1 → ℂ)ˣ),
      B.IsCentered ∧ ∀ i : Fin 2, F '' parallelOneTorusArrangement.subtorus i = B.subtorus i := by
  rintro ⟨B, F, hB, hF⟩
  have hmem0 : (1 : (Fin 1 → ℂ)ˣ) ∈ F '' parallelOneTorusArrangement.subtorus 0 := by
    rw [hF 0]
    exact one_mem_subtorus_of_isCentered hB 0
  have hmem1 : (1 : (Fin 1 → ℂ)ˣ) ∈ F '' parallelOneTorusArrangement.subtorus 1 := by
    rw [hF 1]
    exact one_mem_subtorus_of_isCentered hB 1
  obtain ⟨z₀, hz₀, hFz₀⟩ := hmem0
  obtain ⟨z₁, hz₁, hFz₁⟩ := hmem1
  have heq : z₀ = z₁ := F.injective (hFz₀.trans hFz₁.symm)
  subst heq
  have hinter : z₀ ∈ parallelOneTorusArrangement.subtorus 0 ∩
      parallelOneTorusArrangement.subtorus 1 := ⟨hz₀, hz₁⟩
  rw [subtorus_inter_parallelOneTorusArrangement] at hinter
  exact hinter

end ToricArrangement

end
