/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Contractible

import PaperLib.Geometry.Lorentzian.ProductSpacetime
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

/-!
# Contractible Manifolds and Stabilization by the Real Line

This module develops foundations under standard Lean axioms for contractible smooth manifolds and
Euclidean product stabilization $M \times \mathbb{R} \cong_{\mathrm{diff}} \mathbb{R}^{n+1}$:

1. **Contractibility transfer and product retractions**:
   contractibility passes to a factor of a product whenever the complementary factor is nonempty
   (`PaperLib.Topology.Manifold.contractibleSpace_left_of_prod`,
   `PaperLib.Topology.Manifold.contractibleSpace_right_of_prod`), and hence any space `M` whose
   product `M × ℝ` is homeomorphic or homotopy equivalent to a contractible space is itself
   contractible (`PaperLib.Topology.Manifold.contractibleSpace_of_homeomorph_prod_real`).
2. **Euclidean stabilization (`PaperLib.Topology.Manifold.StabilizesToEuclidean`)**:
   a smooth `n`-manifold `M` stabilizes to Euclidean space if `M × ℝ` is smoothly diffeomorphic to
   `ℝⁿ⁺¹`. We establish its defining characterization, Euclidean model instances, diffeomorphism
   invariance, and the necessity of contractibility
   (`PaperLib.Topology.Manifold.StabilizesToEuclidean.contractibleSpace`) together with concrete
   `[Nontrivial]` negative witnesses (`Circle` and all unit spheres `Sⁿ`).
3. **Non-compactness of positive-dimensional contractible manifolds**:
   no contractible Hausdorff topological `n`-manifold with `0 < n` is compact
   (`PaperLib.Topology.Manifold.not_compactSpace_of_contractibleSpace_manifold`), proved via the
   top singular homology isomorphism `Hₙ(M; ℤ) ≅ ℤ` for compact simply connected manifolds.
4. **Unconditional low-dimensional classification and stabilization (`n = 0` and `n = 1`)**:
   - `n = 0`: every nonempty connected Hausdorff smooth `0`-manifold is diffeomorphic to
     `EuclideanSpace ℝ (Fin 0)`
     (`PaperLib.Topology.Manifold.diffeomorphEuclideanSpaceZeroOfConnected`), yielding
     `PaperLib.Topology.Manifold.contractibleManifoldStabilization_zero`. We also record the
     concrete witness `PaperLib.Topology.Manifold.nonempty_contractible_zero_manifold` showing
     that `ℝ⁰` is a contractible `0`-manifold not homeomorphic to `ℝ¹` or `ℝ²`.
   - `n = 1`: every connected noncompact Hausdorff second-countable smooth `1`-manifold is smoothly
     diffeomorphic to `EuclideanSpace ℝ (Fin 1)`
     (`PaperLib.Topology.Manifold.diffeomorph_euclideanSpace_one_of_connected_noncompact`), proved
     via a Nomizu--Ozeki complete smooth Riemannian metric
     (`TauCeti.Manifold.exists_complete_contMDiffRiemannianMetric`) and a unit-speed all-time
     maximal geodesic; this yields
     `PaperLib.Topology.Manifold.contractibleManifoldStabilization_one`.

## Main declarations

- `PaperLib.Topology.Manifold.contractibleSpace_of_retract`,
  `PaperLib.Topology.Manifold.contractibleSpace_left_of_prod`,
  `PaperLib.Topology.Manifold.contractibleSpace_right_of_prod`,
  `PaperLib.Topology.Manifold.contractibleSpace_of_homotopyEquiv_prod`,
  `PaperLib.Topology.Manifold.contractibleSpace_of_homeomorph_prod_real`:
  retraction and product-factor inheritance of contractibility.
- `PaperLib.Topology.Manifold.euclideanProdRealCLE`,
  `PaperLib.Topology.Manifold.euclideanProdRealCLE_apply`,
  `PaperLib.Topology.Manifold.euclideanProdRealDiffeomorph`,
  `PaperLib.Topology.Manifold.coe_euclideanProdRealDiffeomorph`,
  `PaperLib.Topology.Manifold.coe_euclideanProdRealDiffeomorph_symm`,
  `PaperLib.Topology.Manifold.euclideanProdRealDiffeomorph_apply`,
  `PaperLib.Topology.Manifold.StabilizesToEuclidean`,
  `PaperLib.Topology.Manifold.stabilizesToEuclidean_def`,
  `PaperLib.Topology.Manifold.stabilizesToEuclidean_iff`,
  `PaperLib.Topology.Manifold.stabilizesToEuclidean_euclideanSpace`,
  `PaperLib.Topology.Manifold.StabilizesToEuclidean.of_diffeomorph`,
  `PaperLib.Topology.Manifold.StabilizesToEuclidean.diffeomorph_iff`,
  `PaperLib.Topology.Manifold.StabilizesToEuclidean.contractibleSpace`:
  Euclidean stabilization predicate and API.
- `PaperLib.Topology.Manifold.not_stabilizesToEuclidean_circle`,
  `PaperLib.Topology.Manifold.not_stabilizesToEuclidean_sphere`:
  `[Nontrivial]` negative non-vacuity witnesses.
- `PaperLib.Topology.Manifold.not_compactSpace_of_contractibleSpace_manifold`: non-compactness of
  positive-dimensional contractible manifolds.
- `PaperLib.Topology.Manifold.ContractibleManifoldStabilization`,
  `PaperLib.Topology.Manifold.contractibleManifoldStabilization_iff`:
  the general stabilization property in dimension `n`.
- `PaperLib.Topology.Manifold.diffeomorphEuclideanSpaceZeroOfConnected`,
  `PaperLib.Topology.Manifold.diffeomorphEuclideanSpaceZeroOfConnected_apply`,
  `PaperLib.Topology.Manifold.contractibleManifoldStabilization_zero`,
  `PaperLib.Topology.Manifold.nonempty_contractible_zero_manifold`:
  unconditional `n = 0` classification and stabilization.
- `PaperLib.Topology.Manifold.exists_surjective_localDiffeomorph_periodic_of_connected_one`,
  `PaperLib.Topology.Manifold.diffeomorph_real_of_connected_noncompact_one`,
  `PaperLib.Topology.Manifold.diffeomorph_euclideanSpace_one_of_connected_noncompact`,
  `PaperLib.Topology.Manifold.contractibleManifoldStabilization_one`: universal unit-speed
  geodesic cover and unconditional `n = 1` classification and stabilization.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics **33**, Springer,
  New York, 1976, `doi:10.1007/978-1-4684-9449-5`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, `ISBN:0-521-79540-0`.
* J. H. C. Whitehead, *A certain open manifold whose group is unity*, The Quarterly Journal of
  Mathematics (1935), `doi:10.1093/qmath/os-6.1.268`.
* D. R. McMillan, *Cartesian products of contractible open manifolds*, Bulletin of the American
  Mathematical Society (1961), `doi:10.1090/s0002-9904-1961-10662-9`.
* K. Nomizu and H. Ozeki, *The Existence of Complete Riemannian Metrics*, Proceedings of the
  American Mathematical Society (1961), `doi:10.1090/s0002-9939-1961-0133785-8`.
* J. Stallings, *The Piecewise-Linear Structure of Euclidean Space*, Mathematical Proceedings of
  the Cambridge Philosophical Society (1962), `doi:10.1017/s0305004100036756`.

## Tags

contractible manifold, Euclidean stabilization, smooth 1-manifold, Nomizu--Ozeki metric,
Hopf--Rinow theorem
-/

public section

open Bundle CategoryTheory Filter Manifold MeasureTheory Metric Module Set Topology TauCeti
open scoped ContDiff ContinuousMap Manifold NNReal

universe u v

namespace PaperLib.Topology.Manifold

/-! ### 1. Contractibility Transfer and Product Retractions -/

section ContractibilityTransfer

variable {X Y M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace M] [TopologicalSpace N]

/-- **Retracts of contractible spaces are contractible.** If `r : Y → X` and `i : X → Y` are
continuous maps with `r ∘ i = id` and `Y` is contractible, then `X` is contractible. -/
theorem contractibleSpace_of_retract [ContractibleSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (hri : r.comp i = ContinuousMap.id X) :
    ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨y₀, hy₀⟩ := id_nullhomotopic Y
  refine ⟨r y₀, ?_⟩
  have h1 : (r.comp ((ContinuousMap.id Y).comp i)).Homotopic
      (r.comp ((ContinuousMap.const Y y₀).comp i)) :=
    (ContinuousMap.Homotopic.refl r).comp (hy₀.comp (ContinuousMap.Homotopic.refl i))
  have hL : r.comp ((ContinuousMap.id Y).comp i) = ContinuousMap.id X := by
    rw [ContinuousMap.id_comp, hri]
  have hR : r.comp ((ContinuousMap.const Y y₀).comp i) = ContinuousMap.const X (r y₀) := by
    ext x
    rfl
  rwa [hL, hR] at h1

/-- If a product `M × N` is contractible and `N` is nonempty, then the left factor `M` is
contractible (as a retract via `x ↦ (x, n₀)` and `Prod.fst`). -/
theorem contractibleSpace_left_of_prod [ContractibleSpace (M × N)] [Nonempty N] :
    ContractibleSpace M := by
  obtain ⟨n₀⟩ := ‹Nonempty N›
  exact contractibleSpace_of_retract
    (ContinuousMap.prodMk (ContinuousMap.id M) (ContinuousMap.const M n₀))
    ContinuousMap.fst
    (by ext x; rfl)

/-- If a product `M × N` is contractible and `M` is nonempty, then the right factor `N` is
contractible (as a retract via `y ↦ (m₀, y)` and `Prod.snd`). -/
theorem contractibleSpace_right_of_prod [ContractibleSpace (M × N)] [Nonempty M] :
    ContractibleSpace N := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  exact contractibleSpace_of_retract
    (ContinuousMap.prodMk (ContinuousMap.const N m₀) (ContinuousMap.id N))
    ContinuousMap.snd
    (by ext y; rfl)

/-- If a contractible space `X` is homotopy equivalent to `M × N` with `Nonempty N`, then `M` is
contractible. -/
theorem contractibleSpace_of_homotopyEquiv_prod [ContractibleSpace X] [Nonempty N]
    (e : X ≃ₕ M × N) : ContractibleSpace M := by
  have : ContractibleSpace (M × N) := e.symm.contractibleSpace
  exact contractibleSpace_left_of_prod (M := M) (N := N)

/-- If a contractible space `X` is homeomorphic to `M × ℝ`, then `M` is contractible. -/
theorem contractibleSpace_of_homeomorph_prod_real [ContractibleSpace X]
    (e : X ≃ₜ M × ℝ) : ContractibleSpace M :=
  contractibleSpace_of_homotopyEquiv_prod e.toHomotopyEquiv

end ContractibilityTransfer

/-! ### 2. Euclidean Product Stabilization -/

section Stabilization

/-- The canonical continuous linear equivalence identifying `ℝⁿ × ℝ` with `ℝⁿ⁺¹`. -/
noncomputable def euclideanProdRealCLE (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv)).trans
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := 1)).symm.toContinuousLinearEquiv

/-- Pointwise evaluation of `euclideanProdRealCLE` via `Fin.snoc`. -/
theorem euclideanProdRealCLE_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    euclideanProdRealCLE n p =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc p.1 p.2) := by
  ext i
  cases i using Fin.lastCases <;>
    simp [euclideanProdRealCLE, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- The canonical smooth diffeomorphism `(ℝⁿ × ℝ) ≃ₘ^∞ ℝⁿ⁺¹`. -/
noncomputable def euclideanProdRealDiffeomorph (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯
      EuclideanSpace ℝ (Fin (n + 1)) where
  toEquiv := (euclideanProdRealCLE n).toEquiv
  contMDiff_toFun := by
    rw [show (𝓡 n).prod 𝓘(ℝ, ℝ) = 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) from
        (modelWithCornersSelf_prod (𝕜 := ℝ)).symm,
      chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (euclideanProdRealCLE n).contDiff
  contMDiff_invFun := by
    rw [show (𝓡 n).prod 𝓘(ℝ, ℝ) = 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) from
        (modelWithCornersSelf_prod (𝕜 := ℝ)).symm,
      chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (euclideanProdRealCLE n).symm.contDiff

@[simp, grind =]
theorem coe_euclideanProdRealDiffeomorph (n : ℕ) :
    ⇑(euclideanProdRealDiffeomorph n) = ⇑(euclideanProdRealCLE n) := by
  rfl

@[simp, grind =]
theorem coe_euclideanProdRealDiffeomorph_symm (n : ℕ) :
    ⇑(euclideanProdRealDiffeomorph n).symm = ⇑(euclideanProdRealCLE n).symm := by
  rfl

/-- Pointwise evaluation of `euclideanProdRealDiffeomorph`. -/
theorem euclideanProdRealDiffeomorph_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    euclideanProdRealDiffeomorph n p = euclideanProdRealCLE n p := by
  rfl

/-- A smooth `n`-manifold `M` **stabilizes to Euclidean space** when `M × ℝ` is smoothly
diffeomorphic to `ℝⁿ⁺¹`. -/
def StabilizesToEuclidean (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ EuclideanSpace ℝ (Fin (n + 1)))

/-- Definitional unfolding of `PaperLib.Topology.Manifold.StabilizesToEuclidean`. -/
theorem stabilizesToEuclidean_def (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    StabilizesToEuclidean n M =
      Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ EuclideanSpace ℝ (Fin (n + 1))) := by
  rfl

/-- Characterization of Euclidean product stabilization `M × ℝ ≃ₘ^∞ ℝⁿ⁺¹`. -/
theorem stabilizesToEuclidean_iff {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    StabilizesToEuclidean n M ↔
      Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ EuclideanSpace ℝ (Fin (n + 1))) :=
  Iff.rfl

/-- Euclidean space `ℝⁿ` stabilizes to `ℝⁿ⁺¹`. -/
theorem stabilizesToEuclidean_euclideanSpace (n : ℕ) :
    StabilizesToEuclidean n (EuclideanSpace ℝ (Fin n)) :=
  ⟨euclideanProdRealDiffeomorph n⟩

/-- Stabilization to Euclidean space transfers along smooth diffeomorphisms. -/
theorem StabilizesToEuclidean.of_diffeomorph {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hM : StabilizesToEuclidean n M) (φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    StabilizesToEuclidean n N := by
  obtain ⟨ψ⟩ := hM
  exact ⟨(φ.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans ψ⟩

/-- Stabilization to Euclidean space is invariant under smooth diffeomorphism. -/
theorem StabilizesToEuclidean.diffeomorph_iff {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    StabilizesToEuclidean n M ↔ StabilizesToEuclidean n N :=
  ⟨fun h ↦ h.of_diffeomorph φ, fun h ↦ h.of_diffeomorph φ.symm⟩

/-- Every smooth manifold that stabilizes to Euclidean space is contractible. -/
theorem StabilizesToEuclidean.contractibleSpace {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (h : StabilizesToEuclidean n M) :
    ContractibleSpace M := by
  obtain ⟨φ⟩ := h
  exact contractibleSpace_of_homeomorph_prod_real φ.symm.toHomeomorph

/-- `[Nontrivial]` negative witness: the circle `S¹` does not stabilize to `ℝ²`. -/
theorem not_stabilizesToEuclidean_circle : ¬ StabilizesToEuclidean 1 Circle :=
  fun h ↦ Circle.not_contractibleSpace h.contractibleSpace

/-- `[Nontrivial]` negative witness: for every `n : ℕ`, the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹` does not
stabilize to `ℝⁿ⁺¹`. -/
theorem not_stabilizesToEuclidean_sphere (n : ℕ) :
    ¬ StabilizesToEuclidean n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  fun h ↦ not_contractibleSpace_sphere h.contractibleSpace

/-- **Contractible manifold stabilization in dimension `n`**: every contractible Hausdorff
second-countable smooth `n`-manifold `M` satisfies `M × ℝ ≃ₘ^∞ ℝⁿ⁺¹`. -/
def ContractibleManifoldStabilization (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [ContractibleSpace M],
    StabilizesToEuclidean n M

/-- Characterization of `PaperLib.Topology.Manifold.ContractibleManifoldStabilization`. -/
theorem contractibleManifoldStabilization_iff (n : ℕ) :
    ContractibleManifoldStabilization.{u} n ↔
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [ContractibleSpace M],
        StabilizesToEuclidean n M :=
  Iff.rfl

end Stabilization

/-! ### 3. Non-Compactness of Positive-Dimensional Contractible Manifolds -/

section NonCompactness

/-- **No contractible Hausdorff topological `n`-manifold with `0 < n` is compact.**
A compact contractible `n`-manifold is simply connected, so for `n = m + 1` its top singular
homology `Hₙ(M; ℤ)` is isomorphic to `ℤ` (`TauCeti.singularHomologyIsoOfSimplyConnectedSpace`),
contradicting the vanishing of positive-degree singular homology of contractible spaces. -/
theorem not_compactSpace_of_contractibleSpace_manifold {n : ℕ} (hn : 0 < n)
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ContractibleSpace M] :
    ¬ CompactSpace M := by
  intro hcomp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := M)
  let E := EuclideanSpace ℝ (ULift.{u} (Fin (m + 1)))
  let cE : ChartedSpace E M :=
    let _ : ChartedSpace E (EuclideanSpace ℝ (Fin (m + 1))) :=
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph.trans
        ((Homeomorph.piCongrLeft (Y := fun _ : ULift.{u} (Fin (m + 1)) ↦ ℝ) Equiv.ulift.symm).trans
          (EuclideanSpace.equiv (ULift.{u} (Fin (m + 1))) ℝ).symm.toHomeomorph)
        |>.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    ChartedSpace.comp E (EuclideanSpace ℝ (Fin (m + 1))) M
  let R : ModuleCat.{u} (ULift.{u} ℤ) := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)
  have hfin : finrank ℝ E = m + 1 := by
    simp [E]
  let e : (TopCat.toSSet.obj (TopCat.of M)).homology R (m + 1) ≅ R :=
    @singularHomologyIsoOfSimplyConnectedSpace (ULift.{u} ℤ) _ R M E _ _ _ _ _ cE hcomp _ m hfin x
  have hzero : Limits.IsZero ((TopCat.toSSet.obj (TopCat.of M)).homology R (m + 1)) :=
    isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of M) (Nat.succ_ne_zero m)
  have hR : Limits.IsZero R := hzero.of_iso e.symm
  have hsub : Subsingleton (ULift.{u} ℤ) := ModuleCat.isZero_iff_subsingleton.mp hR
  exact zero_ne_one (Subsingleton.elim (0 : ULift.{u} ℤ) 1)

end NonCompactness

/-! ### 4. Dimension Zero: Classification and Stabilization -/

section DimensionZero

/-- Every nonempty connected Hausdorff smooth `0`-manifold is smoothly diffeomorphic to
`EuclideanSpace ℝ (Fin 0)`. -/
noncomputable def diffeomorphEuclideanSpaceZeroOfConnected
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    M ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ EuclideanSpace ℝ (Fin 0) := by
  have hsub : Subsingleton M := by
    refine ⟨fun x y ↦ ?_⟩
    have hopen : IsOpen ({x} : Set M) := by
      let c := chartAt (EuclideanSpace ℝ (Fin 0)) x
      have heq : ({x} : Set M) = c.source := by
        ext z
        constructor
        · intro hz
          rw [mem_singleton_iff.mp hz]
          exact mem_chart_source _ x
        · intro hz
          exact c.injOn hz (mem_chart_source _ x) (Subsingleton.elim _ _)
      rw [heq]
      exact c.open_source
    have hclopen : IsClopen ({x} : Set M) := ⟨isClosed_singleton, hopen⟩
    have huniv : ({x} : Set M) = univ := hclopen.eq_univ (singleton_nonempty x)
    exact (mem_singleton_iff.mp (huniv ▸ mem_univ y)).symm
  let _ : Unique M := Classical.choice (nonempty_unique M)
  exact
    { toEquiv := Equiv.ofUnique M (EuclideanSpace ℝ (Fin 0))
      contMDiff_toFun := contMDiff_const
      contMDiff_invFun := contMDiff_const }

/-- Pointwise evaluation of `diffeomorphEuclideanSpaceZeroOfConnected`. -/
@[simp]
theorem diffeomorphEuclideanSpaceZeroOfConnected_apply
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] (x : M) :
    diffeomorphEuclideanSpaceZeroOfConnected x = 0 :=
  Subsingleton.elim _ _

/-- **Zero-dimensional stabilization**: every contractible Hausdorff smooth `0`-manifold
stabilizes to `ℝ¹`. -/
theorem contractibleManifoldStabilization_zero : ContractibleManifoldStabilization.{u} 0 := by
  intro M _ _ _ _ _ _
  exact (stabilizesToEuclidean_euclideanSpace 0).of_diffeomorph
    (diffeomorphEuclideanSpaceZeroOfConnected (M := M)).symm

/-- Concrete witness documenting the `n = 0` case: `ℝ⁰` is a contractible Hausdorff second-countable
smooth `0`-manifold (which is a single point, hence not homeomorphic to `ℝ¹` or `ℝ²`), and it
stabilizes to `ℝ¹`. -/
theorem nonempty_contractible_zero_manifold :
    ContractibleSpace (EuclideanSpace ℝ (Fin 0)) ∧
      StabilizesToEuclidean 0 (EuclideanSpace ℝ (Fin 0)) ∧
      IsEmpty (EuclideanSpace ℝ (Fin 0) ≃ₜ EuclideanSpace ℝ (Fin 1)) ∧
      IsEmpty (EuclideanSpace ℝ (Fin 0) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨inferInstance, stabilizesToEuclidean_euclideanSpace 0, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have h : Subsingleton (EuclideanSpace ℝ (Fin 1)) := e.symm.injective.subsingleton
    exact (zero_ne_one : (0 : ℝ) ≠ 1)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (Subsingleton.elim 0 (EuclideanSpace.single 0 1)))
  · have h : Subsingleton (EuclideanSpace ℝ (Fin 2)) := e.symm.injective.subsingleton
    exact (zero_ne_one : (0 : ℝ) ≠ 1)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (Subsingleton.elim 0 (EuclideanSpace.single 0 1)))

end DimensionZero

/-! ### 5. Dimension One: Classification and Stabilization of Noncompact 1-Manifolds -/

section DimensionOne

open TauCeti.Manifold

/-- In a `1`-dimensional real inner product space, every vector is a scalar multiple of any
nonzero vector. -/
private theorem exists_smul_eq_of_finrank_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : finrank ℝ V = 1)
    {u : V} (hu : u ≠ 0) (w : V) : ∃ c : ℝ, c • u = w := by
  have htop : Submodule.span ℝ {u} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hu, hdim]
  have hw : w ∈ Submodule.span ℝ {u} := htop ▸ Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hw

/-- In a `1`-dimensional real inner product space, two unit vectors are equal or opposite. -/
private theorem eq_or_eq_neg_of_finrank_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : finrank ℝ V = 1)
    {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : w = u ∨ w = -u := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hu0 w
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hw
  rcases eq_or_eq_neg_of_abs_eq hw with rfl | rfl
  · exact Or.inl (one_smul ℝ u)
  · exact Or.inr (neg_one_smul ℝ u)

/-- **Universal smooth unit-speed geodesic cover of a connected smooth `1`-manifold**: every
connected Hausdorff second-countable smooth `1`-manifold `M` admits a surjective smooth local
diffeomorphism `γ : ℝ → M` such that any self-intersection `γ t₁ = γ t₂` forces `γ` to be
`(t₂ - t₁)`-periodic. -/
theorem exists_surjective_localDiffeomorph_periodic_of_connected_one
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] :
    ∃ γ : ℝ → M, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ ∧ Function.Surjective γ ∧
      ∀ {t₁ t₂ : ℝ}, γ t₁ = γ t₂ → Function.Periodic γ (t₂ - t₁) := by
  obtain ⟨g, hproper, hcomplete⟩ :=
    exists_complete_contMDiffRiemannianMetric (I := 𝓡 1) (M := M)
  have _ : ConnectedSpace (WithMetric g) :=
    (WithMetric.homeomorph g).symm.surjective.connectedSpace
      (WithMetric.homeomorph g).symm.continuous
  have _ : LocallyCompactSpace (WithMetric g) := Manifold.locallyCompact_of_finiteDimensional (𝓡 1)
  let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric g)
  have _ : ProperSpace (WithMetric g) := hproper
  have _ : CompleteSpace (WithMetric g) := hcomplete
  obtain ⟨p⟩ := ‹ConnectedSpace (WithMetric g)›.toNonempty
  have hdim : ∀ x : WithMetric g, finrank ℝ (TangentSpace (𝓡 1) x) = 1 := fun _ ↦
    finrank_euclideanSpace_fin
  have hv_ex : ∃ v : TangentSpace (𝓡 1) p, ‖v‖ = 1 := by
    have hnt : Nontrivial (TangentSpace (𝓡 1) p) :=
      Module.nontrivial_of_finrank_eq_succ (R := ℝ) (n := 0) (hdim p)
    obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace (𝓡 1) p)
    exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw⟩
  obtain ⟨v, hv1⟩ := hv_ex
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv1]; norm_num)
  have hexp_all : expDomain (𝓡 1) (WithMetric g) p = univ :=
    ((tfae_expDomain_eq_univ (I := 𝓡 1) p).out 3 1).mp hcomplete
  have hgeod_all : ∀ q : WithMetric g, IsGeodesicallyCompleteAt (𝓡 1) (WithMetric g) q :=
    ((tfae_expDomain_eq_univ (I := 𝓡 1) p).out 3 4).mp hcomplete
  have hdom_all : ∀ (q : WithMetric g) (w : TangentSpace (𝓡 1) q),
      geodesicInterval (𝓡 1) (WithMetric g) q w = univ := by
    intro q w
    have hq_exp : expDomain (𝓡 1) (WithMetric g) q = univ :=
      expDomain_eq_univ_iff.mpr (hgeod_all q)
    refine eq_univ_of_forall fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · exact zero_mem_geodesicInterval_of_mem
        (mem_expDomain_iff.mp (eq_univ_iff_forall.mp hq_exp w))
    · have h1 : (1 : ℝ) ∈ geodesicInterval (𝓡 1) (WithMetric g) q (t • w) :=
        mem_expDomain_iff.mp (eq_univ_iff_forall.mp hq_exp (t • w))
      simpa only [mul_one] using (mem_geodesicInterval_smul_iff ht).mp h1
  let γ : ℝ → WithMetric g := maximalGeodesic (𝓡 1) (WithMetric g) p v
  have hdom : geodesicInterval (𝓡 1) (WithMetric g) p v = univ := hdom_all p v
  have hgeo_from : IsGeodesicCurveOnFrom (𝓡 1) γ univ p v :=
    hdom ▸ isGeodesicCurveOnFrom_maximalGeodesic p v
  have hgeo : IsGeodesicCurve (𝓡 1) γ := isGeodesicCurveOn_univ.mp hgeo_from.isGeodesicCurveOn
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := hgeo.contMDiff_infty
  have hγ_speed : ∀ t : ℝ, ‖curveVelocity (𝓡 1) γ t‖ = 1 := fun t ↦ by
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := 𝓡 1) (M := WithMetric g)
      (p := p) (v := v) (t := t) (hdom ▸ mem_univ t)
    rwa [hdom, curveVelocityWithin_univ, hv1] at h1
  have hγ_surj : Function.Surjective γ := by
    intro q
    obtain ⟨w, hwq, -⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp_all q
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (hdim p) hv0 w
    refine ⟨c, ?_⟩
    simpa [γ, riemannianExp_smul] using hwq
  have hγ_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := by
    intro t
    have hinj_d : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t) := by
      let L : ℝ →L[ℝ] TangentSpace (𝓡 1) (γ t) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t
      change Function.Injective L
      intro x y hxy
      have hsub : L (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      have hsmul : (x - y) • curveVelocity (𝓡 1) γ t = 0 := by
        have h1 : curveVelocity (𝓡 1) γ t = L (1 : ℝ) := curveVelocity_apply
        rw [h1, ← map_smul, smul_eq_mul, mul_one]
        exact hsub
      have hne0 : curveVelocity (𝓡 1) γ t ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hγ_speed t]; norm_num)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hne0)
    exact isLocalDiffeomorphAt_of_injective_mfderiv hγ_smooth.contMDiffOn isOpen_univ (mem_univ t)
      BoundarylessManifold.isInteriorPoint (by simp) hinj_d
      (by rw [finrank_self, finrank_euclideanSpace_fin])
  have hflow : ∀ τ s : ℝ,
      γ (τ + s) = maximalGeodesic (𝓡 1) (WithMetric g) (γ τ) (curveVelocity (𝓡 1) γ τ) s := by
    intro τ s
    have h := maximalGeodesic_add (I := 𝓡 1) (M := WithMetric g) (p := p) (v := v)
      (t := τ) (s := s) (hdom ▸ mem_univ τ) (hdom ▸ mem_univ (τ + s))
    rwa [hdom, curveVelocityWithin_univ] at h
  have hper_of_eq : ∀ {t₁ t₂ : ℝ}, γ t₁ = γ t₂ → Function.Periodic γ (t₂ - t₁) := by
    intro t₁ t₂ heq
    have hvel_eq_or_neg :
        ∀ (q₁ q₂ : WithMetric g) (hq : q₁ = q₂)
          (v₁ : TangentSpace (𝓡 1) q₁) (v₂ : TangentSpace (𝓡 1) q₂),
          ‖v₁‖ = 1 → ‖v₂‖ = 1 → v₂ = hq ▸ v₁ ∨ v₂ = -(hq ▸ v₁) := by
      rintro q₁ _ rfl v₁ v₂ hv₁ hv₂
      exact eq_or_eq_neg_of_finrank_eq_one (hdim q₁) hv₁ hv₂
    have hgeod_eq :
        ∀ (q₁ q₂ : WithMetric g) (hq : q₁ = q₂)
          (v₁ : TangentSpace (𝓡 1) q₁) (s : ℝ),
          maximalGeodesic (𝓡 1) (WithMetric g) q₂ (hq ▸ v₁) s =
            maximalGeodesic (𝓡 1) (WithMetric g) q₁ v₁ s := by
      rintro q₁ _ rfl v₁ s
      rfl
    rcases hvel_eq_or_neg (γ t₁) (γ t₂) heq
        (curveVelocity (𝓡 1) γ t₁) (curveVelocity (𝓡 1) γ t₂)
        (hγ_speed t₁) (hγ_speed t₂) with hpos | hneg
    · intro t
      have h1 : γ (t₂ + (t - t₁)) = γ (t₁ + (t - t₁)) := by
        rw [hflow t₂ (t - t₁), hflow t₁ (t - t₁), hpos]
        exact hgeod_eq (γ t₁) (γ t₂) heq (curveVelocity (𝓡 1) γ t₁) (t - t₁)
      have hL : t₂ + (t - t₁) = t + (t₂ - t₁) := by ring
      have hR : t₁ + (t - t₁) = t := by ring
      rwa [hL, hR] at h1
    · exfalso
      have hrev : ∀ s : ℝ, γ (t₂ - s) = γ (t₁ + s) := by
        intro s
        have h2 : γ (t₂ - s) =
            maximalGeodesic (𝓡 1) (WithMetric g) (γ t₂) (curveVelocity (𝓡 1) γ t₂) (-s) := by
          simpa [sub_eq_add_neg] using hflow t₂ (-s)
        rw [h2, hneg]
        have hmem : (-s) ∈ geodesicInterval (𝓡 1) (WithMetric g) (γ t₂)
            ((-1 : ℝ) • (heq ▸ curveVelocity (𝓡 1) γ t₁)) := by
          rw [hdom_all (γ t₂) ((-1 : ℝ) • (heq ▸ curveVelocity (𝓡 1) γ t₁))]
          exact mem_univ _
        have hsmul : maximalGeodesic (𝓡 1) (WithMetric g) (γ t₂)
            (-(heq ▸ curveVelocity (𝓡 1) γ t₁)) (-s) =
            maximalGeodesic (𝓡 1) (WithMetric g) (γ t₂)
              (heq ▸ curveVelocity (𝓡 1) γ t₁) s := by
          simpa only [neg_one_smul, neg_mul, one_mul, neg_neg] using
            maximalGeodesic_smul (I := 𝓡 1) (M := WithMetric g) (p := γ t₂)
              (v := heq ▸ curveVelocity (𝓡 1) γ t₁) (a := -1) (t := -s) hmem
        rw [hsmul, hflow t₁ s]
        exact hgeod_eq (γ t₁) (γ t₂) heq (curveVelocity (𝓡 1) γ t₁) s
      let m : ℝ := (t₁ + t₂) / 2
      have hsym : (fun t : ℝ ↦ γ (t₁ + t₂ - t)) = γ := funext fun t ↦ by
        have := hrev (t - t₁)
        have h1 : t₂ - (t - t₁) = t₁ + t₂ - t := by ring
        have h2 : t₁ + (t - t₁) = t := by ring
        rwa [h1, h2] at this
      have hd_ref : HasDerivAt (fun t : ℝ ↦ t₁ + t₂ - t) (-1) m :=
        (hasDerivAt_id m).const_sub (t₁ + t₂)
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ (t₁ + t₂ - m) :=
        (hγ_smooth.mdifferentiable (by simp)) _
      have hvel_comp := curveVelocity_comp (I := 𝓡 1) (γ := γ) hd_ref hmd
      have hm_fix : t₁ + t₂ - m = m := by simp only [m]; ring
      have hvel_eq : curveVelocity (𝓡 1) (γ ∘ fun t : ℝ ↦ t₁ + t₂ - t) m =
          curveVelocity (𝓡 1) γ m := by
        change curveVelocity (𝓡 1) (fun t : ℝ ↦ γ (t₁ + t₂ - t)) m = _
        rw [hsym]
      rw [hvel_eq, neg_one_smul] at hvel_comp
      have hvel_m : curveVelocity (𝓡 1) γ m = -curveVelocity (𝓡 1) γ m := by
        have hcast : ∀ {a b : ℝ} (hab : a = b),
            curveVelocity (𝓡 1) γ b = -(hab ▸ curveVelocity (𝓡 1) γ a) →
            curveVelocity (𝓡 1) γ b = -curveVelocity (𝓡 1) γ b := by
          rintro a _ rfl h
          exact h
        have hcomp_cast :
            curveVelocity (𝓡 1) γ m = -(hm_fix ▸ curveVelocity (𝓡 1) γ (t₁ + t₂ - m)) := by
          generalize hq : t₁ + t₂ - m = a at hm_fix hvel_comp ⊢
          subst hm_fix
          exact hvel_comp
        exact hcast hm_fix hcomp_cast
      have hvel_zero : curveVelocity (𝓡 1) γ m = 0 := by
        have h2v : (2 : ℝ) • curveVelocity (𝓡 1) γ m = 0 := by
          rw [two_smul]
          nth_rw 2 [hvel_m]
          exact add_neg_cancel _
        exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
      have hspeed_m := hγ_speed m
      rw [hvel_zero, norm_zero] at hspeed_m
      exact zero_ne_one hspeed_m
  refine ⟨WithMetric.ofWithMetric ∘ γ, ?_, ?_, ?_⟩
  · intro t
    have hd : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞
        (WithMetric.ofWithMetric (g := g)) (γ t) := by
      simpa only [WithMetric.coe_diffeomorph] using
        (WithMetric.diffeomorph g ∞).isLocalDiffeomorph (γ t)
    exact IsLocalDiffeomorphAt.comp (hf := hγ_loc t) (hg := hd)
  · simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph g).surjective.comp hγ_surj
  · intro t₁ t₂ heq t
    have hγeq : γ t₁ = γ t₂ := WithMetric.ofWithMetric_injective heq
    exact congrArg WithMetric.ofWithMetric (hper_of_eq hγeq t)

/-- **Classification of connected noncompact smooth `1`-manifolds (real-line form)**: every
connected noncompact Hausdorff second-countable smooth `1`-manifold is smoothly diffeomorphic to
`ℝ`. -/
theorem diffeomorph_real_of_connected_noncompact_one
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hnc : ¬ CompactSpace M) [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] :
    Nonempty (ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓡 1⟯ M) := by
  obtain ⟨γ, hγ_loc, hγ_surj, hper_of_eq⟩ :=
    exists_surjective_localDiffeomorph_periodic_of_connected_one (M := M)
  have hγ_inj : Function.Injective γ := by
    intro t₁ t₂ heq
    by_contra hne
    have hlt_or : t₁ < t₂ ∨ t₂ < t₁ := lt_or_gt_of_ne hne
    suffices ∀ a b : ℝ, a < b → γ a = γ b → False by
      rcases hlt_or with hlt | hgt
      · exact this t₁ t₂ hlt heq
      · exact this t₂ t₁ hgt heq.symm
    intro a b hab hab_eq
    have hper : Function.Periodic γ (b - a) := hper_of_eq hab_eq
    have hrange : range γ = γ '' Icc a b := by
      refine subset_antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨t, rfl⟩
      have hT : 0 < b - a := sub_pos.mpr hab
      let k : ℤ := ⌊(t - a) / (b - a)⌋
      refine ⟨t - k * (b - a), ?_, ?_⟩
      · have hfl := Int.floor_le ((t - a) / (b - a))
        have hlt' := Int.lt_floor_add_one ((t - a) / (b - a))
        have h1 : (k : ℝ) * (b - a) ≤ t - a := (le_div_iff₀ hT).mp hfl
        have h2 : t - a < ((k : ℝ) + 1) * (b - a) := (div_lt_iff₀ hT).mp hlt'
        constructor <;> linarith
      · have hshift := hper.int_mul k (t - k * (b - a))
        have hcancel : t - ↑k * (b - a) + ↑k * (b - a) = t := by ring
        rw [hcancel] at hshift
        exact hshift.symm
    have hcomp_univ : IsCompact (univ : Set M) := by
      rw [← hγ_surj.range_eq, hrange]
      exact isCompact_Icc.image hγ_loc.contMDiff.continuous
    exact hnc (isCompact_univ_iff.mp hcomp_univ)
  exact ⟨hγ_loc.diffeomorphOfBijective ⟨hγ_inj, hγ_surj⟩⟩

/-- **Classification of connected noncompact smooth `1`-manifolds**: every connected noncompact
Hausdorff second-countable smooth `1`-manifold is smoothly diffeomorphic to
`EuclideanSpace ℝ (Fin 1)`. -/
theorem diffeomorph_euclideanSpace_one_of_connected_noncompact
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hnc : ¬ CompactSpace M) [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] :
    Nonempty (M ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨Φ⟩ := diffeomorph_real_of_connected_noncompact_one (M := M) hnc
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  exact ⟨Φ.symm.trans e.toDiffeomorph⟩

/-- **One-dimensional stabilization**: every contractible Hausdorff second-countable smooth
`1`-manifold stabilizes to `ℝ²` (in fact it is already smoothly diffeomorphic to `ℝ¹`). -/
theorem contractibleManifoldStabilization_one : ContractibleManifoldStabilization.{u} 1 := by
  intro M _ _ _ _ _ _
  have hnc : ¬ CompactSpace M := not_compactSpace_of_contractibleSpace_manifold one_pos (M := M)
  obtain ⟨φ⟩ := diffeomorph_euclideanSpace_one_of_connected_noncompact (M := M) hnc
  exact (stabilizesToEuclidean_euclideanSpace 1).of_diffeomorph φ.symm

end DimensionOne

end PaperLib.Topology.Manifold
