/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.ManifoldStabilization.SmoothUniqueness
public import TauCeti.Geometry.Manifold.Instances.LensSpace

import PaperLib.Topology.GeometricManifolds.PoincareHomologySphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Low-Dimensional Smoothing and Smooth Structure Uniqueness (Radó--Moise--Munkres)

This module establishes reduction (under standard Lean axioms) of smooth structure uniqueness from
connected manifolds to arbitrary (possibly empty or disconnected) manifolds, deduces unconditional
smooth structure uniqueness (under standard Lean axioms) in dimensions `n = 0` and `n = 1`
(alongside zero-dimensional smooth existence in `SmoothUniqueness`), records `[Nontrivial]`
hypothesis-sharpness counterexamples (under standard Lean axioms), and states the canonical
published `megatheorem` for the Radó--Moise--Munkres topological smoothing and smooth structure
uniqueness theorem in dimensions `n ≤ 3` together with universe-polymorphic
`@[megatheorem_corollary]` consequences.

## Main definitions

* `PaperLib.Topology.ManifoldStabilization.ConnectedSmoothStructureUniqueness`: smooth structure
  uniqueness restricted to connected Hausdorff second-countable smooth `n`-manifolds in `Type u`.

## Main results

* **Connected-component reduction, `n ≤ 1` uniqueness & sharpness (standard Lean axioms)**:
  - `PaperLib.Topology.ManifoldStabilization.small_zero_of_secondCountable_chartedSpace_euclidean`:
    every second-countable topological manifold modelled on `ℝⁿ` is `Small.{0}`.
  - `PaperLib.Topology.ManifoldStabilization.smoothStructureUniqueness_of_connected`,
    `PaperLib.Topology.ManifoldStabilization.smoothStructureUniqueness_iff_connected`: gluing
    across open connected components showing that smooth structure uniqueness for connected
    `n`-manifolds is equivalent to `Manifold.SmoothStructureUniqueness.{u} n`.
  - `PaperLib.Topology.ManifoldStabilization.smoothStructureUniqueness_one`,
    `PaperLib.Topology.ManifoldStabilization.smoothStructureUniqueness_le_one`: unconditional
    smooth structure uniqueness in dimensions `n = 1` and `n ≤ 1`.
  - `PaperLib.Topology.ManifoldStabilization.isEmpty_diffeomorph_euclideanSpace_circle_one`,
    `PaperLib.Topology.ManifoldStabilization.isEmpty_diffeomorph_lensSpace_two_sphere_three`:
    `[Nontrivial]` sharpness counterexamples showing that dropping `Nonempty (M ≃ₜ N)` refutes
    smooth diffeomorphism in dimensions `1` and `3`.
* **Published `megatheorem` pillar**:
  - `PaperLib.Topology.ManifoldStabilization.moise_munkres_smooth_uniqueness`: for `n ≤ 3`,
    `Manifold.SmoothStructureExistence.{u} n ∧ Manifold.SmoothStructureUniqueness.{u} n`.
* **`@[megatheorem_corollary]` consequences**:
  - `PaperLib.Topology.ManifoldStabilization.smoothStructureExistence_of_le_three`,
    `PaperLib.Topology.ManifoldStabilization.smoothStructureUniqueness_of_le_three`,
    `PaperLib.Topology.ManifoldStabilization.smoothStructureExistence_two`,
    `PaperLib.Topology.ManifoldStabilization.smoothStructureExistence_three`,
    `PaperLib.Topology.ManifoldStabilization.isSmoothable_of_le_three`,
    `PaperLib.Topology.ManifoldStabilization.isSmoothable_of_compactSpace_le_three`,
    `PaperLib.Topology.ManifoldStabilization.smoothStructureUniqueness_two`,
    `PaperLib.Topology.ManifoldStabilization.smoothStructureUniqueness_three`,
    `PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_of_homeomorph_le_three`,
    `PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph`,
    `PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_prod_real_of_homeomorph_le_three`.

## References

* T. Radó, *Über den Begriff der Riemannschen Fläche*, Acta Litt. Sci. Szeged 2 (1925), 101–121.
* E. E. Moise, *Affine structures in 3-manifolds. V. The triangulation theorem and
  Hauptvermutung*, Ann. of Math. (2) 56 (1952), 96–114. DOI: `10.2307/1969769`.
* J. Munkres, *Obstructions to the smoothing of piecewise-differentiable homeomorphisms*,
  Ann. of Math. (2) 72 (1960), 521–554, Theorem 6.3. DOI: `10.2307/1970228`.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
  DOI: `10.1007/978-1-4684-9449-5`.
* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Graduate Texts in Mathematics 47,
  Springer, 1977. DOI: `10.1007/978-1-4612-9906-6`.
* R. C. Kirby and L. C. Siebenmann, *Foundational Essays on Topological Manifolds, Smoothings,
  and Triangulations*, Annals of Mathematics Studies 88, Princeton University Press, 1977.
  DOI: `10.1515/9781400881505`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012. DOI: `10.1007/978-1-4419-9982-5`.
-/

public section

open Manifold Metric Module Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

universe u v

namespace PaperLib.Topology.ManifoldStabilization

/-! ### 1. Connected-Component Reduction, `n ≤ 1` Uniqueness & Sharpness (under standard Lean
  axioms) -/

section StandardLeanAxiomsUniquenessAndSharpness

/-- Second-countable topological manifolds modelled on `EuclideanSpace ℝ (Fin n)` are
`Small.{0}`. -/
theorem small_zero_of_secondCountable_chartedSpace_euclidean
    {n : ℕ} (M : Type*) [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Small.{0} M := by
  obtain ⟨t, ht_count, ht_cover⟩ :=
    TopologicalSpace.countable_cover_nhds (α := M)
      (f := fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
      (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x))
  have : Countable t := ht_count.to_subtype
  have : Small.{0} t := Countable.toSmall t
  have : ∀ x : t, Small.{0} (chartAt (EuclideanSpace ℝ (Fin n)) x.val).source :=
    fun x ↦ small_of_injective (β := EuclideanSpace ℝ (Fin n))
      (f := fun y ↦ chartAt (EuclideanSpace ℝ (Fin n)) x.val y.val)
      fun y₁ y₂ hy ↦ Subtype.ext ((chartAt (EuclideanSpace ℝ
          (Fin n)) x.val).injOn y₁.property y₂.property hy)
  refine small_of_surjective
    (f := fun p : Σ x : t, (chartAt (EuclideanSpace ℝ (Fin n)) x.val).source ↦ p.2.val) fun y ↦ ?_
  have hy : y ∈ ⋃ x ∈ t, (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
    rw [ht_cover]; exact mem_univ y
  rcases mem_iUnion₂.mp hy with ⟨x, hxt, hyx⟩
  exact ⟨⟨⟨x, hxt⟩, ⟨y, hyx⟩⟩, rfl⟩

/-- **Smooth structure uniqueness on connected topological `n`-manifolds in `Type u`.**
Any two homeomorphic *connected* Hausdorff second-countable smooth `n`-manifolds in `Type u` are
smoothly diffeomorphic. -/
def ConnectedSmoothStructureUniqueness (n : ℕ) : Prop :=
  ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
    Nonempty (M ≃ₜ N) → Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N)

/-- Definitional unfolding of
`PaperLib.Topology.ManifoldStabilization.ConnectedSmoothStructureUniqueness`. -/
theorem connectedSmoothStructureUniqueness_def (n : ℕ) :
    ConnectedSmoothStructureUniqueness.{u} n =
      ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
        Nonempty (M ≃ₜ N) → Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) := by
  rfl

/-- Explicit characterization of `ConnectedSmoothStructureUniqueness`. -/
theorem connectedSmoothStructureUniqueness_iff (n : ℕ) :
    ConnectedSmoothStructureUniqueness.{u} n ↔
      ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
        Nonempty (M ≃ₜ N) → Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :=
  Iff.rfl

/-- **Connected-component reduction for smooth structure uniqueness.** If
`ConnectedSmoothStructureUniqueness.{u} n` holds in dimension `n`, then
`SmoothStructureUniqueness.{u} n` holds for all (possibly empty or disconnected) Hausdorff
second-countable smooth `n`-manifolds in `Type u`. -/
theorem smoothStructureUniqueness_of_connected {n : ℕ}
    (hconn : ConnectedSmoothStructureUniqueness.{u} n) :
    SmoothStructureUniqueness.{u} n := by
  rw [smoothStructureUniqueness_iff]
  intro M N _ _ _ _ _ _ _ _ _ _ ⟨e⟩
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let sM : ConnectedComponents M → Set M := fun c ↦ ConnectedComponents.mk ⁻¹' {c}
  have hsM_open : ∀ c : ConnectedComponents M, IsOpen (sM c) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simpa only [sM, connectedComponents_preimage_singleton] using isOpen_connectedComponent
  have hsM_conn : ∀ c : ConnectedComponents M, IsConnected (sM c) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simpa only [sM, connectedComponents_preimage_singleton] using isConnected_connectedComponent
  let UM : ConnectedComponents M → Opens M := fun c ↦ ⟨sM c, hsM_open c⟩
  let VN : ConnectedComponents M → Opens N := fun c ↦ ⟨e '' sM c, e.isOpenMap _ (hsM_open c)⟩
  have hUM_conn : ∀ c : ConnectedComponents M, ConnectedSpace (UM c) :=
    fun c ↦ isConnected_iff_connectedSpace.mp (hsM_conn c)
  have hVN_conn : ∀ c : ConnectedComponents M, ConnectedSpace (VN c) :=
    fun c ↦ isConnected_iff_connectedSpace.mp ((hsM_conn c).image e e.continuous.continuousOn)
  have hex : ∀ c : ConnectedComponents M, Nonempty (UM c ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ VN c) := by
    intro c
    have := hUM_conn c
    have := hVN_conn c
    exact hconn (UM c) (VN c) ⟨e.image (sM c)⟩
  let φ : ∀ c : ConnectedComponents M, UM c ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ VN c :=
    fun c ↦ Classical.choice (hex c)
  have hmem_UM : ∀ x : M, x ∈ UM (ConnectedComponents.mk x) := fun _ ↦ mem_singleton _
  have hmem_VN : ∀ y : N, y ∈ VN (ConnectedComponents.mk (e.symm y)) :=
    fun y ↦ ⟨e.symm y, mem_singleton _, e.apply_symm_apply y⟩
  let F : M → N := fun x ↦ (φ (ConnectedComponents.mk x) ⟨x, hmem_UM x⟩).val
  let G : N → M := fun y ↦
    ((φ (ConnectedComponents.mk (e.symm y))).symm ⟨y, hmem_VN y⟩).val
  have hF_apply : ∀ (c : ConnectedComponents M) (u : UM c), F u.val = (φ c u).val := by
    rintro c ⟨x, hx⟩
    have hxc : ConnectedComponents.mk x = c := hx
    dsimp only [F]
    generalize_proofs pf
    revert pf
    rw [hxc]
    intro _
    rfl
  have hG_apply : ∀ (c : ConnectedComponents M) (v : VN c), G v.val = ((φ c).symm v).val := by
    rintro c ⟨y, x', hx'c, rfl⟩
    have hyc : ConnectedComponents.mk (e.symm (e x')) = c := by
      rw [e.symm_apply_apply]
      exact hx'c
    dsimp only [G]
    generalize_proofs pf
    revert pf
    rw [hyc]
    intro _
    rfl
  have hGF : Function.LeftInverse G F := fun x ↦ by
    set c := ConnectedComponents.mk x
    change G (φ c ⟨x, hmem_UM x⟩).val = x
    rw [hG_apply c (φ c ⟨x, hmem_UM x⟩)]
    exact congrArg Subtype.val ((φ c).symm_apply_apply ⟨x, hmem_UM x⟩)
  have hFG : Function.RightInverse G F := fun y ↦ by
    set c := ConnectedComponents.mk (e.symm y)
    change F ((φ c).symm ⟨y, hmem_VN y⟩).val = y
    rw [hF_apply c ((φ c).symm ⟨y, hmem_VN y⟩)]
    exact congrArg Subtype.val ((φ c).apply_symm_apply ⟨y, hmem_VN y⟩)
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := hGF
    right_inv := hFG
    contMDiff_toFun := fun x₀ ↦ by
      set c := ConnectedComponents.mk x₀
      let u₀ : UM c := ⟨x₀, hmem_UM x₀⟩
      have hi := isLocalDiffeomorph_subtype_val (I := 𝓡 n) (n := ∞) (U := UM c) u₀
      let Ψ := hi.localInverse
      have hcomp : ContMDiffAt (𝓡 n) (𝓡 n) ∞
          ((Subtype.val : VN c → N) ∘ φ c ∘ Ψ) x₀ :=
        (contMDiff_subtypeVal.comp (φ c).contMDiff).contMDiffAt.comp x₀
          hi.contMDiffAt_localInverse
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hi.localInverse_open_source.mem_nhds hi.localInverse_mem_source] with x hx
      have hxeq : (Ψ x : M) = x := hi.localInverse_right_inv hx
      change F x = (φ c (Ψ x)).val
      conv_lhs => rw [← hxeq]
      exact hF_apply c (Ψ x)
    contMDiff_invFun := fun y₀ ↦ by
      set c := ConnectedComponents.mk (e.symm y₀)
      let v₀ : VN c := ⟨y₀, hmem_VN y₀⟩
      have hi := isLocalDiffeomorph_subtype_val (I := 𝓡 n) (n := ∞) (U := VN c) v₀
      let Ψ := hi.localInverse
      have hcomp : ContMDiffAt (𝓡 n) (𝓡 n) ∞
          ((Subtype.val : UM c → M) ∘ (φ c).symm ∘ Ψ) y₀ :=
        (contMDiff_subtypeVal.comp (φ c).symm.contMDiff).contMDiffAt.comp y₀
          hi.contMDiffAt_localInverse
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hi.localInverse_open_source.mem_nhds hi.localInverse_mem_source] with y hy
      have hyeq : (Ψ y : N) = y := hi.localInverse_right_inv hy
      change G y = ((φ c).symm (Ψ y)).val
      conv_lhs => rw [← hyeq]
      exact hG_apply c (Ψ y)
  }⟩

/-- **Smooth structure uniqueness in dimension `n` is equivalent to smooth structure uniqueness on
connected `n`-manifolds.** -/
theorem smoothStructureUniqueness_iff_connected {n : ℕ} :
    SmoothStructureUniqueness.{u} n ↔ ConnectedSmoothStructureUniqueness.{u} n :=
  ⟨fun h M N _ _ _ _ _ _ _ _ _ _ _ _ he ↦
    (smoothStructureUniqueness_iff.{u} n).mp h M N he,
   smoothStructureUniqueness_of_connected⟩

/-- **Unconditional standard Lean axioms smooth structure uniqueness in dimension `1`.** Any two
homeomorphic Hausdorff second-countable smooth `1`-manifolds (connected or disconnected) are
smoothly diffeomorphic. -/
theorem smoothStructureUniqueness_one : SmoothStructureUniqueness.{u} 1 :=
  smoothStructureUniqueness_of_connected fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨e⟩ ↦
    diffeomorph_of_homeomorph_connected_one e

/-- **Unified standard Lean axioms smooth structure uniqueness for `n ≤ 1`.** -/
theorem smoothStructureUniqueness_le_one {n : ℕ} (hn : n ≤ 1) :
    SmoothStructureUniqueness.{u} n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact smoothStructureUniqueness_zero
  · exact smoothStructureUniqueness_one

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) in dimension `1`** (dropping
`Nonempty (M ≃ₜ N)`): the nontrivial connected Hausdorff second-countable smooth `1`-manifolds
`ℝ¹` and `Circle` are neither homeomorphic nor smoothly diffeomorphic. -/
theorem isEmpty_diffeomorph_euclideanSpace_circle_one :
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧ Nontrivial Circle ∧
      IsEmpty (EuclideanSpace ℝ (Fin 1) ≃ₜ Circle) ∧
      IsEmpty (EuclideanSpace ℝ (Fin 1) ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) := by
  have hC : Nontrivial Circle :=
    ⟨1, -1, fun h ↦ by have hval := congrArg (Subtype.val : Circle → ℂ) h; norm_num at hval⟩
  have hhomeo : IsEmpty (EuclideanSpace ℝ (Fin 1) ≃ₜ Circle) := ⟨fun e ↦
    (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 1))))
      e.symm.compactSpace⟩
  exact ⟨inferInstance, hC, hhomeo, ⟨fun d ↦ hhomeo.false d.toHomeomorph⟩⟩

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) in dimension `3`** (dropping
`Nonempty (M ≃ₜ N)`): the nontrivial closed connected orientable smooth `3`-manifolds
`LensSpace 2 ![1, 1]` and `S³` are neither homeomorphic nor smoothly diffeomorphic. -/
theorem isEmpty_diffeomorph_lensSpace_two_sphere_three :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsEmpty (LensSpace 2 ![1, 1] ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsEmpty (LensSpace 2 ![1, 1] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hS : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨v, by simp [v]⟩, ⟨-v, by simp [v]⟩, fun h ↦ by
      have h0 := congrFun (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (x.val : Fin 4 → ℝ)) h) 0
      simp [v] at h0
      linarith⟩
  have hhomeo := TauCeti.isEmpty_homeomorph_lensSpace_sphere_three 2 ![1, 1] le_rfl
  exact ⟨hS, hhomeo, ⟨fun d ↦ hhomeo.false d.toHomeomorph⟩⟩

end StandardLeanAxiomsUniquenessAndSharpness

/-! ### 2. Canonical Radó--Moise--Munkres Smoothing & Smooth Uniqueness Megatheorem -/

section MoiseMunkresMegatheorem

/-- **Radó--Moise--Munkres low-dimensional smoothing and smooth structure uniqueness (`n ≤ 3`).**
In dimensions `n ≤ 3`, every Hausdorff second-countable topological `n`-manifold without boundary
admits a compatible `C^∞` smooth structure (`Manifold.SmoothStructureExistence.{u} n`), and any two
homeomorphic Hausdorff second-countable smooth `n`-manifolds without boundary are smoothly
diffeomorphic (`Manifold.SmoothStructureUniqueness.{u} n`).

Published literature:
* T. Radó, *Über den Begriff der Riemannschen Fläche*, Acta Litt. Sci. Szeged 2 (1925), 101–121.
* E. E. Moise, *Affine structures in 3-manifolds. V. The triangulation theorem and
  Hauptvermutung*, Ann. of Math. (2) 56 (1952), 96–114.
* J. Munkres, *Obstructions to the smoothing of piecewise-differentiable homeomorphisms*,
  Ann. of Math. (2) 72 (1960), 521–554, Theorem 6.3.
* M. W. Hirsch and B. Mazur, *Smoothings of Piecewise Linear Manifolds*, Annals of Mathematics
  Studies 80, Princeton University Press, 1974. -/
megatheorem moise_munkres_smooth_uniqueness {n : ℕ} (hn : n ≤ 3) :
    SmoothStructureExistence.{u} n ∧ SmoothStructureUniqueness.{u} n

end MoiseMunkresMegatheorem

section MoiseMunkresCorollaries

/-- Smooth structure existence in dimensions `n ≤ 3` (`Radó + Moise + Munkres`). -/
@[megatheorem_corollary]
theorem smoothStructureExistence_of_le_three {n : ℕ} (hn : n ≤ 3) :
    SmoothStructureExistence.{u} n :=
  (moise_munkres_smooth_uniqueness hn).1

/-- Smooth structure uniqueness in dimensions `n ≤ 3` (`Radó + Moise + Munkres`). -/
@[megatheorem_corollary]
theorem smoothStructureUniqueness_of_le_three {n : ℕ} (hn : n ≤ 3) :
    SmoothStructureUniqueness.{u} n :=
  (moise_munkres_smooth_uniqueness hn).2

/-- Smooth structure existence in dimension `2` (`Radó + Munkres`). -/
@[megatheorem_corollary]
theorem smoothStructureExistence_two : SmoothStructureExistence.{u} 2 :=
  smoothStructureExistence_of_le_three (by decide)

/-- Smooth structure existence in dimension `3` (`Moise + Munkres`). -/
@[megatheorem_corollary]
theorem smoothStructureExistence_three : SmoothStructureExistence.{u} 3 :=
  smoothStructureExistence_of_le_three (by decide)

/-- Every Hausdorff second-countable topological `n`-manifold without boundary (`n ≤ 3`) admits a
compatible `C^∞` smooth structure. -/
@[megatheorem_corollary]
theorem isSmoothable_of_le_three {n : ℕ} (hn : n ≤ 3)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsSmoothable (𝓡 n) M :=
  (smoothStructureExistence_iff.{u} n).mp (smoothStructureExistence_of_le_three.{u} hn) M

/-- Every compact Hausdorff topological `n`-manifold without boundary (`n ≤ 3`) admits a
compatible `C^∞` smooth structure (via automatic second-countability from compactness). -/
@[megatheorem_corollary]
theorem isSmoothable_of_compactSpace_le_three {n : ℕ} (hn : n ≤ 3)
    (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsSmoothable (𝓡 n) M := by
  have _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  exact isSmoothable_of_le_three hn M

/-- Smooth structure uniqueness in dimension `2` (`Radó + Munkres`). -/
@[megatheorem_corollary]
theorem smoothStructureUniqueness_two : SmoothStructureUniqueness.{u} 2 :=
  smoothStructureUniqueness_of_le_three (by decide)

/-- Smooth structure uniqueness in dimension `3` (`Moise + Munkres`). -/
@[megatheorem_corollary]
theorem smoothStructureUniqueness_three : SmoothStructureUniqueness.{u} 3 :=
  smoothStructureUniqueness_of_le_three (by decide)

/-- **Universe-polymorphic low-dimensional smooth structure uniqueness (`n ≤ 3`).**
Any two homeomorphic Hausdorff second-countable smooth `n`-manifolds (`n ≤ 3`) in arbitrary
universes `Type u` and `Type v` are smoothly diffeomorphic. -/
@[megatheorem_corollary]
theorem nonempty_diffeomorph_of_homeomorph_le_three {n : ℕ} (hn : n ≤ 3)
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₜ N) :
    Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) := by
  have : Small.{0} M := small_zero_of_secondCountable_chartedSpace_euclidean (n := n) M
  have : Small.{0} N := small_zero_of_secondCountable_chartedSpace_euclidean (n := n) N
  let M₀ : Type := Shrink.{0} M
  let N₀ : Type := Shrink.{0} N
  let eM_eq : M₀ ≃ M := (equivShrink M).symm
  let eN_eq : N₀ ≃ N := (equivShrink N).symm
  let _ : TopologicalSpace M₀ := TopologicalSpace.induced eM_eq inferInstance
  let _ : TopologicalSpace N₀ := TopologicalSpace.induced eN_eq inferInstance
  let eM : M₀ ≃ₜ M := eM_eq.toHomeomorphOfIsInducing (IsInducing.induced eM_eq)
  let eN : N₀ ≃ₜ N := eN_eq.toHomeomorphOfIsInducing (IsInducing.induced eN_eq)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀ := eM.pullbackChartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀ := eN.pullbackChartedSpace
  have : IsManifold (𝓡 n) ∞ M₀ := eM.pullback_isManifold (𝓡 n) ∞
  have : IsManifold (𝓡 n) ∞ N₀ := eN.pullback_isManifold (𝓡 n) ∞
  have : T2Space M₀ := eM.isEmbedding.t2Space
  have : T2Space N₀ := eN.isEmbedding.t2Space
  have : SecondCountableTopology M₀ := eM.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N₀ := eN.isEmbedding.secondCountableTopology
  let ΦM : M₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := eM.pullbackDiffeomorph (𝓡 n) ∞
  let ΦN : N₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N := eN.pullbackDiffeomorph (𝓡 n) ∞
  obtain ⟨φ₀⟩ := (smoothStructureUniqueness_iff.{0} n).mp
    (smoothStructureUniqueness_of_le_three.{0} hn) M₀ N₀ ⟨(eM.trans e).trans eN.symm⟩
  exact ⟨ΦM.symm.trans (φ₀.trans ΦN)⟩

/-- Any two homeomorphic Hausdorff second-countable smooth `3`-manifolds without boundary are
smoothly diffeomorphic. -/
@[megatheorem_corollary]
theorem nonempty_diffeomorph_three_of_homeomorph
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (e : M ≃ₜ N) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :=
  nonempty_diffeomorph_of_homeomorph_le_three (by decide) e

/-- For `n ≤ 3`, any homeomorphism `M ≃ₜ N` between Hausdorff second-countable smooth `n`-manifolds
upgrades to a smooth diffeomorphism `(M × ℝ) ≃ₘ^∞ (N × ℝ)`. -/
@[megatheorem_corollary]
theorem nonempty_diffeomorph_prod_real_of_homeomorph_le_three {n : ℕ} (hn : n ≤ 3)
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₜ N) :
    Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), (𝓡 n).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ)) := by
  obtain ⟨φ⟩ := nonempty_diffeomorph_of_homeomorph_le_three hn e
  exact ⟨φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)⟩

end MoiseMunkresCorollaries

end PaperLib.Topology.ManifoldStabilization
