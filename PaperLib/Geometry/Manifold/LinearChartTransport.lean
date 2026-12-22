/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear

import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Linear Chart Transport and Euclidean Product Manifolds

Given a charted space `M` modeled on a normed space `E₁` over a nontrivially normed field `𝕜` and
a continuous linear equivalence `L : E₁ ≃L[𝕜] E₂`, composing the charts of `M` with `L` equips `M`
with a transported `ChartedSpace E₂ M` structure (`PaperLib.Geometry.Manifold.chartedSpaceComp`)
whose charts at `x : M` equal `(chartAt E₁ x).trans L.toHomeomorph.toOpenPartialHomeomorph`
(`PaperLib.Geometry.Manifold.chartedSpaceComp_chartAt`). This transport preserves `C^n`-manifold
structures for arbitrary `n : ℕ∞ω` (`PaperLib.Geometry.Manifold.isManifold_chartedSpaceComp`), makes
the identity map `id : M → M` of class `C^n` in both directions, and characterizes `C^n`
regularity of self-maps on `M`.

For real manifolds `M` and `N` modeled on `EuclideanSpace ℝ (Fin d₁)` and
`EuclideanSpace ℝ (Fin d₂)`, the canonical Euclidean product charted structure
`TauCeti.prodEuclideanChartedSpace` directly equips `M × N` with a `C^k`-manifold structure over
`EuclideanSpace ℝ (Fin (d₁ + d₂))` (`PaperLib.Geometry.Manifold.isManifold_prodEuclidean`) and
preserves `C^k` product maps (`PaperLib.Geometry.Manifold.contMDiff_prodEuclidean_of_prodMap`).
All results hold unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.Geometry.Manifold.chartedSpaceComp`: transports `[ChartedSpace E₁ M]` along a
  continuous linear equivalence `L : E₁ ≃L[𝕜] E₂` to `ChartedSpace E₂ M`.
* `PaperLib.Geometry.Manifold.chartedSpaceComp_chartAt`: the preferred chart of
  `chartedSpaceComp L M` at `x` is `(chartAt E₁ x).trans L.toHomeomorph.toOpenPartialHomeomorph`.
* `PaperLib.Geometry.Manifold.isManifold_chartedSpaceComp`: transports `IsManifold 𝓘(𝕜, E₁) n M`
  to `chartedSpaceComp L M`.
* `PaperLib.Geometry.Manifold.contMDiff_id_chartedSpaceComp` and
  `PaperLib.Geometry.Manifold.contMDiff_id_chartedSpaceComp_symm`: the identity `id : M → M` is
  `C^n` in both directions between `ChartedSpace E₁ M` and `chartedSpaceComp L M`.
* `PaperLib.Geometry.Manifold.contMDiff_chartedSpaceComp_iff`: invariance of `ContMDiff` for
  self-maps `f : M → M` under `chartedSpaceComp L M`.
* `PaperLib.Geometry.Manifold.isManifold_prodEuclidean`: `IsManifold (𝓡 (d₁ + d₂)) k (M × N)` with
  respect to `TauCeti.prodEuclideanChartedSpace`.
* `PaperLib.Geometry.Manifold.contMDiff_prodEuclidean_of_prodMap`: `Prod.map f g` is `C^k` with
  respect to `TauCeti.prodEuclideanChartedSpace`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., *Grad. Texts in Math.* **218**,
  Springer, 2012, doi:10.1007/978-1-4419-9982-5.
* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff Manifold

namespace PaperLib.Geometry.Manifold

section LinearChartTransport

variable {𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- Transports a `ChartedSpace E₁ M` structure along a continuous linear equivalence
`L : E₁ ≃L[𝕜] E₂` via `ChartedSpace.comp` and the singleton charted space on `E₁` induced by
`L`. -/
@[expose, instance_reducible]
noncomputable def chartedSpaceComp (L : E₁ ≃L[𝕜] E₂) (M : Type*) [TopologicalSpace M]
    [ChartedSpace E₁ M] : ChartedSpace E₂ M :=
  L.toHomeomorph.chartedSpaceComp M

/-- The preferred chart at `x : M` for `chartedSpaceComp L M` applies `chartAt E₁ x` first and
then `L`. -/
@[simp, mfld_simps]
theorem chartedSpaceComp_chartAt (L : E₁ ≃L[𝕜] E₂) {M : Type*} [TopologicalSpace M]
    [ChartedSpace E₁ M] (x : M) :
    @chartAt _ _ _ _ (chartedSpaceComp L M) x =
      (chartAt E₁ x).trans L.toHomeomorph.toOpenPartialHomeomorph :=
  L.toHomeomorph.chartAt_chartedSpaceComp x

/-- Transporting a `C^n`-manifold structure along a continuous linear equivalence `L : E₁ ≃L[𝕜] E₂`
yields a `C^n`-manifold modeled on `E₂`. -/
theorem isManifold_chartedSpaceComp {n : ℕ∞ω} (L : E₁ ≃L[𝕜] E₂) (M : Type*)
    [TopologicalSpace M] [ChartedSpace E₁ M] [IsManifold 𝓘(𝕜, E₁) n M] :
    let _ := chartedSpaceComp L M
    IsManifold 𝓘(𝕜, E₂) n M := by
  let Φ : E₁ ≃ₘ^n⟮𝓘(𝕜, E₁), 𝓘(𝕜, E₂)⟯ E₂ :=
    ⟨L.toEquiv, L.contDiff.contMDiff, L.symm.contDiff.contMDiff⟩
  exact Φ.isManifold_chartedSpaceComp M

/-- The identity map `id : M → M` is `C^n` from `ChartedSpace E₁ M` to
`chartedSpaceComp L M`. -/
theorem contMDiff_id_chartedSpaceComp {n : ℕ∞ω} (L : E₁ ≃L[𝕜] E₂) (M : Type*)
    [TopologicalSpace M] [ChartedSpace E₁ M] :
    let _ := chartedSpaceComp L M
    ContMDiff 𝓘(𝕜, E₁) 𝓘(𝕜, E₂) n (id : M → M) := by
  let _ := chartedSpaceComp L M
  refine TauCeti.contMDiff_of_eventually_chartAt_apply_eq continuous_id L.contDiff fun p ↦ ?_
  refine Filter.Eventually.of_forall fun q ↦ ?_
  rw [chartedSpaceComp_chartAt]
  rfl

/-- The identity map `id : M → M` is `C^n` from `chartedSpaceComp L M` back to
`ChartedSpace E₁ M`. -/
theorem contMDiff_id_chartedSpaceComp_symm {n : ℕ∞ω} (L : E₁ ≃L[𝕜] E₂) (M : Type*)
    [TopologicalSpace M] [ChartedSpace E₁ M] :
    let _ := chartedSpaceComp L M
    ContMDiff 𝓘(𝕜, E₂) 𝓘(𝕜, E₁) n (id : M → M) := by
  let _ := chartedSpaceComp L M
  refine TauCeti.contMDiff_of_eventually_chartAt_apply_eq continuous_id L.symm.contDiff fun p ↦ ?_
  refine Filter.Eventually.of_forall fun q ↦ ?_
  rw [chartedSpaceComp_chartAt]
  exact (L.symm_apply_apply _).symm

/-- A self-map `f : M → M` is `C^n` with respect to `chartedSpaceComp L M` if and only if it is
`C^n` with respect to the original `ChartedSpace E₁ M` structure. -/
theorem contMDiff_chartedSpaceComp_iff {n : ℕ∞ω} (L : E₁ ≃L[𝕜] E₂) {M : Type*}
    [TopologicalSpace M] [ChartedSpace E₁ M] (f : M → M) :
    (let _ := chartedSpaceComp L M
     ContMDiff 𝓘(𝕜, E₂) 𝓘(𝕜, E₂) n f) ↔
      ContMDiff 𝓘(𝕜, E₁) 𝓘(𝕜, E₁) n f := by
  let _ := chartedSpaceComp L M
  constructor
  · intro hf
    exact (contMDiff_id_chartedSpaceComp_symm L M).comp
      (hf.comp (contMDiff_id_chartedSpaceComp L M))
  · intro hf
    exact (contMDiff_id_chartedSpaceComp L M).comp
      (hf.comp (contMDiff_id_chartedSpaceComp_symm L M))

end LinearChartTransport

section EuclideanProduct

/-- The product `M × N` of Euclidean `C^k`-manifolds of dimensions `d₁` and `d₂`, equipped with
the canonical Euclidean product charts `TauCeti.prodEuclideanChartedSpace`, is a `C^k`-manifold
modeled on `EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
theorem isManifold_prodEuclidean {d₁ d₂ : ℕ} {k : ℕ∞ω} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) N]
    [IsManifold (𝓡 d₁) k M] [IsManifold (𝓡 d₂) k N] :
    let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁) (m := d₂) (M := M) (N := N)
    IsManifold (𝓡 (d₁ + d₂)) k (M × N) :=
  TauCeti.isManifold_prodEuclideanChartedSpace k

/-- If `f : M → M'` and `g : N → N'` are `C^k` between Euclidean-modeled charted spaces, then
`Prod.map f g` is `C^k` with respect to `TauCeti.prodEuclideanChartedSpace`. -/
theorem contMDiff_prodEuclidean_of_prodMap {d₁ d₂ d₁' d₂' : ℕ} {k : ℕ∞ω}
    {M N M' N' : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace M'] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁')) M']
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂')) N']
    {f : M → M'} {g : N → N'}
    (hf : ContMDiff (𝓡 d₁) (𝓡 d₁') k f) (hg : ContMDiff (𝓡 d₂) (𝓡 d₂') k g) :
    let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁) (m := d₂) (M := M) (N := N)
    let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁') (m := d₂')
      (M := M') (N := N')
    ContMDiff (𝓡 (d₁ + d₂)) (𝓡 (d₁' + d₂')) k (Prod.map f g) := by
  let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁) (m := d₂) (M := M) (N := N)
  let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁') (m := d₂') (M := M') (N := N')
  have hDom : ContMDiff (𝓡 (d₁ + d₂)) ((𝓡 d₁).prod (𝓡 d₂)) k (id : M × N → M × N) := by
    rw [← TauCeti.coe_prodEuclideanDiffeomorph (𝕜 := ℝ) (n := d₁) (m := d₂) (M := M) (N := N) k]
    exact (TauCeti.prodEuclideanDiffeomorph k).contMDiff
  have hCod : ContMDiff ((𝓡 d₁').prod (𝓡 d₂')) (𝓡 (d₁' + d₂')) k (id : M' × N' → M' × N') := by
    rw [← TauCeti.coe_prodEuclideanDiffeomorph_symm
      (𝕜 := ℝ) (n := d₁') (m := d₂') (M := M') (N := N') k]
    exact (TauCeti.prodEuclideanDiffeomorph k).symm.contMDiff
  exact hCod.comp ((hf.prodMap hg).comp hDom)

end EuclideanProduct

section Examples

example :
    let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1)
      (M := Circle) (N := Circle)
    IsManifold (𝓡 (1 + 1)) ∞ (Circle × Circle) :=
  isManifold_prodEuclidean

example :
    let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1)
      (M := Circle) (N := Circle)
    let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    let _ := chartedSpaceComp L (Circle × Circle)
    IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ (Circle × Circle) := by
  let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1)
    (M := Circle) (N := Circle)
  have _ : IsManifold (𝓡 (1 + 1)) ∞ (Circle × Circle) := isManifold_prodEuclidean
  exact isManifold_chartedSpaceComp (EuclideanSpace.equiv (Fin 2) ℝ) (Circle × Circle)

example :
    let _ := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1)
      (M := Circle) (N := Circle)
    ContMDiff (𝓡 (1 + 1)) (𝓡 (1 + 1)) ∞
      (Prod.map (id : Circle → Circle) (id : Circle → Circle)) :=
  contMDiff_prodEuclidean_of_prodMap contMDiff_id contMDiff_id

end Examples

end PaperLib.Geometry.Manifold
