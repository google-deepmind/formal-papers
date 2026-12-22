module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.LocallyClosed
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.TangentCone.Prod

import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Embedded Submanifolds via `C^r` Slice Charts and Intrinsic Tangent Subspaces

On a finite-dimensional boundaryless `C^r` real manifold `(M, I)` modeled on `E`, a subset `Z ⊆ M`
is a `d`-dimensional `C^r` **embedded submanifold** (`Manifold.IsEmbeddedSubmanifold I r d Z`) if
`d ≤ finrank ℝ E` and every point `y ∈ Z` admits a `C^r` ambient slice chart
`e : OpenPartialHomeomorph M ((Fin d → ℝ) × (Fin (finrank ℝ E - d) → ℝ))` with `C^r` inverse that
flattens `Z` onto the standard coordinate slice `Set.univ ×ˢ {0}` in the sense of
`TauCeti.IsSliceChart`.

This module develops the intrinsic calculus and canonical constructions for embedded submanifolds:

1. **Slice-chart definition and model independence**: `Manifold.IsEmbeddedSubmanifold`,
   `Manifold.isEmbeddedSubmanifold_def`, `Manifold.isEmbeddedSubmanifold_iff`, and equivalence
   with slice charts into any finite-dimensional product `F × G` with `finrank ℝ F = d` and
   `finrank ℝ F + finrank ℝ G = finrank ℝ E` (`Manifold.isEmbeddedSubmanifold_iff_of_finrank`).
2. **Intrinsic tangent subspace**: `Manifold.submanifoldTangentSubspace I Z y` is defined
   intrinsically as the linear span of the tangent cone of `Z` in the preferred extended chart at
   `y`. For any `C^r` slice chart (`1 ≤ r`), it equals `ker (snd ∘ mfderiv e y)`
   (`Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv`) and has dimension `d`
   (`Manifold.IsEmbeddedSubmanifold.finrank_submanifoldTangentSubspace`).
3. **Local submersion and regular level sets**: for `1 ≤ r`, embedded submanifolds are precisely
   the local zero loci of `C^r` submersions (`Manifold.isEmbeddedSubmanifold_iff_local_submersion`).
   In particular, regular fibers `f ⁻¹' {c}` over interior points `c` of a `C^r` map `f : M → N`
   are embedded submanifolds of dimension `finrank ℝ E - finrank ℝ F` with tangent space
   `ker (mfderiv I J f y)` (`Manifold.isEmbeddedSubmanifold_preimage_regularValue`,
   `Manifold.submanifoldTangentSubspace_preimage_regularValue`).
4. **Canonical constructions and induced manifold structure**: empty set, open subsets, whole
   manifold, singletons, regularity monotonicity, open intersections, finite products with product
   tangent spaces, `k`-fold diagonals (`k ≥ 1`), discreteness and countability in dimension `0`,
   local closedness, induced `C^r` manifold structures via
   `TauCeti.isManifold_linearSliceChartedSpace` and
   `TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace`, and `[Nontrivial]` positive and
   negative witnesses on `ℝ`.

## Main declarations

- `Manifold.IsEmbeddedSubmanifold`, `Manifold.isEmbeddedSubmanifold_def`,
  `Manifold.isEmbeddedSubmanifold_iff`, `Manifold.isEmbeddedSubmanifold_iff_of_finrank`.
- `Manifold.submanifoldTangentSubspace`, `Manifold.submanifoldTangentSubspace_def`,
  `Manifold.submanifoldTangentSubspace_eq_span_mtangentConeAt`,
  `Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv`,
  `Manifold.IsEmbeddedSubmanifold.finrank_submanifoldTangentSubspace`.
- `Manifold.IsEmbeddedSubmanifold.exists_local_submersion`,
  `Manifold.isEmbeddedSubmanifold_of_local_submersion`,
  `Manifold.isEmbeddedSubmanifold_iff_local_submersion`,
  `Manifold.isEmbeddedSubmanifold_preimage_regularValue`,
  `Manifold.submanifoldTangentSubspace_preimage_regularValue`.
- `Manifold.isEmbeddedSubmanifold_empty`, `Manifold.isEmbeddedSubmanifold_isOpen`,
  `Manifold.isEmbeddedSubmanifold_univ`, `Manifold.isEmbeddedSubmanifold_singleton`,
  `Manifold.isEmbeddedSubmanifold_mono_regularity`,
  `Manifold.isEmbeddedSubmanifold_inter_isOpen`, `Manifold.isEmbeddedSubmanifold_prod`,
  `Manifold.submanifoldTangentSubspace_prod`, `Manifold.isEmbeddedSubmanifold_diagonal`,
  `Manifold.IsEmbeddedSubmanifold.countable_of_dim_zero`,
  `Manifold.IsEmbeddedSubmanifold.isLocallyClosed`,
  `Manifold.IsEmbeddedSubmanifold.exists_inducedManifold`,
  `Manifold.IsEmbeddedSubmanifold.exists_inducedManifold_smoothEmbedding`.
- `Manifold.isEmbeddedSubmanifold_singleton_zero_real`,
  `Manifold.not_isEmbeddedSubmanifold_Ici_one`,
  `Manifold.not_isEmbeddedSubmanifold_Ici_zero`,
  `Manifold.not_isEmbeddedSubmanifold_Ici`.
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Core definitions: embedded submanifolds and intrinsic tangent subspaces -/

section Defs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A subset `Z` of a charted real manifold `(M, I)` is a `d`-dimensional `C^r` embedded
submanifold if `d ≤ finrank ℝ E` and every `y ∈ Z` admits a `C^r` chart with `C^r` inverse into
`(Fin d → ℝ) × (Fin (finrank ℝ E - d) → ℝ)` flattening `Z` onto the standard zero slice
`Set.univ ×ˢ {0}`. -/
def IsEmbeddedSubmanifold (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (d : ℕ) (Z : Set M) : Prop :=
  d ≤ Module.finrank ℝ E ∧
    ∀ y ∈ Z,
      ∃ e : OpenPartialHomeomorph M ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)),
        y ∈ e.source ∧
        TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))) Z ∧
        ContMDiffOn I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) r e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I r e.symm e.target

/-- Unfolding characterization of `Manifold.IsEmbeddedSubmanifold`. -/
theorem isEmbeddedSubmanifold_def (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (d : ℕ) (Z : Set M) :
    IsEmbeddedSubmanifold I r d Z ↔
      d ≤ Module.finrank ℝ E ∧
        ∀ y ∈ Z,
          ∃ e : OpenPartialHomeomorph M ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)),
            y ∈ e.source ∧
            TauCeti.IsSliceChart e
              (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))) Z ∧
            ContMDiffOn I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) r e e.source ∧
            ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I r
              e.symm e.target :=
  Iff.rfl

/-- Pointwise coordinate-vanishing characterization of `Manifold.IsEmbeddedSubmanifold`. -/
theorem isEmbeddedSubmanifold_iff (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (d : ℕ) (Z : Set M) :
    IsEmbeddedSubmanifold I r d Z ↔
      d ≤ Module.finrank ℝ E ∧
        ∀ y ∈ Z,
          ∃ e : OpenPartialHomeomorph M ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)),
            y ∈ e.source ∧
            (∀ z ∈ e.source, z ∈ Z ↔ (e z).2 = 0) ∧
            ContMDiffOn I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) r e e.source ∧
            ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I r
              e.symm e.target := by
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ exists_congr fun e ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [TauCeti.isSliceChart_iff]
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and]

/-- The intrinsic tangent subspace of a subset `Z ⊆ M` at `y : M`, defined as the linear span of
the tangent cone of the image of `Z` in the preferred extended chart at `y`. -/
noncomputable def submanifoldTangentSubspace (I : ModelWithCorners ℝ E H) (Z : Set M) (y : M) :
    Submodule ℝ (TangentSpace I y) :=
  Submodule.span ℝ
    (tangentConeAt ℝ (extChartAt I y '' (Z ∩ (extChartAt I y).source)) (extChartAt I y y))

/-- Defining formula for `Manifold.submanifoldTangentSubspace`. -/
theorem submanifoldTangentSubspace_def (I : ModelWithCorners ℝ E H) (Z : Set M) (y : M) :
    submanifoldTangentSubspace I Z y =
      Submodule.span ℝ
        (tangentConeAt ℝ (extChartAt I y '' (Z ∩ (extChartAt I y).source)) (extChartAt I y y)) := by
  rfl

/-- `Manifold.submanifoldTangentSubspace` coincides with the linear span of
`TauCeti.mtangentConeAt`. -/
theorem submanifoldTangentSubspace_eq_span_mtangentConeAt (I : ModelWithCorners ℝ E H)
    (Z : Set M) (y : M) :
    submanifoldTangentSubspace I Z y = Submodule.span ℝ (TauCeti.mtangentConeAt I Z y) := by
  rw [submanifoldTangentSubspace_def, TauCeti.mtangentConeAt_def]
  congr 1
  have hU : I.symm ⁻¹' (chartAt H y).target ∈ 𝓝 (extChartAt I y y) :=
    ((chartAt H y).open_target.preimage I.continuous_symm).mem_nhds <| by
      simpa only [mem_preimage, extChartAt_coe, Function.comp_apply, I.left_inv] using
        mem_chart_target H y
  have hset : extChartAt I y '' (Z ∩ (extChartAt I y).source) =
      ((extChartAt I y).symm ⁻¹' Z ∩ range I) ∩ (I.symm ⁻¹' (chartAt H y).target) := by
    ext w
    constructor
    · rintro ⟨z, ⟨hzZ, hzsrc⟩, rfl⟩
      have hwt := (extChartAt I y).map_source hzsrc
      rw [extChartAt_target] at hwt
      exact ⟨⟨by rwa [mem_preimage, (extChartAt I y).left_inv hzsrc], hwt.2⟩, hwt.1⟩
    · rintro ⟨⟨hwZ, hwr⟩, hwt⟩
      have hwt' : w ∈ (extChartAt I y).target := by rw [extChartAt_target]; exact ⟨hwt, hwr⟩
      exact ⟨(extChartAt I y).symm w, ⟨hwZ, (extChartAt I y).map_target hwt'⟩,
        (extChartAt I y).right_inv hwt'⟩
  rw [hset, tangentConeAt_inter_nhds hU]

/-- Monotonicity of `Manifold.submanifoldTangentSubspace` with respect to set inclusion. -/
theorem submanifoldTangentSubspace_mono {I : ModelWithCorners ℝ E H} {Z₁ Z₂ : Set M}
    (hZ : Z₁ ⊆ Z₂) (y : M) :
    submanifoldTangentSubspace I Z₁ y ≤ submanifoldTangentSubspace I Z₂ y :=
  Submodule.span_mono (tangentConeAt_mono (image_mono (inter_subset_inter_left _ hZ)))

end Defs

/-! ### Internal chart-transport helpers and model-space independence -/

section SliceTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiffOn_transHomeomorph_symm {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {r : ℕ∞ω} {e : OpenPartialHomeomorph M A} (L : A ≃ₜ B)
    (he : ContMDiffOn 𝓘(ℝ, A) I r e.symm e.target) (hL : ContDiff ℝ r L.symm) :
    ContMDiffOn 𝓘(ℝ, B) I r (e.transHomeomorph L).symm (e.transHomeomorph L).target := by
  have hfun : (⇑(e.transHomeomorph L).symm : B → M) = e.symm ∘ L.symm := funext fun w ↦ by
    simp only [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply]
  rw [hfun]
  exact he.comp hL.contMDiff.contMDiffOn fun w hw ↦ by
    simpa only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage] using hw

private theorem contMDiffOn_transHomeomorph {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {r : ℕ∞ω} {e : OpenPartialHomeomorph M A} (L : A ≃ₜ B)
    (he : ContMDiffOn I 𝓘(ℝ, A) r e e.source) (hL : ContDiff ℝ r L) :
    ContMDiffOn I 𝓘(ℝ, B) r (e.transHomeomorph L) (e.transHomeomorph L).source := by
  have hfun : (⇑(e.transHomeomorph L) : M → B) = L ∘ e := funext fun z ↦ by
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply]
  rw [hfun, OpenPartialHomeomorph.transHomeomorph_source]
  exact hL.contMDiff.comp_contMDiffOn he

private theorem exists_sliceChart_trans_cle {F G F' G' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {r : ℕ∞ω} {Z : Set M} {y : M} (Φ : F ≃L[ℝ] F') (Ψ : G ≃L[ℝ] G')
    {e : OpenPartialHomeomorph M (F × G)} (hy : y ∈ e.source)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z)
    (he : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target) :
    ∃ e' : OpenPartialHomeomorph M (F' × G'),
      y ∈ e'.source ∧ TauCeti.IsSliceChart e' (Set.univ ×ˢ ({0} : Set G')) Z ∧
      ContMDiffOn I 𝓘(ℝ, F' × G') r e' e'.source ∧
      ContMDiffOn 𝓘(ℝ, F' × G') I r e'.symm e'.target := by
  let L : (F × G) ≃L[ℝ] (F' × G') := Φ.prodCongr Ψ
  let e' : OpenPartialHomeomorph M (F' × G') := e.transHomeomorph L.toHomeomorph
  refine ⟨e', by simpa only [e', OpenPartialHomeomorph.transHomeomorph_source] using hy, ?_,
    contMDiffOn_transHomeomorph L.toHomeomorph he L.contDiff,
    contMDiffOn_transHomeomorph_symm L.toHomeomorph hesymm L.symm.contDiff⟩
  refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
  rw [OpenPartialHomeomorph.transHomeomorph_source] at hz
  rw [hslice.mem_iff hz]
  simp only [e', L, OpenPartialHomeomorph.transHomeomorph_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_apply,
    ContinuousLinearEquiv.prodCongr_apply, mem_prod, mem_univ,
    mem_singleton_iff, true_and, map_eq_zero_iff Ψ Ψ.injective]

/-- Construct a `C^r` embedded submanifold of dimension `d` from slice charts into any fixed
finite-dimensional product `F × G` with `finrank ℝ F = d` and
`finrank ℝ F + finrank ℝ G = finrank ℝ E`. -/
theorem isEmbeddedSubmanifold_of_sliceCharts
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {r : ℕ∞ω} {d : ℕ} {Z : Set M} (hd : Module.finrank ℝ F = d)
    (hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E)
    (hcharts : ∀ y ∈ Z,
      ∃ e : OpenPartialHomeomorph M (F × G),
        y ∈ e.source ∧ TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z ∧
        ContMDiffOn I 𝓘(ℝ, F × G) r e e.source ∧
        ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target) :
    IsEmbeddedSubmanifold I r d Z := by
  have hdle : d ≤ Module.finrank ℝ E := by omega
  have hG : Module.finrank ℝ G = Module.finrank ℝ E - d := by omega
  let Φ : F ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofFinrankEq F (Fin d → ℝ)
      (by rw [hd, Module.finrank_fin_fun])).toContinuousLinearEquiv
  let Ψ : G ≃L[ℝ] (Fin (Module.finrank ℝ E - d) → ℝ) :=
    (LinearEquiv.ofFinrankEq G (Fin (Module.finrank ℝ E - d) → ℝ)
      (by rw [hG, Module.finrank_fin_fun])).toContinuousLinearEquiv
  refine ⟨hdle, fun y hy ↦ ?_⟩
  obtain ⟨e, hy', hslice, he, hesymm⟩ := hcharts y hy
  exact exists_sliceChart_trans_cle Φ Ψ hy' hslice he hesymm

/-- Equivalence of `Manifold.IsEmbeddedSubmanifold` with slice charts into any finite-dimensional
product `F × G` satisfying `finrank ℝ F = d` and `finrank ℝ F + finrank ℝ G = finrank ℝ E`. -/
theorem isEmbeddedSubmanifold_iff_of_finrank
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {r : ℕ∞ω} {d : ℕ} {Z : Set M} (hd : Module.finrank ℝ F = d)
    (hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E) :
    IsEmbeddedSubmanifold I r d Z ↔
      ∀ y ∈ Z,
        ∃ e : OpenPartialHomeomorph M (F × G),
          y ∈ e.source ∧ TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z ∧
          ContMDiffOn I 𝓘(ℝ, F × G) r e e.source ∧
          ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target := by
  constructor
  · intro hZ y hy
    have hG : Module.finrank ℝ G = Module.finrank ℝ E - d := by omega
    let Φ : (Fin d → ℝ) ≃L[ℝ] F :=
      (LinearEquiv.ofFinrankEq (Fin d → ℝ) F
        (by rw [hd, Module.finrank_fin_fun])).toContinuousLinearEquiv
    let Ψ : (Fin (Module.finrank ℝ E - d) → ℝ) ≃L[ℝ] G :=
      (LinearEquiv.ofFinrankEq (Fin (Module.finrank ℝ E - d) → ℝ) G
        (by rw [hG, Module.finrank_fin_fun])).toContinuousLinearEquiv
    obtain ⟨e, hy', hslice, he, hesymm⟩ := hZ.2 y hy
    exact exists_sliceChart_trans_cle Φ Ψ hy' hslice he hesymm
  · exact isEmbeddedSubmanifold_of_sliceCharts hd hdim

end SliceTransport

/-! ### Intrinsic tangent subspace in `C^r` slice charts -/

section TangentSubspace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

private noncomputable def boundarylessExtChart (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (y : M) : OpenPartialHomeomorph M E :=
  (chartAt H y).transHomeomorph I.toHomeomorph

private theorem boundarylessExtChart_source (y : M) :
    (boundarylessExtChart I y).source = (extChartAt I y).source := by
  rw [boundarylessExtChart, OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source]

private theorem boundarylessExtChart_target (y : M) :
    (boundarylessExtChart I y).target = (extChartAt I y).target := by
  ext w
  simp only [boundarylessExtChart, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
    ModelWithCorners.toHomeomorph_symm_apply, extChartAt_target, I.range_eq_univ, mem_inter_iff,
    mem_univ, and_true]

private theorem isInvertible_mfderiv_of_sliceChart {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {e : OpenPartialHomeomorph M (F × G)} {y : M} (hy : y ∈ e.source)
    (he : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target) :
    ∃ A : E ≃L[ℝ] (F × G),
      HasFDerivAt ((boundarylessExtChart I y).symm.trans e) (A : E →L[ℝ] F × G)
        (extChartAt I y y) ∧
      ∀ v : E, (mfderiv I 𝓘(ℝ, F × G) e y) v = A v := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have : IsManifold I 1 M := .of_le hr
  let φ := boundarylessExtChart I y
  let ψ : OpenPartialHomeomorph E (F × G) := φ.symm.trans e
  have hleft_y : φ.symm (extChartAt I y y) = y :=
    (extChartAt I y).left_inv (mem_extChartAt_source y)
  have hyψ : extChartAt I y y ∈ ψ.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      boundarylessExtChart_target]
    exact ⟨mem_extChartAt_target y, by simpa only [mem_preimage, hleft_y] using hy⟩
  have hψ_diff : DifferentiableAt ℝ ψ (extChartAt I y y) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I r (extChartAt I y).symm (extChartAt I y y) :=
      (contMDiffOn_extChartAt_symm (I := I) (x := y)).contMDiffAt
        ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
    have h2 : ContMDiffAt I 𝓘(ℝ, F × G) r e y := he.contMDiffAt (e.open_source.mem_nhds hy)
    have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F × G) r (e ∘ (extChartAt I y).symm)
        (extChartAt I y y) :=
      (by rwa [(extChartAt I y).left_inv (mem_extChartAt_source y)] :
        ContMDiffAt I 𝓘(ℝ, F × G) r e ((extChartAt I y).symm (extChartAt I y y))).comp _ h1
    exact (contMDiffAt_iff_contDiffAt.1 hcomp).differentiableAt hr0
  have hψsymm_diff : DifferentiableAt ℝ ψ.symm (ψ (extChartAt I y y)) := by
    have hey : ψ (extChartAt I y y) = e y := by
      change e (φ.symm (extChartAt I y y)) = e y; rw [hleft_y]
    rw [hey]
    have h1 : ContMDiffAt 𝓘(ℝ, F × G) I r e.symm (e y) :=
      hesymm.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))
    have h2 : ContMDiffAt I 𝓘(ℝ, E) r (extChartAt I y) (e.symm (e y)) := by
      rw [e.left_inv hy]; exact contMDiffAt_extChartAt
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp (e y) h1)).differentiableAt hr0
  obtain ⟨A, hA⟩ := ψ.exists_hasFDerivAt_of_chart hyψ hψ_diff hψsymm_diff
  have he_mdiff : MDifferentiableAt I 𝓘(ℝ, F × G) e y :=
    (he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt hr0
  have hw := he_mdiff.hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at hw
  have hEq := hw.unique hA
  exact ⟨A, hA, fun v ↦ DFunLike.congr_fun hEq v⟩

/-- For any `C^r` slice chart (`1 ≤ r`) flattening `Z` onto `F × {0}` near `y ∈ Z`, the intrinsic
tangent subspace `Manifold.submanifoldTangentSubspace I Z y` is the kernel of the transverse
differential `snd ∘ mfderiv e y`. -/
theorem submanifoldTangentSubspace_eq_ker_snd_mfderiv {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {Z : Set M} {y : M} {e : OpenPartialHomeomorph M (F × G)}
    (hy : y ∈ e.source) (hyZ : y ∈ Z)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z)
    (he : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target) :
    submanifoldTangentSubspace I Z y =
      LinearMap.ker ((ContinuousLinearMap.snd ℝ F G).comp
        (mfderiv I 𝓘(ℝ, F × G) e y)).toLinearMap := by
  obtain ⟨A, hA, hmf⟩ := isInvertible_mfderiv_of_sliceChart hr hy he hesymm
  let φ := boundarylessExtChart I y
  let ψ : OpenPartialHomeomorph E (F × G) := φ.symm.trans e
  let L : Submodule ℝ (F × G) := LinearMap.ker (ContinuousLinearMap.snd ℝ F G).toLinearMap
  have hL_coe : (L : Set (F × G)) = Set.univ ×ˢ ({0} : Set G) := by ext p; simp [L]
  have hL_closed : IsClosed (L : Set (F × G)) := (ContinuousLinearMap.snd ℝ F G).isClosed_ker
  have hψ_slice : TauCeti.IsSliceChart ψ (L : Set (F × G))
      (extChartAt I y '' (Z ∩ (extChartAt I y).source)) := by
    rw [hL_coe]
    refine TauCeti.isSliceChart_iff.2 fun w hw ↦ ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      boundarylessExtChart_target] at hw
    have hw_iff : w ∈ extChartAt I y '' (Z ∩ (extChartAt I y).source) ↔
        (extChartAt I y).symm w ∈ Z :=
      ⟨by rintro ⟨z, ⟨hzZ, hzsrc⟩, rfl⟩; rwa [(extChartAt I y).left_inv hzsrc],
       fun hwZ ↦ ⟨(extChartAt I y).symm w, ⟨hwZ, (extChartAt I y).map_target hw.1⟩,
         (extChartAt I y).right_inv hw.1⟩⟩
    rw [hw_iff]; exact hslice.mem_iff hw.2
  have hleft_y : φ.symm (extChartAt I y y) = y :=
    (extChartAt I y).left_inv (mem_extChartAt_source y)
  have hyψ : extChartAt I y y ∈ ψ.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      boundarylessExtChart_target]
    exact ⟨mem_extChartAt_target y, by simpa only [mem_preimage, hleft_y] using hy⟩
  have hy_img : extChartAt I y y ∈ extChartAt I y '' (Z ∩ (extChartAt I y).source) :=
    mem_image_of_mem _ ⟨hyZ, mem_extChartAt_source y⟩
  rw [submanifoldTangentSubspace_def, hψ_slice.span_tangentConeAt_eq_comap hL_closed hyψ hy_img hA]
  ext v
  change (A v).2 = 0 ↔ ((mfderiv I 𝓘(ℝ, F × G) e y) v).2 = 0
  rw [hmf v]

/-- The intrinsic tangent subspace of a set flattened by a `C^r` slice chart (`1 ≤ r`) into
`F × G` has dimension `finrank ℝ F`. -/
theorem finrank_submanifoldTangentSubspace_of_sliceChart {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {Z : Set M} {y : M} {e : OpenPartialHomeomorph M (F × G)}
    (hy : y ∈ e.source) (hyZ : y ∈ Z)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z)
    (he : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target) :
    Module.finrank ℝ (submanifoldTangentSubspace I Z y) = Module.finrank ℝ F := by
  obtain ⟨A, -, hmf⟩ := isInvertible_mfderiv_of_sliceChart hr hy he hesymm
  rw [submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hy hyZ hslice he hesymm]
  let K := LinearMap.ker ((ContinuousLinearMap.snd ℝ F G).comp
    (mfderiv I 𝓘(ℝ, F × G) e y)).toLinearMap
  have hmem (v : E) : (v : TangentSpace I y) ∈ K ↔ (A v).2 = 0 := by
    change ((mfderiv I 𝓘(ℝ, F × G) e y) v).2 = 0 ↔ (A v).2 = 0
    rw [hmf v]
  let eF : F ≃ₗ[ℝ] K :=
    { toFun := fun u ↦ ⟨A.symm (u, 0), (hmem _).2 (by simp)⟩
      invFun := fun v ↦ (A (v.val : E)).1
      left_inv := fun u ↦ by simp
      right_inv := fun v ↦ by
        apply Subtype.ext
        change A.symm ((A (v.val : E)).1, 0) = (v.val : E)
        have hv : (A (v.val : E)).2 = 0 := (hmem (v.val : E)).1 v.property
        have hp : ((A (v.val : E)).1, (0 : G)) = A (v.val : E) := Prod.ext rfl hv.symm
        rw [hp]
        exact A.symm_apply_apply (v.val : E)
      map_add' := fun u₁ u₂ ↦ by
        apply Subtype.ext
        change A.symm (u₁ + u₂, 0) = A.symm (u₁, 0) + A.symm (u₂, 0)
        rw [← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun c u ↦ by
        apply Subtype.ext
        change A.symm (c • u, 0) = c • A.symm (u, 0)
        rw [← map_smul, Prod.smul_mk, smul_zero] }
  exact eF.finrank_eq.symm

/-- At every point `y ∈ Z` of a `d`-dimensional `C^r` embedded submanifold (`1 ≤ r`), the intrinsic
tangent subspace has dimension `d`. -/
theorem IsEmbeddedSubmanifold.finrank_submanifoldTangentSubspace {r : ℕ∞ω} [IsManifold I r M]
    (hr : 1 ≤ r) {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) {y : M} (hy : y ∈ Z) :
    Module.finrank ℝ (submanifoldTangentSubspace I Z y) = d := by
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := hZ.2 y hy
  simpa only [Module.finrank_fin_fun] using
    finrank_submanifoldTangentSubspace_of_sliceChart hr hysrc hy hslice he hesymm

end TangentSubspace

/-! ### Local `C^r` submersion characterization and regular level sets -/

section SubmersionAndRegularValue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every `d`-dimensional `C^r` embedded submanifold (`1 ≤ r`) is locally cut out near each point
`y ∈ Z` as the zero locus `{z ∈ U | g z = 0}` of a `C^r` map
`g : M → (Fin (finrank ℝ E - d) → ℝ)` whose differential at `y` is surjective with kernel
`submanifoldTangentSubspace I Z y`. -/
theorem IsEmbeddedSubmanifold.exists_local_submersion {r : ℕ∞ω} [IsManifold I r M]
    (hr : 1 ≤ r) {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) {y : M} (hy : y ∈ Z) :
    ∃ (U : Set M) (g : M → (Fin (Module.finrank ℝ E - d) → ℝ)),
      IsOpen U ∧ y ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) r g U ∧
      Z ∩ U = {z ∈ U | g z = 0} ∧
      Surjective (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) g y) ∧
      LinearMap.ker (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) g y).toLinearMap =
        submanifoldTangentSubspace I Z y := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := hZ.2 y hy
  obtain ⟨A, -, hmf⟩ := isInvertible_mfderiv_of_sliceChart hr hysrc he hesymm
  let F := Fin d → ℝ
  let G := Fin (Module.finrank ℝ E - d) → ℝ
  let g : M → G := fun z ↦ (e z).2
  have hg_smooth : ContMDiffOn I 𝓘(ℝ, G) r g e.source :=
    (ContinuousLinearMap.snd ℝ F G).contDiff.contMDiff.comp_contMDiffOn he
  have hg_mfderiv : mfderiv I 𝓘(ℝ, G) g y =
      (ContinuousLinearMap.snd ℝ F G).comp (mfderiv I 𝓘(ℝ, F × G) e y) := by
    have he_mdiff : MDifferentiableAt I 𝓘(ℝ, F × G) e y :=
      (he.contMDiffAt (e.open_source.mem_nhds hysrc)).mdifferentiableAt hr0
    exact ((ContinuousLinearMap.snd ℝ F G).hasMFDerivAt.comp y he_mdiff.hasMFDerivAt).mfderiv
  refine ⟨e.source, g, e.open_source, hysrc, hg_smooth, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, g]
    refine ⟨fun ⟨hzZ, hzsrc⟩ ↦ ⟨hzsrc, ?_⟩, fun ⟨hzsrc, hgz⟩ ↦ ⟨?_, hzsrc⟩⟩
    · simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hslice.mem_iff hzsrc).1 hzZ
    · exact (hslice.mem_iff hzsrc).2 (by simp [hgz])
  · intro w
    refine ⟨A.symm (0, w), ?_⟩
    rw [hg_mfderiv]
    change ((mfderiv I 𝓘(ℝ, F × G) e y) (A.symm (0, w))).2 = w
    rw [hmf, A.apply_symm_apply]
  · rw [hg_mfderiv, submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hysrc hy hslice he hesymm]
    rfl

private theorem exists_sliceChart_of_local_submersion [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {Z U : Set M} {y : M} {g : M → G}
    (hU : IsOpen U) (hyU : y ∈ U) (hyZ : y ∈ Z)
    (hg : ContMDiffOn I 𝓘(ℝ, G) r g U) (hZU : Z ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, G) g y)) :
    ∃ e : OpenPartialHomeomorph M ((Fin (Module.finrank ℝ E - Module.finrank ℝ G) → ℝ) × G),
      y ∈ e.source ∧ TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z ∧
      ContMDiffOn I 𝓘(ℝ, (Fin (Module.finrank ℝ E - Module.finrank ℝ G) → ℝ) × G) r e e.source ∧
      ContMDiffOn 𝓘(ℝ, (Fin (Module.finrank ℝ E - Module.finrank ℝ G) → ℝ) × G) I r
        e.symm e.target ∧
      LinearMap.ker ((ContinuousLinearMap.snd ℝ _ G).comp
        (mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E - Module.finrank ℝ G) → ℝ) × G) e y)).toLinearMap =
        LinearMap.ker (mfderiv I 𝓘(ℝ, G) g y).toLinearMap := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hgy : g y = 0 := (hZU ▸ ⟨hyZ, hyU⟩ : y ∈ {z ∈ U | g z = 0}).2
  have hsub := hg.isSubmersionAtOfComplement_of_surjective_mfderiv hU hyU hr hsurj
  let d := Module.finrank ℝ E - Module.finrank ℝ G
  let F := Fin d → ℝ
  let φ : OpenPartialHomeomorph M E :=
    (hsub.domChart.restrOpen U hU).transHomeomorph I.toHomeomorph
  have hφ_src : φ.source = hsub.domChart.source ∩ U := by
    simp only [φ, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.restrOpen_source]
  let a : G × F := hsub.equiv (hsub.domChart.extend I y)
  let swapAff : E ≃ₜ (F × G) :=
    { toFun := fun u ↦ ((hsub.equiv u).2 - a.2, (hsub.equiv u).1 - a.1)
      invFun := fun p ↦ hsub.equiv.symm (p.2 + a.1, p.1 + a.2)
      left_inv := fun u ↦ by simp
      right_inv := fun p ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e : OpenPartialHomeomorph M (F × G) := φ.transHomeomorph swapAff
  have he_src : e.source = hsub.domChart.source ∩ U := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, hφ_src]
  have hye : y ∈ e.source := by rw [he_src]; exact ⟨hsub.mem_domChart_source, hyU⟩
  have hφ_smooth : ContMDiffOn I 𝓘(ℝ, E) r φ φ.source := by
    rw [hφ_src]
    exact (hsub.domChart.contMDiffOn_extend hsub.domChart_mem_maximalAtlas).mono inter_subset_left
  have hφ_symm_smooth : ContMDiffOn 𝓘(ℝ, E) I r φ.symm φ.target := by
    have hdom := contMDiffOn_extend_symm hsub.domChart_mem_maximalAtlas
    have hsub_t : φ.target ⊆ I '' hsub.domChart.target := by
      intro w hw
      have h1 : φ.symm w ∈ hsub.domChart.source := (hφ_src ▸ φ.map_target hw).1
      exact ⟨hsub.domChart (φ.symm w), hsub.domChart.map_source h1, φ.right_inv hw⟩
    refine (hdom.mono hsub_t).congr fun w hw ↦ ?_
    have h1 : φ.symm w ∈ (hsub.domChart.extend I).source := by
      rw [OpenPartialHomeomorph.extend_source]; exact (hφ_src ▸ φ.map_target hw).1
    have h2 : (hsub.domChart.extend I) (φ.symm w) = w := φ.right_inv hw
    exact ((hsub.domChart.extend I).left_inv h1).symm.trans (congrArg _ h2)
  have hswap_cd : ContDiff ℝ r swapAff :=
    ((contDiff_snd.comp hsub.equiv.contDiff).sub contDiff_const).prodMk
      ((contDiff_fst.comp hsub.equiv.contDiff).sub contDiff_const)
  have hswap_symm_cd : ContDiff ℝ r swapAff.symm :=
    hsub.equiv.symm.contDiff.comp
      ((contDiff_snd.add contDiff_const).prodMk (contDiff_fst.add contDiff_const))
  have he_smooth : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source :=
    contMDiffOn_transHomeomorph swapAff hφ_smooth hswap_cd
  have he_symm_smooth : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target :=
    contMDiffOn_transHomeomorph_symm swapAff hφ_symm_smooth hswap_symm_cd
  have hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [he_src] at hz
    have hmemU : z ∈ Z ↔ g z = 0 := by
      simpa only [mem_inter_iff, mem_ofPred_eq, hz.2, and_true, true_and] using Set.ext_iff.1 hZU z
    rw [hmemU]
    change g z = 0 ↔ ((hsub.equiv (hsub.domChart.extend I z)).2 - a.2,
      (hsub.equiv (hsub.domChart.extend I z)).1 - a.1) ∈ Set.univ ×ˢ ({0} : Set G)
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, sub_eq_zero]
    have ha1 : a.1 = hsub.codChart.extend 𝓘(ℝ, G) (g y) := by
      simpa only [a, IsSubmersionAtOfComplement.projection_apply] using
        (hsub.codChart_extend_apply hsub.mem_domChart_source).symm
    have hgz1 : (hsub.equiv (hsub.domChart.extend I z)).1 =
        hsub.codChart.extend 𝓘(ℝ, G) (g z) := by
      simpa only [IsSubmersionAtOfComplement.projection_apply] using
        (hsub.codChart_extend_apply hz.1).symm
    rw [hgz1, ha1, hgy]
    have hgz_src : g z ∈ hsub.codChart.source := hsub.source_subset_preimage_source hz.1
    have hgy_src : (0 : G) ∈ hsub.codChart.source := by
      rw [← hgy]; exact hsub.source_subset_preimage_source hsub.mem_domChart_source
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.comp_apply,
      id_eq]
    exact ⟨fun h ↦ by rw [h], fun h ↦ hsub.codChart.injOn hgz_src hgy_src h⟩
  have hker : LinearMap.ker ((ContinuousLinearMap.snd ℝ F G).comp
      (mfderiv I 𝓘(ℝ, F × G) e y)).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℝ, G) g y).toLinearMap := by
    have h1 := hsub.mfderiv_extend_comp_mfderiv hr0 hsub.mem_domChart_source
    have hcod_inv :
        (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, G) (hsub.codChart.extend 𝓘(ℝ, G)) (g y)).IsInvertible :=
      isInvertible_mfderiv_extend
        (IsManifold.maximalAtlas_subset_of_le hr hsub.codChart_mem_maximalAtlas)
        (hsub.source_subset_preimage_source hsub.mem_domChart_source)
    have hdom_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (hsub.domChart.extend I) y :=
      (hsub.domChart.contMDiffAt_extend hsub.domChart_mem_maximalAtlas
        hsub.mem_domChart_source).mdifferentiableAt hr0
    have hsnd_mfderiv : (ContinuousLinearMap.snd ℝ F G).comp (mfderiv I 𝓘(ℝ, F × G) e y) =
        hsub.projection.comp (mfderiv I 𝓘(ℝ, E) (hsub.domChart.extend I) y) := by
      have he_mdiff : MDifferentiableAt I 𝓘(ℝ, F × G) e y :=
        (he_smooth.contMDiffAt (e.open_source.mem_nhds hye)).mdifferentiableAt hr0
      have he_snd_eq : (fun z ↦ (e z).2) =
          (fun w : G ↦ w - a.1) ∘ hsub.projection ∘ (hsub.domChart.extend I) := by
        funext z
        change (hsub.equiv (hsub.domChart.extend I z)).1 - a.1 =
          hsub.projection (hsub.domChart.extend I z) - a.1
        rw [IsSubmersionAtOfComplement.projection_apply]
      have hleft : HasMFDerivAt I 𝓘(ℝ, G)
          ((fun w : G ↦ w - a.1) ∘ hsub.projection ∘ (hsub.domChart.extend I)) y
          ((ContinuousLinearMap.snd ℝ F G).comp (mfderiv I 𝓘(ℝ, F × G) e y)) := by
        rw [← he_snd_eq]
        exact (ContinuousLinearMap.snd ℝ F G).hasMFDerivAt.comp y he_mdiff.hasMFDerivAt
      have hsub_tr : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, G) (fun w : G ↦ w - a.1)
          (hsub.projection (hsub.domChart.extend I y)) (ContinuousLinearMap.id ℝ G) :=
        ((hasFDerivAt_id _).sub_const a.1).hasMFDerivAt
      have hright := hsub_tr.comp y
        (hsub.projection.hasMFDerivAt.comp y hdom_mdiff.hasMFDerivAt)
      have huniq := hasMFDerivAt_unique hleft hright
      ext v
      exact DFunLike.congr_fun huniq v
    rw [hsnd_mfderiv, ← h1]
    obtain ⟨B, hB⟩ := hcod_inv
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hB]
    exact map_eq_zero_iff B B.injective
  exact ⟨e, hye, hslice, he_smooth, he_symm_smooth, hker⟩

/-- If `Z` is locally cut out near `y ∈ Z` as `{z ∈ U | g z = 0}` by a `C^r` local submersion
`g : M → G` (`1 ≤ r`) into a finite-dimensional real normed space `G`, then the intrinsic tangent
subspace of `Z` at `y` equals `ker (mfderiv I 𝓘(ℝ, G) g y)`. -/
theorem submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {Z U : Set M} {y : M} {g : M → G}
    (hU : IsOpen U) (hyU : y ∈ U) (hyZ : y ∈ Z)
    (hg : ContMDiffOn I 𝓘(ℝ, G) r g U) (hZU : Z ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, G) g y)) :
    submanifoldTangentSubspace I Z y = LinearMap.ker (mfderiv I 𝓘(ℝ, G) g y).toLinearMap := by
  obtain ⟨e, hye, hslice, he, hesymm, hker⟩ :=
    exists_sliceChart_of_local_submersion hr hU hyU hyZ hg hZU hsurj
  rw [submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hye hyZ hslice he hesymm, hker]

/-- Conversely, a subset `Z` locally cut out near each of its points as the zero locus of a `C^r`
local submersion (`1 ≤ r`) into `Fin (finrank ℝ E - d) → ℝ` is a `d`-dimensional `C^r` embedded
submanifold. -/
theorem isEmbeddedSubmanifold_of_local_submersion [FiniteDimensional ℝ E]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r) {d : ℕ} {Z : Set M}
    (hd : d ≤ Module.finrank ℝ E)
    (hsub : ∀ y ∈ Z,
      ∃ (U : Set M) (g : M → (Fin (Module.finrank ℝ E - d) → ℝ)),
        IsOpen U ∧ y ∈ U ∧
        ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) r g U ∧
        Z ∩ U = {z ∈ U | g z = 0} ∧
        Surjective (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) g y)) :
    IsEmbeddedSubmanifold I r d Z := by
  refine isEmbeddedSubmanifold_of_sliceCharts
    (F := Fin (Module.finrank ℝ E - Module.finrank ℝ (Fin (Module.finrank ℝ E - d) → ℝ)) → ℝ)
    (G := Fin (Module.finrank ℝ E - d) → ℝ)
    (by simp only [Module.finrank_fin_fun]; omega)
    (by simp only [Module.finrank_fin_fun]; omega) fun y hy ↦ ?_
  obtain ⟨U, g, hU, hyU, hg, hZU, hsurj⟩ := hsub y hy
  obtain ⟨e, hye, hslice, he, hesymm, -⟩ :=
    exists_sliceChart_of_local_submersion hr hU hyU hy hg hZU hsurj
  exact ⟨e, hye, hslice, he, hesymm⟩

/-- **Local submersion characterization of embedded submanifolds.** For `1 ≤ r` on a
finite-dimensional boundaryless `C^r` manifold, `Z` is a `d`-dimensional `C^r` embedded
submanifold if and only if `d ≤ finrank ℝ E` and near every `y ∈ Z`, `Z` is cut out as the zero
set of a `C^r` local submersion into `Fin (finrank ℝ E - d) → ℝ`. -/
theorem isEmbeddedSubmanifold_iff_local_submersion [FiniteDimensional ℝ E]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r) {d : ℕ} {Z : Set M} :
    IsEmbeddedSubmanifold I r d Z ↔
      d ≤ Module.finrank ℝ E ∧
        ∀ y ∈ Z,
          ∃ (U : Set M) (g : M → (Fin (Module.finrank ℝ E - d) → ℝ)),
            IsOpen U ∧ y ∈ U ∧
            ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) r g U ∧
            Z ∩ U = {z ∈ U | g z = 0} ∧
            Surjective (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) g y) := by
  constructor
  · intro hZ
    refine ⟨hZ.1, fun y hy ↦ ?_⟩
    obtain ⟨U, g, hU, hyU, hg, hZU, hsurj, -⟩ := hZ.exists_local_submersion hr hy
    exact ⟨U, g, hU, hyU, hg, hZU, hsurj⟩
  · rintro ⟨hd, hsub⟩
    exact isEmbeddedSubmanifold_of_local_submersion hr hd hsub

omit [I.Boundaryless] in
private theorem regularValue_local_submersion
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {r : ℕ∞ω} [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {c : N} (hf : ContMDiff I J r f) (hc : J.IsInteriorPoint c)
    (hreg : TauCeti.IsRegularValue I J f c) :
    ∃ (U : Set M) (g : M → F),
      IsOpen U ∧ ContMDiffOn I 𝓘(ℝ, F) r g U ∧ (f ⁻¹' {c}) ∩ U = {z ∈ U | g z = 0} ∧
      ∀ y ∈ f ⁻¹' {c}, y ∈ U ∧ Surjective (mfderiv I 𝓘(ℝ, F) g y) ∧
        LinearMap.ker (mfderiv I 𝓘(ℝ, F) g y).toLinearMap =
          LinearMap.ker (mfderiv I J f y).toLinearMap := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let φ := TauCeti.extChartPartialDiffeomorph J r c
  have hcφ : c ∈ φ.source := (TauCeti.mem_extChartPartialDiffeomorph_source J r c).2 hc
  let U : Set M := f ⁻¹' φ.source
  let g : M → F := fun z ↦ φ (f z) - φ c
  have hg : ContMDiffOn I 𝓘(ℝ, F) r g U :=
    (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
      (φ.contMDiffOn.comp hf.contMDiffOn fun _ hz ↦ hz)
  have hZU : (f ⁻¹' {c}) ∩ U = {z ∈ U | g z = 0} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, g, sub_eq_zero]
    exact ⟨fun ⟨hfz, hzU⟩ ↦ ⟨hzU, by rw [hfz]⟩,
      fun ⟨hzU, hφz⟩ ↦ ⟨φ.toPartialEquiv.injOn hzU hcφ hφz, hzU⟩⟩
  refine ⟨U, g, φ.open_source.preimage hf.continuous, hg, hZU, fun y hy ↦ ?_⟩
  have hfy : f y = c := hy
  have hfyφ : f y ∈ φ.source := by rwa [hfy]
  have hφ_inv := (φ.isLocalDiffeomorphAt J 𝓘(ℝ, F) r hfyφ).isInvertible_mfderiv hr0
  have hφ_mdiff : MDifferentiableAt J 𝓘(ℝ, F) φ (f y) :=
    (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hfyφ)).mdifferentiableAt hr0
  have htr : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun w : F ↦ w - φ c) (φ (f y))
      (ContinuousLinearMap.id ℝ F) :=
    ((hasFDerivAt_id _).sub_const (φ c)).hasMFDerivAt
  have hderiv : mfderiv I 𝓘(ℝ, F) g y = (mfderiv J 𝓘(ℝ, F) φ (f y)).comp (mfderiv I J f y) := by
    have hcomp :=
      htr.comp y (hφ_mdiff.hasMFDerivAt.comp y ((hf y).mdifferentiableAt hr0).hasMFDerivAt)
    ext v
    exact DFunLike.congr_fun hcomp.mfderiv v
  refine ⟨hfyφ, ?_, ?_⟩
  · rw [hderiv]
    exact hφ_inv.surjective.comp (TauCeti.isRegularPoint_iff.1 (hreg.isRegularPoint hfy))
  · rw [hderiv]
    obtain ⟨B, hB⟩ := hφ_inv
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hB]
    exact map_eq_zero_iff B B.injective

/-- **Regular level set theorem (embedded submanifold form).** If `f : M → N` is a `C^r` map
(`1 ≤ r`) from a finite-dimensional boundaryless `C^r` manifold to a finite-dimensional `C^r`
manifold with `finrank ℝ F ≤ finrank ℝ E`, and `c ∈ N` is an interior regular value of `f`, then
the fiber `f ⁻¹' {c}` is an embedded submanifold of dimension `finrank ℝ E - finrank ℝ F`. -/
theorem isEmbeddedSubmanifold_preimage_regularValue [FiniteDimensional ℝ E]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {c : N} (hf : ContMDiff I J r f) (hc : J.IsInteriorPoint c)
    (hreg : TauCeti.IsRegularValue I J f c) (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E - Module.finrank ℝ F) (f ⁻¹' {c}) := by
  obtain ⟨U, g, hU, hg, hZU, hpt⟩ := regularValue_local_submersion hr hf hc hreg
  refine isEmbeddedSubmanifold_of_sliceCharts
    (F := Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) (G := F)
    (by simp) (by simp; omega) fun y hy ↦ ?_
  obtain ⟨hyU, hsurj, -⟩ := hpt y hy
  obtain ⟨e, hye, hslice, he, hesymm, -⟩ :=
    exists_sliceChart_of_local_submersion hr hU hyU hy hg hZU hsurj
  exact ⟨e, hye, hslice, he, hesymm⟩

/-- At every point `y ∈ f ⁻¹' {c}` of a regular fiber of a `C^r` map `f : M → N` (`1 ≤ r`) over
an interior point `c`, the intrinsic tangent subspace of `f ⁻¹' {c}` at `y` is
`ker (mfderiv I J f y)`. -/
theorem submanifoldTangentSubspace_preimage_regularValue [FiniteDimensional ℝ E]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {c : N} (hf : ContMDiff I J r f) (hc : J.IsInteriorPoint c)
    (hreg : TauCeti.IsRegularValue I J f c) {y : M} (hy : y ∈ f ⁻¹' {c}) :
    submanifoldTangentSubspace I (f ⁻¹' {c}) y = LinearMap.ker (mfderiv I J f y).toLinearMap := by
  obtain ⟨U, g, hU, hg, hZU, hpt⟩ := regularValue_local_submersion hr hf hc hreg
  obtain ⟨hyU, hsurj, hker⟩ := hpt y hy
  rw [submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion hr hU hyU hy hg hZU hsurj, hker]

end SubmersionAndRegularValue

/-! ### Canonical constructions -/

section Constructions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The empty subset is a `d`-dimensional `C^r` embedded submanifold for every
`d ≤ finrank ℝ E`. -/
theorem isEmbeddedSubmanifold_empty (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) {d : ℕ}
    (hd : d ≤ Module.finrank ℝ E) :
    IsEmbeddedSubmanifold I r d (∅ : Set M) :=
  ⟨hd, fun _ h ↦ h.elim⟩

/-- Regularity monotonicity: a `C^r` embedded submanifold is also a `C^{r'}` embedded submanifold
for every `r' ≤ r`. -/
theorem isEmbeddedSubmanifold_mono_regularity {r r' : ℕ∞ω} (hrr' : r' ≤ r) {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I r d Z) :
    IsEmbeddedSubmanifold I r' d Z := by
  refine ⟨hZ.1, fun y hy ↦ ?_⟩
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := hZ.2 y hy
  exact ⟨e, hysrc, hslice, he.of_le hrr', hesymm.of_le hrr'⟩

/-- Intersecting a `d`-dimensional `C^r` embedded submanifold with an open set yields a
`d`-dimensional `C^r` embedded submanifold. -/
theorem isEmbeddedSubmanifold_inter_isOpen {r : ℕ∞ω} {d : ℕ} {Z U : Set M}
    (hZ : IsEmbeddedSubmanifold I r d Z) (hU : IsOpen U) :
    IsEmbeddedSubmanifold I r d (Z ∩ U) := by
  refine ⟨hZ.1, fun y ⟨hyZ, hyU⟩ ↦ ?_⟩
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := hZ.2 y hyZ
  refine ⟨e.restrOpen U hU, ⟨hysrc, hyU⟩, hslice.restrOpen hU,
    he.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left),
    hesymm.mono fun w hw ↦ ?_⟩
  change w ∈ (e.restrOpen U hU).toPartialEquiv.target at hw
  rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
  exact hw.1

/-- Intersecting with an open neighborhood does not change `Manifold.submanifoldTangentSubspace`. -/
theorem submanifoldTangentSubspace_inter_isOpen [I.Boundaryless] {Z U : Set M} (hU : IsOpen U)
    {y : M} (hyU : y ∈ U) :
    submanifoldTangentSubspace I (Z ∩ U) y = submanifoldTangentSubspace I Z y := by
  rw [submanifoldTangentSubspace_def, submanifoldTangentSubspace_def]
  congr 1
  let W : Set E := (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' U
  have hW_open : IsOpen W :=
    (continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y) hU
  have hyW : extChartAt I y y ∈ W :=
    ⟨mem_extChartAt_target y, by
      simpa only [mem_preimage, (extChartAt I y).left_inv (mem_extChartAt_source y)] using hyU⟩
  have hset : extChartAt I y '' ((Z ∩ U) ∩ (extChartAt I y).source) =
      (extChartAt I y '' (Z ∩ (extChartAt I y).source)) ∩ W := by
    ext w
    constructor
    · rintro ⟨z, ⟨⟨hzZ, hzU⟩, hzsrc⟩, rfl⟩
      exact ⟨⟨z, ⟨hzZ, hzsrc⟩, rfl⟩, (extChartAt I y).map_source hzsrc, by
        simpa only [mem_preimage, (extChartAt I y).left_inv hzsrc] using hzU⟩
    · rintro ⟨⟨z, ⟨hzZ, hzsrc⟩, rfl⟩, -, hzU⟩
      exact ⟨z, ⟨⟨hzZ, by
        simpa only [mem_preimage, (extChartAt I y).left_inv hzsrc] using hzU⟩, hzsrc⟩, rfl⟩
  rw [hset, tangentConeAt_inter_nhds (hW_open.mem_nhds hyW)]

/-- Every open subset of a finite-dimensional boundaryless `C^r` manifold is a `C^r` embedded
submanifold of full dimension `finrank ℝ E`. -/
theorem isEmbeddedSubmanifold_isOpen [FiniteDimensional ℝ E] [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I r M] {U : Set M} (hU : IsOpen U) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E) U := by
  refine isEmbeddedSubmanifold_of_sliceCharts (F := E) (G := Fin 0 → ℝ) rfl (by simp)
    fun y hyU ↦ ?_
  let φ : OpenPartialHomeomorph M E := (boundarylessExtChart I y).restrOpen U hU
  let L : E ≃L[ℝ] (E × (Fin 0 → ℝ)) :=
    { toFun := fun u ↦ (u, 0), invFun := Prod.fst, left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  have hφ_src : φ.source = (extChartAt I y).source ∩ U := by
    rw [OpenPartialHomeomorph.restrOpen_source, boundarylessExtChart_source]
  have hφ_smooth : ContMDiffOn I 𝓘(ℝ, E) r φ φ.source := by
    rw [hφ_src, extChartAt_source]
    exact (contMDiffOn_extChartAt (I := I) (x := y)).mono inter_subset_left
  have hφ_symm_smooth : ContMDiffOn 𝓘(ℝ, E) I r φ.symm φ.target := by
    refine (contMDiffOn_extChartAt_symm (I := I) (x := y)).mono fun w hw ↦ ?_
    change w ∈ φ.toPartialEquiv.target at hw
    rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
    have hw' : w ∈ (boundarylessExtChart I y).target := hw.1
    rwa [boundarylessExtChart_target] at hw'
  refine ⟨φ.transHomeomorph L.toHomeomorph, (by
      rw [OpenPartialHomeomorph.transHomeomorph_source, hφ_src]
      exact ⟨mem_extChartAt_source y, hyU⟩),
    ?_, contMDiffOn_transHomeomorph L.toHomeomorph hφ_smooth L.contDiff,
    contMDiffOn_transHomeomorph_symm L.toHomeomorph hφ_symm_smooth L.symm.contDiff⟩
  refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
  rw [OpenPartialHomeomorph.transHomeomorph_source, hφ_src] at hz
  exact iff_of_true hz.2 ⟨mem_univ _, Subsingleton.elim _ _⟩

/-- The whole manifold `Set.univ` is a `C^r` embedded submanifold of full dimension
`finrank ℝ E`. -/
theorem isEmbeddedSubmanifold_univ [FiniteDimensional ℝ E]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (r : ℕ∞ω) [IsManifold I r M] :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E) (Set.univ : Set M) :=
  isEmbeddedSubmanifold_isOpen (I := I) (r := r) isOpen_univ

/-- At every point `y ∈ U` of an open subset `U` of a boundaryless manifold, the intrinsic tangent
subspace is the full tangent space `⊤`. -/
theorem submanifoldTangentSubspace_of_isOpen [I.Boundaryless] {U : Set M} (hU : IsOpen U)
    {y : M} (hyU : y ∈ U) :
    submanifoldTangentSubspace I U y = ⊤ := by
  have h1 : submanifoldTangentSubspace I (Set.univ ∩ U) y =
      submanifoldTangentSubspace I Set.univ y :=
    submanifoldTangentSubspace_inter_isOpen hU hyU
  rw [univ_inter] at h1
  rw [h1, submanifoldTangentSubspace_def]
  have hT : extChartAt I y '' (Set.univ ∩ (extChartAt I y).source) = (extChartAt I y).target := by
    rw [univ_inter]; exact (extChartAt I y).image_source_eq_target
  rw [hT, ← univ_inter (extChartAt I y).target,
    tangentConeAt_inter_nhds ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y)),
    tangentConeAt_univ, Submodule.span_univ]
  rfl

/-- Every singleton `{y}` in a finite-dimensional boundaryless `C^r` manifold is a `0`-dimensional
`C^r` embedded submanifold. No separation assumption on `M` is required. -/
theorem isEmbeddedSubmanifold_singleton [FiniteDimensional ℝ E] [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I r M] (y : M) :
    IsEmbeddedSubmanifold I r 0 ({y} : Set M) := by
  refine isEmbeddedSubmanifold_of_sliceCharts (F := Fin 0 → ℝ) (G := E) (by simp) (by simp)
    fun z hz ↦ ?_
  rcases hz with rfl
  let φ : OpenPartialHomeomorph M E := boundarylessExtChart I z
  let sh : E ≃ₜ ((Fin 0 → ℝ) × E) :=
    { toFun := fun u ↦ (0, u - extChartAt I z z)
      invFun := fun p ↦ p.2 + extChartAt I z z
      left_inv := fun u ↦ by simp
      right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) (by simp)
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hφ_smooth : ContMDiffOn I 𝓘(ℝ, E) r φ φ.source := by
    rw [boundarylessExtChart_source, extChartAt_source]
    exact contMDiffOn_extChartAt (I := I) (x := z)
  have hφ_symm_smooth : ContMDiffOn 𝓘(ℝ, E) I r φ.symm φ.target := by
    rw [boundarylessExtChart_target]
    exact contMDiffOn_extChartAt_symm (I := I) (x := z)
  refine ⟨φ.transHomeomorph sh,
    (by rw [OpenPartialHomeomorph.transHomeomorph_source, boundarylessExtChart_source]
        exact mem_extChartAt_source z),
    ?_, contMDiffOn_transHomeomorph sh hφ_smooth
      (contDiff_const.prodMk (contDiff_id.sub contDiff_const)),
    contMDiffOn_transHomeomorph_symm sh hφ_symm_smooth (contDiff_snd.add contDiff_const)⟩
  refine TauCeti.isSliceChart_iff.2 fun w hw ↦ ?_
  rw [OpenPartialHomeomorph.transHomeomorph_source, boundarylessExtChart_source] at hw
  change w = z ↔ ((0 : Fin 0 → ℝ), extChartAt I z w - extChartAt I z z) ∈
    Set.univ ×ˢ ({0} : Set E)
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, sub_eq_zero]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (extChartAt I z).injOn hw (mem_extChartAt_source z) h⟩

/-- The intrinsic tangent subspace of a singleton `{y}` at `y` is `⊥`. -/
theorem submanifoldTangentSubspace_singleton [FiniteDimensional ℝ E] [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r) (y : M) :
    submanifoldTangentSubspace I ({y} : Set M) y = ⊥ :=
  Submodule.finrank_eq_zero.1 <|
    (isEmbeddedSubmanifold_singleton (I := I) (r := r) y).finrank_submanifoldTangentSubspace hr
      (mem_singleton y)

end Constructions

/-! ### Products and `k`-fold diagonals -/

section ProductsAndDiagonals

private def prodSlicePerm (F₁ G₁ F₂ G₂ : Type*)
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] :
    ((F₁ × G₁) × (F₂ × G₂)) ≃L[ℝ] ((F₁ × F₂) × (G₁ × G₂)) :=
  { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }

private theorem prodSliceChart_spec
    {E₁ H₁ M₁ E₂ H₂ M₂ F₁ G₁ F₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    {r : ℕ∞ω} {Z₁ : Set M₁} {Z₂ : Set M₂}
    {e₁ : OpenPartialHomeomorph M₁ (F₁ × G₁)} {e₂ : OpenPartialHomeomorph M₂ (F₂ × G₂)}
    (hsl₁ : TauCeti.IsSliceChart e₁ (Set.univ ×ˢ ({0} : Set G₁)) Z₁)
    (hsl₂ : TauCeti.IsSliceChart e₂ (Set.univ ×ˢ ({0} : Set G₂)) Z₂)
    (he₁ : ContMDiffOn I₁ 𝓘(ℝ, F₁ × G₁) r e₁ e₁.source)
    (hes₁ : ContMDiffOn 𝓘(ℝ, F₁ × G₁) I₁ r e₁.symm e₁.target)
    (he₂ : ContMDiffOn I₂ 𝓘(ℝ, F₂ × G₂) r e₂ e₂.source)
    (hes₂ : ContMDiffOn 𝓘(ℝ, F₂ × G₂) I₂ r e₂.symm e₂.target) :
    let e := (e₁.prod e₂).transHomeomorph (prodSlicePerm F₁ G₁ F₂ G₂).toHomeomorph
    TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (G₁ × G₂))) (Z₁ ×ˢ Z₂) ∧
    ContMDiffOn (I₁.prod I₂) 𝓘(ℝ, (F₁ × F₂) × (G₁ × G₂)) r e e.source ∧
    ContMDiffOn 𝓘(ℝ, (F₁ × F₂) × (G₁ × G₂)) (I₁.prod I₂) r e.symm e.target := by
  intro e
  have hprod_smooth : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ, (F₁ × G₁) × (F₂ × G₂)) r
      (e₁.prod e₂) (e₁.prod e₂).source := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, OpenPartialHomeomorph.prod_source]
    exact he₁.prodMap he₂
  have hprod_symm : ContMDiffOn 𝓘(ℝ, (F₁ × G₁) × (F₂ × G₂)) (I₁.prod I₂) r
      (e₁.prod e₂).symm (e₁.prod e₂).target := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, OpenPartialHomeomorph.prod_target]
    exact hes₁.prodMap hes₂
  refine ⟨TauCeti.isSliceChart_iff.2 fun ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩ ↦ ?_,
    contMDiffOn_transHomeomorph (prodSlicePerm F₁ G₁ F₂ G₂).toHomeomorph hprod_smooth
      (prodSlicePerm F₁ G₁ F₂ G₂).contDiff,
    contMDiffOn_transHomeomorph_symm (prodSlicePerm F₁ G₁ F₂ G₂).toHomeomorph hprod_symm
      (prodSlicePerm F₁ G₁ F₂ G₂).symm.contDiff⟩
  have h1 := hsl₁.mem_iff hz₁
  have h2 := hsl₂.mem_iff hz₂
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and] at h1 h2
  change (z₁ ∈ Z₁ ∧ z₂ ∈ Z₂) ↔
    (((e₁ z₁).1, (e₂ z₂).1), ((e₁ z₁).2, (e₂ z₂).2)) ∈ Set.univ ×ˢ ({0} : Set (G₁ × G₂))
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, Prod.mk_eq_zero, h1, h2]

/-- A product of `C^r` embedded submanifolds of dimensions `d₁` and `d₂` is a `C^r` embedded
submanifold of dimension `d₁ + d₂` in the product manifold. -/
theorem isEmbeddedSubmanifold_prod
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {r : ℕ∞ω} {d₁ d₂ : ℕ} {Z₁ : Set M₁} {Z₂ : Set M₂}
    (hZ₁ : IsEmbeddedSubmanifold I₁ r d₁ Z₁) (hZ₂ : IsEmbeddedSubmanifold I₂ r d₂ Z₂) :
    IsEmbeddedSubmanifold (I₁.prod I₂) r (d₁ + d₂) (Z₁ ×ˢ Z₂) := by
  have hfin : Module.finrank ℝ (E₁ × E₂) = Module.finrank ℝ E₁ + Module.finrank ℝ E₂ :=
    Module.finrank_prod
  have hd₁ : d₁ ≤ Module.finrank ℝ E₁ := hZ₁.1
  have hd₂ : d₂ ≤ Module.finrank ℝ E₂ := hZ₂.1
  refine isEmbeddedSubmanifold_of_sliceCharts
    (F := (Fin d₁ → ℝ) × (Fin d₂ → ℝ))
    (G := (Fin (Module.finrank ℝ E₁ - d₁) → ℝ) × (Fin (Module.finrank ℝ E₂ - d₂) → ℝ))
    (by simp) (by simp [hfin]; omega) fun ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ↦ ?_
  obtain ⟨e₁, hy₁s, hsl₁, he₁, hes₁⟩ := hZ₁.2 y₁ hy₁
  obtain ⟨e₂, hy₂s, hsl₂, he₂, hes₂⟩ := hZ₂.2 y₂ hy₂
  obtain ⟨hsl, he, hes⟩ := prodSliceChart_spec hsl₁ hsl₂ he₁ hes₁ he₂ hes₂
  exact ⟨(e₁.prod e₂).transHomeomorph (prodSlicePerm _ _ _ _).toHomeomorph,
    (by rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.prod_source]
        exact ⟨hy₁s, hy₂s⟩), hsl, he, hes⟩

/-- The intrinsic tangent subspace of a product of `C^r` embedded submanifolds (`1 ≤ r`) is the
product of their intrinsic tangent subspaces. -/
theorem submanifoldTangentSubspace_prod
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {r : ℕ∞ω} [IsManifold I₁ r M₁] [IsManifold I₂ r M₂] (hr : 1 ≤ r)
    {d₁ d₂ : ℕ} {Z₁ : Set M₁} {Z₂ : Set M₂}
    (hZ₁ : IsEmbeddedSubmanifold I₁ r d₁ Z₁) (hZ₂ : IsEmbeddedSubmanifold I₂ r d₂ Z₂)
    {y₁ : M₁} {y₂ : M₂} (hy₁ : y₁ ∈ Z₁) (hy₂ : y₂ ∈ Z₂) :
    submanifoldTangentSubspace (I₁.prod I₂) (Z₁ ×ˢ Z₂) (y₁, y₂) =
      (submanifoldTangentSubspace I₁ Z₁ y₁).prod (submanifoldTangentSubspace I₂ Z₂ y₂) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let F₁ := Fin d₁ → ℝ
  let G₁ := Fin (Module.finrank ℝ E₁ - d₁) → ℝ
  let F₂ := Fin d₂ → ℝ
  let G₂ := Fin (Module.finrank ℝ E₂ - d₂) → ℝ
  obtain ⟨e₁, hy₁s, hsl₁, he₁, hes₁⟩ := hZ₁.2 y₁ hy₁
  obtain ⟨e₂, hy₂s, hsl₂, he₂, hes₂⟩ := hZ₂.2 y₂ hy₂
  obtain ⟨hslice, he_smooth, hes_smooth⟩ := prodSliceChart_spec hsl₁ hsl₂ he₁ hes₁ he₂ hes₂
  let perm := prodSlicePerm F₁ G₁ F₂ G₂
  let e := (e₁.prod e₂).transHomeomorph perm.toHomeomorph
  have hye : (y₁, y₂) ∈ e.source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.prod_source]
    exact ⟨hy₁s, hy₂s⟩
  rw [submanifoldTangentSubspace_eq_ker_snd_mfderiv (Z := Z₁ ×ˢ Z₂) hr hye ⟨hy₁, hy₂⟩
      hslice he_smooth hes_smooth,
    submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hy₁s hy₁ hsl₁ he₁ hes₁,
    submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hy₂s hy₂ hsl₂ he₂ hes₂]
  have he₁_mdiff : MDifferentiableAt I₁ 𝓘(ℝ, F₁ × G₁) e₁ y₁ :=
    (he₁.contMDiffAt (e₁.open_source.mem_nhds hy₁s)).mdifferentiableAt hr0
  have he₂_mdiff : MDifferentiableAt I₂ 𝓘(ℝ, F₂ × G₂) e₂ y₂ :=
    (he₂.contMDiffAt (e₂.open_source.mem_nhds hy₂s)).mdifferentiableAt hr0
  have hprod_has : HasMFDerivAt (I₁.prod I₂) 𝓘(ℝ, (F₁ × G₁) × (F₂ × G₂)) (e₁.prod e₂) (y₁, y₂)
      ((mfderiv I₁ 𝓘(ℝ, F₁ × G₁) e₁ y₁).prodMap (mfderiv I₂ 𝓘(ℝ, F₂ × G₂) e₂ y₂)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact he₁_mdiff.hasMFDerivAt.prodMap he₂_mdiff.hasMFDerivAt
  have hmf : mfderiv (I₁.prod I₂) 𝓘(ℝ, (F₁ × F₂) × (G₁ × G₂)) e (y₁, y₂) =
      (perm : ((F₁ × G₁) × (F₂ × G₂)) →L[ℝ] ((F₁ × F₂) × (G₁ × G₂))).comp
        ((mfderiv I₁ 𝓘(ℝ, F₁ × G₁) e₁ y₁).prodMap (mfderiv I₂ 𝓘(ℝ, F₂ × G₂) e₂ y₂)) :=
    (perm.toContinuousLinearMap.hasMFDerivAt.comp (y₁, y₂) hprod_has).mfderiv
  rw [hmf]
  ext ⟨v₁, v₂⟩
  change (((mfderiv I₁ 𝓘(ℝ, F₁ × G₁) e₁ y₁) v₁).2, ((mfderiv I₂ 𝓘(ℝ, F₂ × G₂) e₂ y₂) v₂).2) = 0 ↔
    ((mfderiv I₁ 𝓘(ℝ, F₁ × G₁) e₁ y₁) v₁).2 = 0 ∧ ((mfderiv I₂ 𝓘(ℝ, F₂ × G₂) e₂ y₂) v₂).2 = 0
  exact Prod.mk_eq_zero

/-- For every `k ≥ 1`, the `k`-fold diagonal `{y : Fin k → M | ∀ i j, y i = y j}` in the
`k`-fold product manifold `Fin k → M` is a `C^r` embedded submanifold of dimension
`finrank ℝ E` (and codimension `(k - 1) * finrank ℝ E`). -/
theorem isEmbeddedSubmanifold_diagonal
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {r : ℕ∞ω} [IsManifold I r M] {k : ℕ} (hk : 1 ≤ k) :
    IsEmbeddedSubmanifold (ModelWithCorners.pi fun _ : Fin k ↦ I) r (Module.finrank ℝ E)
      {y : Fin k → M | ∀ i j : Fin k, y i = y j} := by
  have hk0 : 0 < k := hk
  have hfin_pi : Module.finrank ℝ (Fin k → E) = k * Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hfin_cod : Module.finrank ℝ (Fin (k - 1) → E) = (k - 1) * Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  refine isEmbeddedSubmanifold_of_sliceCharts (F := E) (G := Fin (k - 1) → E) rfl
    (by rw [hfin_pi, hfin_cod]; cases k with | zero => omega | succ m => simp [Nat.succ_mul]; ring)
    fun y hy ↦ ?_
  let x₀ : M := y ⟨0, hk0⟩
  let φ : OpenPartialHomeomorph (Fin k → M) (Fin k → E) :=
    OpenPartialHomeomorph.pi fun _ : Fin k ↦ boundarylessExtChart I x₀
  let L : (Fin k → E) ≃L[ℝ] (E × (Fin (k - 1) → E)) :=
    { toFun := fun v ↦ (v ⟨0, hk0⟩, fun i : Fin (k - 1) ↦ v ⟨i.val + 1, by omega⟩ - v ⟨0, hk0⟩)
      invFun := fun p j ↦ if h : j.val = 0 then p.1 else p.1 + p.2 ⟨j.val - 1, by omega⟩
      left_inv := fun v ↦ by
        funext j
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, hk0⟩ := Fin.ext hj; simp [hj0]
        · have hjlt : j.val < k := j.isLt
          have hj1 : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
          simp [hj, hj1]
      right_inv := fun ⟨u, w⟩ ↦ by
        refine Prod.ext (by simp) ?_
        funext i
        have hilt : i.val < k - 1 := i.isLt
        simp
      map_add' := fun v w ↦ Prod.ext rfl (funext fun i ↦ by
        change v ⟨i.val + 1, by omega⟩ + w ⟨i.val + 1, by omega⟩ - (v ⟨0, hk0⟩ + w ⟨0, hk0⟩) =
          (v ⟨i.val + 1, by omega⟩ - v ⟨0, hk0⟩) + (w ⟨i.val + 1, by omega⟩ - w ⟨0, hk0⟩); abel)
      map_smul' := fun c v ↦ Prod.ext rfl (funext fun i ↦ by
        change c • v ⟨i.val + 1, by omega⟩ - c • v ⟨0, hk0⟩ =
          c • (v ⟨i.val + 1, by omega⟩ - v ⟨0, hk0⟩); rw [smul_sub])
      continuous_toFun :=
        (continuous_apply (⟨0, hk0⟩ : Fin k)).prodMk
          (continuous_pi fun i ↦ (continuous_apply (⟨i.val + 1, by omega⟩ : Fin k)).sub
            (continuous_apply (⟨0, hk0⟩ : Fin k)))
      continuous_invFun := continuous_pi fun j ↦ by
        by_cases hj : j.val = 0
        · simpa only [dite_eq_left hj] using continuous_fst
        · have hsub : Continuous (fun p : E × (Fin (k - 1) → E) ↦
              p.1 + p.2 ⟨j.val - 1, by omega⟩) :=
            continuous_fst.add ((continuous_apply _).comp continuous_snd)
          simpa only [dite_eq_right hj] using hsub }
  have hφ_src : φ.source = Set.univ.pi fun _ : Fin k ↦ (extChartAt I x₀).source := by
    rw [OpenPartialHomeomorph.pi_toPartialHomeomorph, PartialEquiv.pi_source]
    simp only [boundarylessExtChart_source]
  have hφ_tgt : φ.target = Set.univ.pi fun _ : Fin k ↦ (extChartAt I x₀).target := by
    rw [OpenPartialHomeomorph.pi_toPartialHomeomorph, PartialEquiv.pi_target]
    simp only [boundarylessExtChart_target]
  have hφ_smooth : ContMDiffOn (ModelWithCorners.pi fun _ : Fin k ↦ I) 𝓘(ℝ, Fin k → E) r
      φ φ.source := by
    rw [contMDiffOn_pi_module_iff, hφ_src]
    intro i
    refine (contMDiffOn_extChartAt (I := I) (x := x₀)).comp (contMDiffOn_apply (i := i))
      fun z hz ↦ ?_
    have hzi : z i ∈ (extChartAt I x₀).source := hz i (mem_univ i)
    rwa [extChartAt_source] at hzi
  have hφ_symm_smooth : ContMDiffOn 𝓘(ℝ, Fin k → E) (ModelWithCorners.pi fun _ : Fin k ↦ I) r
      φ.symm φ.target := by
    rw [contMDiffOn_pi_iff, hφ_tgt]
    intro i
    refine (contMDiffOn_extChartAt_symm (I := I) (x := x₀)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) i).contDiff.contMDiff.contMDiffOn
      fun w hw ↦ hw i (mem_univ i)
  refine ⟨φ.transHomeomorph L.toHomeomorph,
    (by rw [OpenPartialHomeomorph.transHomeomorph_source, hφ_src]
        intro i _; rw [hy i ⟨0, hk0⟩]; exact mem_extChartAt_source x₀),
    ?_, contMDiffOn_transHomeomorph L.toHomeomorph hφ_smooth L.contDiff,
    contMDiffOn_transHomeomorph_symm L.toHomeomorph hφ_symm_smooth L.symm.contDiff⟩
  refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
  rw [OpenPartialHomeomorph.transHomeomorph_source, hφ_src] at hz
  change (∀ i j : Fin k, z i = z j) ↔
    (extChartAt I x₀ (z ⟨0, hk0⟩),
      fun i : Fin (k - 1) ↦ extChartAt I x₀ (z ⟨i.val + 1, by omega⟩) -
        extChartAt I x₀ (z ⟨0, hk0⟩)) ∈
      Set.univ ×ˢ ({0} : Set (Fin (k - 1) → E))
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, funext_iff, Pi.zero_apply,
    sub_eq_zero]
  refine ⟨fun h i ↦ by rw [h ⟨i.val + 1, by omega⟩ ⟨0, hk0⟩], fun h i j ↦ ?_⟩
  have hall : ∀ m : Fin k, z m = z ⟨0, hk0⟩ := fun m ↦ by
    by_cases hm : m.val = 0
    · rw [show m = ⟨0, hk0⟩ from Fin.ext hm]
    · have hmlt : m.val < k := m.isLt
      have hm' : (⟨m.val - 1 + 1, by omega⟩ : Fin k) = m := Fin.ext (by dsimp; omega)
      have hstep := h ⟨m.val - 1, by omega⟩
      rw [hm'] at hstep
      exact (extChartAt I x₀).injOn (hz m (mem_univ m)) (hz ⟨0, hk0⟩ (mem_univ _)) hstep
  rw [hall i, hall j]

end ProductsAndDiagonals

/-! ### Topological properties and induced manifold structure -/

section TopologyAndAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every `0`-dimensional `C^r` embedded submanifold is discrete. -/
theorem IsEmbeddedSubmanifold.isDiscrete_of_dim_zero {r : ℕ∞ω} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I r 0 Z) :
    IsDiscrete Z := by
  refine TauCeti.isDiscrete_of_forall_exists_isSliceChart_zero
    (F := (Fin 0 → ℝ) × (Fin (Module.finrank ℝ E - 0) → ℝ)) fun y hy ↦ ?_
  obtain ⟨e, hysrc, hslice, -, -⟩ := hZ.2 y hy
  refine ⟨e, hysrc, ?_⟩
  convert hslice using 1
  ext ⟨u, v⟩
  simp only [mem_singleton_iff, Prod.mk_eq_zero, mem_prod, mem_univ, true_and,
    Subsingleton.elim u (0 : Fin 0 → ℝ)]

/-- Every `0`-dimensional `C^r` embedded submanifold of a second-countable manifold is countable. -/
theorem IsEmbeddedSubmanifold.countable_of_dim_zero [SecondCountableTopology M] {r : ℕ∞ω}
    {Z : Set M} (hZ : IsEmbeddedSubmanifold I r 0 Z) :
    Z.Countable := by
  have : DiscreteTopology Z := isDiscrete_iff_discreteTopology.1 hZ.isDiscrete_of_dim_zero
  exact countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- Every `C^r` embedded submanifold is locally closed in the ambient manifold. -/
theorem IsEmbeddedSubmanifold.isLocallyClosed {r : ℕ∞ω} {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I r d Z) :
    IsLocallyClosed Z := by
  classical
  have hchart : ∀ y : Z, ∃ e : OpenPartialHomeomorph M
      ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)),
      (y : M) ∈ e.source ∧
      TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))) Z :=
    fun y ↦ let ⟨e, hy, hsl, _, _⟩ := hZ.2 y y.property; ⟨e, hy, hsl⟩
  choose e hye hslice using hchart
  refine ⟨⋃ y : Z, (e y).source, closure Z, isOpen_iUnion fun y ↦ (e y).open_source,
    isClosed_closure, ?_⟩
  ext x
  refine ⟨fun hx ↦ ⟨mem_iUnion.2 ⟨⟨x, hx⟩, hye ⟨x, hx⟩⟩, subset_closure hx⟩, fun ⟨hxU, hxcl⟩ ↦ ?_⟩
  obtain ⟨y, hxy⟩ := mem_iUnion.1 hxU
  by_contra hxZ
  obtain ⟨W, hW, hdisj⟩ := (hslice y).exists_mem_nhds_disjoint
    (isClosed_univ.prod isClosed_singleton) hxy hxZ
  obtain ⟨z, hzW, hzZ⟩ := mem_closure_iff_nhds.1 hxcl W hW
  exact Set.disjoint_left.1 hdisj hzW hzZ

/-- Every `d`-dimensional `C^r` embedded submanifold inherits a `C^r` manifold structure modeled on
`Fin d → ℝ` (with its subspace topology) for which the subtype inclusion is `C^r`, built via
`TauCeti.isManifold_linearSliceChartedSpace`. -/
theorem IsEmbeddedSubmanifold.exists_inducedManifold {r : ℕ∞ω} {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I r d Z) :
    ∃ C : ChartedSpace (Fin d → ℝ) Z,
      let _ := C
      IsManifold 𝓘(ℝ, Fin d → ℝ) r Z ∧ ContMDiff 𝓘(ℝ, Fin d → ℝ) I r (Subtype.val : Z → M) := by
  classical
  choose e hcover hslice hs hi using fun y : Z ↦ hZ.2 y y.property
  refine ⟨TauCeti.linearSliceChartedSpace e hslice hcover,
    TauCeti.isManifold_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hs x).contMDiffAt ((e x).open_source.mem_nhds hz))
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover,
    TauCeti.contMDiff_subtypeVal_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover⟩

/-- On a finite-dimensional self-modeled `C^r` manifold `M`, every `d`-dimensional `C^r` embedded
submanifold inherits a `C^r` manifold structure for which `Subtype.val : Z → M` is a `C^r` smooth
embedding, built via `TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace`. -/
theorem IsEmbeddedSubmanifold.exists_inducedManifold_smoothEmbedding [FiniteDimensional ℝ E]
    {r : ℕ∞ω} [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) r M] {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z) :
    ∃ C : ChartedSpace (Fin d → ℝ) Z,
      let _ := C
      IsManifold 𝓘(ℝ, Fin d → ℝ) r Z ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) r (Subtype.val : Z → M) := by
  classical
  choose e hcover hslice hs hi using fun y : Z ↦ hZ.2 y y.property
  have hdim : Module.finrank ℝ ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) =
      Module.finrank ℝ E := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    exact Nat.add_sub_of_le hZ.1
  let A : ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq _ E hdim).toContinuousLinearEquiv
  refine ⟨TauCeti.linearSliceChartedSpace e hslice hcover,
    TauCeti.isManifold_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hs x).contMDiffAt ((e x).open_source.mem_nhds hz))
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover,
    TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e hslice (fun _ ↦ A) hs hi
      hcover⟩

end TopologyAndAtlas

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness: `{0} ⊆ ℝ` is a `0`-dimensional `C^r` embedded submanifold of `ℝ` for every
regularity `r : ℕ∞ω`. -/
theorem isEmbeddedSubmanifold_singleton_zero_real (r : ℕ∞ω) :
    IsEmbeddedSubmanifold 𝓘(ℝ) r 0 ({0} : Set ℝ) :=
  isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ)) (r := r) (0 : ℝ)

/-- Negative witness in dimension `1`: the closed half-line `[0, ∞) ⊆ ℝ` is not a `1`-dimensional
`C^r` embedded submanifold of `ℝ`. -/
theorem not_isEmbeddedSubmanifold_Ici_one (r : ℕ∞ω) :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ) r 1 (Set.Ici (0 : ℝ)) := by
  intro h
  obtain ⟨e, h0src, hslice, -, -⟩ := h.2 0 le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source 0 h0src
  have hneg_src : -(ε / 2) ∈ e.source := hball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hneg_mem : -(ε / 2) ∈ Set.Ici (0 : ℝ) := by
    rw [hslice.mem_iff hneg_src]
    refine ⟨mem_univ _, funext fun i ↦ ?_⟩
    have h0 : Module.finrank ℝ ℝ - 1 = 0 := by simp
    exact Fin.elim0 (h0 ▸ i)
  rw [Set.mem_Ici] at hneg_mem
  linarith

/-- Negative witness in dimension `0`: the closed half-line `[0, ∞) ⊆ ℝ` is not a `0`-dimensional
`C^r` embedded submanifold of `ℝ`. -/
theorem not_isEmbeddedSubmanifold_Ici_zero (r : ℕ∞ω) :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ) r 0 (Set.Ici (0 : ℝ)) := by
  intro h
  obtain ⟨e, h0src, hslice, -, -⟩ := h.2 0 le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source 0 h0src
  have hpos_src : ε / 2 ∈ e.source := hball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have he0 : e 0 = 0 := Prod.ext (Subsingleton.elim _ _) ((hslice.mem_iff h0src).1 le_rfl).2
  have hepos : e (ε / 2) = 0 :=
    Prod.ext (Subsingleton.elim _ _) ((hslice.mem_iff hpos_src).1 (half_pos hε).le).2
  have hEq : ε / 2 = 0 := e.injOn hpos_src h0src (hepos.trans he0.symm)
  linarith

/-- The closed half-line `[0, ∞) ⊆ ℝ` is not a `d`-dimensional `C^r` embedded submanifold of `ℝ`
for any dimension `d : ℕ`. -/
theorem not_isEmbeddedSubmanifold_Ici (r : ℕ∞ω) (d : ℕ) :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ) r d (Set.Ici (0 : ℝ)) := by
  intro h
  have hd : d ≤ 1 := by simpa only [Module.finrank_self] using h.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with rfl | rfl
  · exact not_isEmbeddedSubmanifold_Ici_zero r h
  · exact not_isEmbeddedSubmanifold_Ici_one r h

end Witnesses

end Manifold
