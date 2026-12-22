module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff

import PaperLib.Analysis.Calculus.QuantitativeSard.Federer
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Transversality to Embedded Submanifolds, Defect, Preimages, and Manifold Quantitative Sard

This module develops manifold transversality to embedded submanifolds, the pointwise and global
transversality defect, the transverse preimage submanifold theorem, smooth-embedding induced
manifold structures on boundaryless manifolds, and the manifold Quantitative Sard–Federer theorem:

1. **Transversality and defect**: a map `f : M → N` is transverse to a subset `Z ⊆ N` at `x : M`
   (`Manifold.IsTransverseToSubmanifoldAt I J f Z x`) if `f x ∈ Z` implies
   `LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x) = ⊤`.
   The pointwise defect `Manifold.transversalityDefectAt I J f Z x` measures the codimension of
   this sum inside `TangentSpace J (f x)` when `f x ∈ Z` (and `0` otherwise); its supremum
   `Manifold.transversalityDefect I J f Z` vanishes if and only if `f` is transverse to `Z`.
2. **Transverse preimages**: if `f : M → N` is `C^r` (`1 ≤ r`) between finite-dimensional
   boundaryless `C^r` manifolds and transverse to a `d`-dimensional `C^r` embedded submanifold
   `Z ⊆ N`, then (whenever `finrank ℝ F ≤ finrank ℝ E + d`, in particular whenever `f ⁻¹' Z` is
   nonempty) `f ⁻¹' Z` is a `C^r` embedded submanifold of dimension
   `finrank ℝ E + d - finrank ℝ F` with intrinsic tangent subspace
   `(submanifoldTangentSubspace J Z (f x)).comap (mfderiv I J f x).toLinearMap`.
3. **Induced smooth embeddings**: every `d`-dimensional `C^r` embedded submanifold (`1 ≤ r`) of a
   finite-dimensional boundaryless `C^r` manifold admits an induced `C^r` manifold structure
   modeled on `Fin d → ℝ` for which `Subtype.val` is a `C^r` smooth embedding whose differential
   image equals `submanifoldTangentSubspace`.
4. **Manifold Quantitative Sard–Federer theorem**: chartwise Hausdorff measure zero and
   `TauCeti.IsNullSet` transfer faithfully across open-subset inclusions, and the critical values
   of a `C^r` map (`1 ≤ r : ℕ`) between finite-dimensional boundaryless `C^r` manifolds (with
   Lindelöf source) have chartwise `s`-dimensional Hausdorff measure zero for
   `s ≥ (finrank ℝ F - 1) + (finrank ℝ E - finrank ℝ F + 1) / r` when `finrank ℝ F ≤ finrank ℝ E`,
   and for every `s > finrank ℝ E` in general.

## Main declarations

- `Manifold.IsTransverseToSubmanifoldAt`, `Manifold.isTransverseToSubmanifoldAt_def`,
  `Manifold.isTransverseToSubmanifoldAt_iff`, `Manifold.isTransverseToSubmanifoldAt_of_notMem`,
  `Manifold.IsTransverseToSubmanifoldAt.congr_of_eventuallyEq`,
  `Manifold.isTransverseToSubmanifoldAt_comp_subtypeVal_iff`,
  `Manifold.isTransverseToSubmanifoldAt_singleton_iff`.
- `Manifold.IsTransverseToSubmanifold`, `Manifold.isTransverseToSubmanifold_def`,
  `Manifold.isTransverseToSubmanifold_iff`, `Manifold.isTransverseToSubmanifold_singleton_iff`.
- `Manifold.transversalityDefectAt`, `Manifold.transversalityDefectAt_def`,
  `Manifold.transversalityDefectAt_eq_zero_of_notMem`,
  `Manifold.transversalityDefectAt_eq_zero_iff`,
  `Manifold.transversalityDefectAt_le_finrank`, `Manifold.transversalityDefectAt_comp_subtypeVal`.
- `Manifold.transversalityDefect`, `Manifold.transversalityDefect_def`,
  `Manifold.le_transversalityDefect`, `Manifold.transversalityDefect_le_finrank`,
  `Manifold.transversalityDefect_eq_zero_iff`.
- `Manifold.IsEmbeddedSubmanifold.preimage_of_isTransverseToSubmanifold`,
  `Manifold.IsEmbeddedSubmanifold.preimage_of_isTransverseToSubmanifold_of_nonempty`,
  `Manifold.submanifoldTangentSubspace_preimage_of_isTransverseToSubmanifold`,
  `Manifold.IsEmbeddedSubmanifold.exists_inducedManifold_isSmoothEmbedding`,
  `Manifold.range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace`.
- `Manifold.isChartHausdorffMeasureZero_opens_subtypeVal_image_iff`,
  `Manifold.isNullSet_opens_subtypeVal_image_iff`,
  `Manifold.isChartHausdorffMeasureZero_criticalValues_of_le`,
  `Manifold.isChartHausdorffMeasureZero_range_of_gt_finrank`,
  `Manifold.isChartHausdorffMeasureZero_criticalValues_of_gt_finrank`.
- `Manifold.isTransverseToSubmanifoldAt_id_zero_real`,
  `Manifold.isTransverseToSubmanifold_id_zero_real`,
  `Manifold.not_isTransverseToSubmanifoldAt_sq_zero_real`,
  `Manifold.not_isTransverseToSubmanifold_sq_zero_real`,
  `Manifold.transversalityDefectAt_sq_zero_real`.
-/

public section

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

namespace Manifold

/-! ### Core definitions: transversality and transversality defect -/

section Defs

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  [TopologicalSpace N] [ChartedSpace G N]

/-- A map `f : M → N` is transverse to a subset `Z ⊆ N` at `x : M` if whenever `f x ∈ Z`, the
image of `mfderiv I J f x` and the intrinsic tangent subspace `submanifoldTangentSubspace J Z (f x)`
together span the full tangent space `TangentSpace J (f x)`. -/
def IsTransverseToSubmanifoldAt (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) (x : M) : Prop :=
  f x ∈ Z →
    LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x) = ⊤

/-- Unfolding characterization of `Manifold.IsTransverseToSubmanifoldAt`. -/
theorem isTransverseToSubmanifoldAt_def (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) (x : M) :
    IsTransverseToSubmanifoldAt I J f Z x ↔
      (f x ∈ Z →
        LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x) = ⊤) :=
  Iff.rfl

/-- Elementwise spanning characterization of `Manifold.IsTransverseToSubmanifoldAt`. -/
theorem isTransverseToSubmanifoldAt_iff (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) (x : M) :
    IsTransverseToSubmanifoldAt I J f Z x ↔
      (f x ∈ Z →
        ∀ w : TangentSpace J (f x),
          ∃ v : TangentSpace I x, ∃ u ∈ submanifoldTangentSubspace J Z (f x),
            mfderiv I J f x v + u = w) := by
  rw [isTransverseToSubmanifoldAt_def]
  refine imp_congr_right fun _ ↦ ?_
  rw [Submodule.eq_top_iff']
  refine forall_congr' fun w ↦ ?_
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, u, hu, hvu⟩
    exact ⟨v, u, hu, hvu⟩
  · rintro ⟨v, u, hu, hvu⟩
    exact ⟨mfderiv I J f x v, ⟨v, rfl⟩, u, hu, hvu⟩

/-- A map is vacuously transverse to `Z` at any point `x` whose image does not lie in `Z`. -/
theorem isTransverseToSubmanifoldAt_of_notMem {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} {f : M → N} {Z : Set N} {x : M} (hx : f x ∉ Z) :
    IsTransverseToSubmanifoldAt I J f Z x :=
  fun h ↦ (hx h).elim

/-- Every map is transverse to the empty set at every point. -/
@[simp]
theorem isTransverseToSubmanifoldAt_empty (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (x : M) :
    IsTransverseToSubmanifoldAt I J f (∅ : Set N) x :=
  isTransverseToSubmanifoldAt_of_notMem (notMem_empty _)

/-- A map `f : M → N` is transverse to a subset `Z ⊆ N` if it is transverse to `Z` at every point
`x : M`. -/
def IsTransverseToSubmanifold (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) : Prop :=
  ∀ x : M, IsTransverseToSubmanifoldAt I J f Z x

/-- Unfolding characterization of `Manifold.IsTransverseToSubmanifold`. -/
theorem isTransverseToSubmanifold_def (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) :
    IsTransverseToSubmanifold I J f Z ↔ ∀ x : M, IsTransverseToSubmanifoldAt I J f Z x :=
  Iff.rfl

/-- Pointwise characterization of `Manifold.IsTransverseToSubmanifold`. -/
theorem isTransverseToSubmanifold_iff (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) :
    IsTransverseToSubmanifold I J f Z ↔
      ∀ x : M, f x ∈ Z →
        LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x) = ⊤ :=
  Iff.rfl

/-- Every map is transverse to the empty set. -/
@[simp]
theorem isTransverseToSubmanifold_empty (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) :
    IsTransverseToSubmanifold I J f (∅ : Set N) :=
  fun x ↦ isTransverseToSubmanifoldAt_empty I J f x

/-- The pointwise transversality defect of `f : M → N` with respect to `Z ⊆ N` at `x : M`: the
codimension of `range (mfderiv I J f x) ⊔ submanifoldTangentSubspace J Z (f x)` in `TangentSpace J
(f x)` when `f x ∈ Z`, and `0` when `f x ∉ Z`. -/
noncomputable def transversalityDefectAt (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) (x : M) : ℕ :=
  @ite ℕ (f x ∈ Z) (Classical.propDecidable _)
    (Module.finrank ℝ F -
      Module.finrank ℝ
        ↥(LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x)))
    0

/-- Defining formula for `Manifold.transversalityDefectAt`. -/
theorem transversalityDefectAt_def (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) (x : M) :
    transversalityDefectAt I J f Z x =
      @ite ℕ (f x ∈ Z) (Classical.propDecidable _)
        (Module.finrank ℝ F -
          Module.finrank ℝ
            ↥(LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x)))
        0 := by
  rfl

/-- Evaluation of `Manifold.transversalityDefectAt` at a point mapping into `Z`. -/
theorem transversalityDefectAt_of_mem {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {f : M → N} {Z : Set N} {x : M} (hx : f x ∈ Z) :
    transversalityDefectAt I J f Z x =
      Module.finrank ℝ F -
        Module.finrank ℝ
          ↥(LinearMap.range (mfderiv I J f x).toLinearMap ⊔
            submanifoldTangentSubspace J Z (f x)) := by
  rw [transversalityDefectAt_def]
  simp only [hx, ↓reduceIte]

/-- The transversality defect vanishes outside `f ⁻¹' Z`. -/
theorem transversalityDefectAt_eq_zero_of_notMem {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} {f : M → N} {Z : Set N} {x : M} (hx : f x ∉ Z) :
    transversalityDefectAt I J f Z x = 0 := by
  rw [transversalityDefectAt_def]
  simp only [hx, ↓reduceIte]

/-- The transversality defect with respect to the empty set is zero. -/
@[simp]
theorem transversalityDefectAt_empty (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (x : M) :
    transversalityDefectAt I J f (∅ : Set N) x = 0 :=
  transversalityDefectAt_eq_zero_of_notMem (notMem_empty _)

/-- The global transversality defect of `f : M → N` with respect to `Z ⊆ N`, defined as the
supremum of `Manifold.transversalityDefectAt I J f Z x` over all `x : M`. -/
noncomputable def transversalityDefect (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) : ℕ :=
  sSup {k : ℕ | ∃ x : M, transversalityDefectAt I J f Z x = k}

/-- Defining formula for `Manifold.transversalityDefect`. -/
theorem transversalityDefect_def (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) :
    transversalityDefect I J f Z =
      sSup {k : ℕ | ∃ x : M, transversalityDefectAt I J f Z x = k} := by
  rfl

end Defs

/-! ### Basic API for transversality and defect -/

section BasicAPI

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]

/-- Transversality at `x` depends only on the germ of `f` at `x`. -/
theorem IsTransverseToSubmanifoldAt.congr_of_eventuallyEq {f g : M → N} {Z : Set N} {x : M}
    (hf : IsTransverseToSubmanifoldAt I J f Z x) (hfg : f =ᶠ[𝓝 x] g) :
    IsTransverseToSubmanifoldAt I J g Z x := by
  have hfx : f x = g x := hfg.self_of_nhds
  have hmf : (mfderiv I J f x : E →L[ℝ] F) = (mfderiv I J g x : E →L[ℝ] F) := by
    have heq := hfg.mfderiv_eq (I := I) (I' := J)
    ext v
    exact DFunLike.congr_fun heq v
  have htan : (submanifoldTangentSubspace J Z (f x) : Submodule ℝ F) =
      (submanifoldTangentSubspace J Z (g x) : Submodule ℝ F) := by
    rw [hfx]
  intro hgx
  have hfxZ : f x ∈ Z := by rwa [hfx]
  have hf' : LinearMap.range (mfderiv I J f x : E →L[ℝ] F).toLinearMap ⊔
      (submanifoldTangentSubspace J Z (f x) : Submodule ℝ F) = ⊤ := hf hfxZ
  rwa [hmf, htan] at hf'

/-- Congruence of `Manifold.IsTransverseToSubmanifoldAt` under eventual equality of maps. -/
theorem isTransverseToSubmanifoldAt_congr_of_eventuallyEq {f g : M → N} {Z : Set N} {x : M}
    (hfg : f =ᶠ[𝓝 x] g) :
    IsTransverseToSubmanifoldAt I J f Z x ↔ IsTransverseToSubmanifoldAt I J g Z x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg, fun h ↦ h.congr_of_eventuallyEq hfg.symm⟩

/-- Pointwise transversality defect depends only on the germ of `f` at `x`. -/
theorem transversalityDefectAt_congr_of_eventuallyEq {f g : M → N} {Z : Set N} {x : M}
    (hfg : f =ᶠ[𝓝 x] g) :
    transversalityDefectAt I J f Z x = transversalityDefectAt I J g Z x := by
  have hfx : f x = g x := hfg.self_of_nhds
  have hmf : (mfderiv I J f x : E →L[ℝ] F) = (mfderiv I J g x : E →L[ℝ] F) := by
    have heq := hfg.mfderiv_eq (I := I) (I' := J)
    ext v
    exact DFunLike.congr_fun heq v
  have htan : (submanifoldTangentSubspace J Z (f x) : Submodule ℝ F) =
      (submanifoldTangentSubspace J Z (g x) : Submodule ℝ F) := by
    rw [hfx]
  by_cases hfxZ : f x ∈ Z
  · have hgxZ : g x ∈ Z := by rwa [← hfx]
    rw [transversalityDefectAt_of_mem hfxZ, transversalityDefectAt_of_mem hgxZ]
    change Module.finrank ℝ F -
        Module.finrank ℝ ↥(LinearMap.range (mfderiv I J f x : E →L[ℝ] F).toLinearMap ⊔
          (submanifoldTangentSubspace J Z (f x) : Submodule ℝ F)) =
      Module.finrank ℝ F -
        Module.finrank ℝ ↥(LinearMap.range (mfderiv I J g x : E →L[ℝ] F).toLinearMap ⊔
          (submanifoldTangentSubspace J Z (g x) : Submodule ℝ F))
    rw [hmf, htan]
    rfl
  · have hgxZ : g x ∉ Z := by rwa [← hfx]
    rw [transversalityDefectAt_eq_zero_of_notMem hfxZ,
      transversalityDefectAt_eq_zero_of_notMem hgxZ]

/-- Restricting `f : M → N` to an open subset `U : Opens M` preserves the range of its manifold
derivative at every point of `U`. -/
private theorem range_mfderiv_comp_opens_subtypeVal {U : TopologicalSpace.Opens M} {f : M → N}
    (x : U) :
    LinearMap.range (mfderiv I J (fun y : U ↦ f y.val) x).toLinearMap =
      LinearMap.range (mfderiv I J f x.val).toLinearMap := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := f) (x := x) v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := f) (x := x) v⟩

/-- Restricting a map to an open subset preserves transversality at every point of that subset. -/
theorem isTransverseToSubmanifoldAt_comp_subtypeVal_iff {U : TopologicalSpace.Opens M}
    {f : M → N} {Z : Set N} (x : U) :
    IsTransverseToSubmanifoldAt I J (fun y : U ↦ f y.val) Z x ↔
      IsTransverseToSubmanifoldAt I J f Z x.val := by
  rw [isTransverseToSubmanifoldAt_def, isTransverseToSubmanifoldAt_def,
    range_mfderiv_comp_opens_subtypeVal]

/-- Restricting a transverse map to an open subset yields a transverse map. -/
theorem IsTransverseToSubmanifold.comp_subtypeVal {U : TopologicalSpace.Opens M} {f : M → N}
    {Z : Set N} (hf : IsTransverseToSubmanifold I J f Z) :
    IsTransverseToSubmanifold I J (fun y : U ↦ f y.val) Z :=
  fun x ↦ (isTransverseToSubmanifoldAt_comp_subtypeVal_iff x).2 (hf x.val)

/-- Restricting a map to an open subset preserves its pointwise transversality defect. -/
@[simp]
theorem transversalityDefectAt_comp_subtypeVal {U : TopologicalSpace.Opens M} {f : M → N}
    {Z : Set N} (x : U) :
    transversalityDefectAt I J (fun y : U ↦ f y.val) Z x =
      transversalityDefectAt I J f Z x.val := by
  rw [transversalityDefectAt_def, transversalityDefectAt_def, range_mfderiv_comp_opens_subtypeVal]

/-- The pointwise transversality defect never exceeds the ambient target dimension `finrank ℝ F`. -/
theorem transversalityDefectAt_le_finrank (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) (x : M) :
    transversalityDefectAt I J f Z x ≤ Module.finrank ℝ F := by
  by_cases hx : f x ∈ Z
  · rw [transversalityDefectAt_of_mem hx]
    exact Nat.sub_le _ _
  · rw [transversalityDefectAt_eq_zero_of_notMem hx]
    exact Nat.zero_le _

/-- On a finite-dimensional target manifold, the pointwise transversality defect vanishes at `x`
if and only if `f` is transverse to `Z` at `x`. -/
theorem transversalityDefectAt_eq_zero_iff [FiniteDimensional ℝ F] {f : M → N} {Z : Set N}
    {x : M} :
    transversalityDefectAt I J f Z x = 0 ↔ IsTransverseToSubmanifoldAt I J f Z x := by
  by_cases hx : f x ∈ Z
  · rw [transversalityDefectAt_of_mem hx, isTransverseToSubmanifoldAt_def]
    have hle : Module.finrank ℝ
        ↥(LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x)) ≤
        Module.finrank ℝ F := Submodule.finrank_le _
    rw [Nat.sub_eq_zero_iff_le]
    refine ⟨fun h _ ↦ Submodule.eq_top_iff_finrank_eq.2 (le_antisymm hle h), fun h ↦ ?_⟩
    rw [h hx, finrank_top]
    rfl
  · rw [transversalityDefectAt_eq_zero_of_notMem hx]
    exact ⟨fun _ ↦ isTransverseToSubmanifoldAt_of_notMem hx, fun _ ↦ rfl⟩

/-- On a finite-dimensional target manifold, positive transversality defect is equivalent to failure
of transversality at `x`. -/
theorem transversalityDefectAt_pos_iff [FiniteDimensional ℝ F] {f : M → N} {Z : Set N} {x : M} :
    0 < transversalityDefectAt I J f Z x ↔ ¬ IsTransverseToSubmanifoldAt I J f Z x := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, transversalityDefectAt_eq_zero_iff]

/-- If the transversality defect of `f` with respect to `Z` at `x` is positive, then `f x ∈ Z`. -/
theorem mem_of_transversalityDefectAt_pos {f : M → N} {Z : Set N} {x : M}
    (h : 0 < transversalityDefectAt I J f Z x) :
    f x ∈ Z := by
  by_contra hx
  rw [transversalityDefectAt_eq_zero_of_notMem hx] at h
  exact lt_irrefl 0 h

/-- Enlarging `Z` cannot increase the pointwise transversality defect at points mapping into the
smaller subset. -/
theorem transversalityDefectAt_anti_subset [FiniteDimensional ℝ F] {f : M → N} {Z₁ Z₂ : Set N}
    (hZ : Z₁ ⊆ Z₂) {x : M} (hx : f x ∈ Z₁) :
    transversalityDefectAt I J f Z₂ x ≤ transversalityDefectAt I J f Z₁ x := by
  rw [transversalityDefectAt_of_mem (hZ hx), transversalityDefectAt_of_mem hx]
  exact Nat.sub_le_sub_left
    (Submodule.finrank_mono (sup_le_sup_left (submanifoldTangentSubspace_mono hZ (f x)) _)) _

/-- Every pointwise transversality defect is bounded above by the global transversality defect. -/
theorem le_transversalityDefect (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) (x : M) :
    transversalityDefectAt I J f Z x ≤ transversalityDefect I J f Z := by
  rw [transversalityDefect_def]
  refine le_csSup ⟨Module.finrank ℝ F, ?_⟩ ⟨x, rfl⟩
  rintro k ⟨y, rfl⟩
  exact transversalityDefectAt_le_finrank I J f Z y

/-- The global transversality defect is at most `k` if and only if every pointwise defect is at
most `k`. -/
theorem transversalityDefect_le_iff {f : M → N} {Z : Set N} {k : ℕ} :
    transversalityDefect I J f Z ≤ k ↔ ∀ x : M, transversalityDefectAt I J f Z x ≤ k := by
  constructor
  · intro h x
    exact (le_transversalityDefect I J f Z x).trans h
  · intro h
    rw [transversalityDefect_def]
    rcases isEmpty_or_nonempty M with hE | hNE
    · have hempty : {m : ℕ | ∃ x : M, transversalityDefectAt I J f Z x = m} = ∅ := by
        ext m
        simp
      rw [hempty, sSup_empty]
      exact Nat.zero_le k
    · obtain ⟨x₀⟩ := hNE
      refine csSup_le ⟨transversalityDefectAt I J f Z x₀, ⟨x₀, rfl⟩⟩ ?_
      rintro m ⟨x, rfl⟩
      exact h x

/-- The global transversality defect never exceeds `finrank ℝ F`. -/
theorem transversalityDefect_le_finrank (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (Z : Set N) :
    transversalityDefect I J f Z ≤ Module.finrank ℝ F :=
  transversalityDefect_le_iff.2 (transversalityDefectAt_le_finrank I J f Z)

/-- The global transversality defect with respect to the empty set is zero. -/
@[simp]
theorem transversalityDefect_empty (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) :
    transversalityDefect I J f (∅ : Set N) = 0 :=
  Nat.eq_zero_of_le_zero (transversalityDefect_le_iff.2 fun x ↦ by simp)

/-- On a finite-dimensional target manifold, the global transversality defect vanishes if and only
if `f` is transverse to `Z`. -/
theorem transversalityDefect_eq_zero_iff [FiniteDimensional ℝ F] {f : M → N} {Z : Set N} :
    transversalityDefect I J f Z = 0 ↔ IsTransverseToSubmanifold I J f Z := by
  rw [← Nat.le_zero, transversalityDefect_le_iff, isTransverseToSubmanifold_def]
  refine forall_congr' fun x ↦ ?_
  rw [Nat.le_zero, transversalityDefectAt_eq_zero_iff]

/-- Transversality to a singleton `{y}` in a finite-dimensional boundaryless `C¹` manifold at `x`
is equivalent to `x` being a regular point whenever `f x = y`. -/
theorem isTransverseToSubmanifoldAt_singleton_iff [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J 1 N] {f : M → N} {y : N} {x : M} :
    IsTransverseToSubmanifoldAt I J f ({y} : Set N) x ↔
      (f x = y → TauCeti.IsRegularPoint I J f x) := by
  rw [isTransverseToSubmanifoldAt_def, mem_singleton_iff]
  refine imp_congr_right fun hfx ↦ ?_
  rw [hfx, submanifoldTangentSubspace_singleton (I := J) (r := 1) le_rfl y, sup_bot_eq,
    LinearMap.range_eq_top, TauCeti.isRegularPoint_iff]
  rw [← hfx]
  rfl

/-- Global transversality to a singleton `{y}` in a finite-dimensional boundaryless `C¹` manifold
is equivalent to `y` being a regular value of `f`. -/
theorem isTransverseToSubmanifold_singleton_iff [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J 1 N] {f : M → N} {y : N} :
    IsTransverseToSubmanifold I J f ({y} : Set N) ↔ TauCeti.IsRegularValue I J f y := by
  rw [isTransverseToSubmanifold_def, TauCeti.isRegularValue_iff]
  exact forall_congr' fun _ ↦ isTransverseToSubmanifoldAt_singleton_iff

end BasicAPI

/-! ### Transverse preimage submanifold theorem and induced smooth embeddings -/

section TransversePreimage

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N]

omit [I.Boundaryless] in
/-- Dimension-defect inequality: at a point `x` mapping into a `d`-dimensional `C^r` embedded
submanifold `Z ⊆ N` (`1 ≤ r`),
`finrank ℝ F ≤ finrank ℝ E + d + transversalityDefectAt I J f Z x`. -/
theorem finrank_le_add_add_transversalityDefectAt {r : ℕ∞ω} [IsManifold J r N] (hr : 1 ≤ r)
    {d : ℕ} {f : M → N} {Z : Set N} (hZ : IsEmbeddedSubmanifold J r d Z) {x : M} (hx : f x ∈ Z) :
    Module.finrank ℝ F ≤
      Module.finrank ℝ E + d + transversalityDefectAt I J f Z x := by
  rw [transversalityDefectAt_of_mem hx]
  have hsup_le : Module.finrank ℝ
      ↥(LinearMap.range (mfderiv I J f x).toLinearMap ⊔ submanifoldTangentSubspace J Z (f x)) ≤
      Module.finrank ℝ E + d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (mfderiv I J f x).toLinearMap) (submanifoldTangentSubspace J Z (f x))
    have h2 : Module.finrank ℝ (LinearMap.range (mfderiv I J f x).toLinearMap) ≤
        Module.finrank ℝ E :=
      LinearMap.finrank_range_le (mfderiv I J f x).toLinearMap
    have h3 : Module.finrank ℝ (submanifoldTangentSubspace J Z (f x)) = d :=
      hZ.finrank_submanifoldTangentSubspace hr hx
    omega
  omega

omit [I.Boundaryless] in
/-- At a point `x` where `f` maps into a `d`-dimensional `C^r` embedded submanifold `Z` (`1 ≤ r`)
transversely, `finrank ℝ F ≤ finrank ℝ E + d`. -/
theorem finrank_le_add_of_isTransverseToSubmanifoldAt {r : ℕ∞ω} [IsManifold J r N] (hr : 1 ≤ r)
    {d : ℕ} {f : M → N} {Z : Set N} (hZ : IsEmbeddedSubmanifold J r d Z) {x : M} (hx : f x ∈ Z)
    (htrans : IsTransverseToSubmanifoldAt I J f Z x) :
    Module.finrank ℝ F ≤ Module.finrank ℝ E + d := by
  have h := finrank_le_add_add_transversalityDefectAt (I := I) hr hZ hx
  rw [transversalityDefectAt_eq_zero_iff.2 htrans, add_zero] at h
  exact h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- Helper: given a `C^r` map `f` transverse to `Z` at `x ∈ f ⁻¹' Z`, composing a local
submersion `g` of `Z` at `f x` with `f` yields a local submersion cutting out `f ⁻¹' Z` near `x`
with kernel `(submanifoldTangentSubspace J Z (f x)).comap (mfderiv I J f x).toLinearMap`. -/
private theorem transverse_preimage_local_submersion {r : ℕ∞ω}
    [IsManifold J r N] (hr : 1 ≤ r) {d : ℕ} {f : M → N} {Z : Set N}
    (hf : ContMDiff I J r f) (hZ : IsEmbeddedSubmanifold J r d Z) {x : M} (hx : x ∈ f ⁻¹' Z)
    (htrans : IsTransverseToSubmanifoldAt I J f Z x) :
    ∃ (U : Set M) (h : M → (Fin (Module.finrank ℝ F - d) → ℝ)),
      IsOpen U ∧ x ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ F - d) → ℝ) r h U ∧
      (f ⁻¹' Z) ∩ U = {z ∈ U | h z = 0} ∧
      Surjective (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ F - d) → ℝ) h x) ∧
      LinearMap.ker (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ F - d) → ℝ) h x).toLinearMap =
        (submanifoldTangentSubspace J Z (f x)).comap (mfderiv I J f x).toLinearMap := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨V, g, hV_open, hfxV, hg_smooth, hZV, hdg_surj, hdg_ker⟩ :=
    hZ.exists_local_submersion hr hx
  let K := Fin (Module.finrank ℝ F - d) → ℝ
  let U : Set M := f ⁻¹' V
  let h : M → K := g ∘ f
  have hU_open : IsOpen U := hV_open.preimage hf.continuous
  have hg_mdiff : MDifferentiableAt J 𝓘(ℝ, K) g (f x) :=
    (hg_smooth.contMDiffAt (hV_open.mem_nhds hfxV)).mdifferentiableAt hr0
  have hf_mdiff : MDifferentiableAt I J f x := (hf x).mdifferentiableAt hr0
  have hderiv : mfderiv I 𝓘(ℝ, K) h x = (mfderiv J 𝓘(ℝ, K) g (f x)).comp (mfderiv I J f x) :=
    mfderiv_comp x hg_mdiff hf_mdiff
  refine ⟨U, h, hU_open, hfxV, hg_smooth.comp hf.contMDiffOn fun _ hz ↦ hz, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h, Function.comp_apply, U]
    constructor
    · rintro ⟨hzZ, hzV⟩
      exact ⟨hzV, (hZV ▸ ⟨hzZ, hzV⟩ : f z ∈ {w ∈ V | g w = 0}).2⟩
    · rintro ⟨hzV, hgz⟩
      exact ⟨(hZV.symm ▸ ⟨hzV, hgz⟩ : f z ∈ Z ∩ V).1, hzV⟩
  · intro w
    obtain ⟨u, rfl⟩ := hdg_surj w
    obtain ⟨v, t, ht, hvt⟩ := (isTransverseToSubmanifoldAt_iff I J f Z x).1 htrans hx u
    refine ⟨v, ?_⟩
    rw [hderiv, ContinuousLinearMap.comp_apply]
    have hgt : mfderiv J 𝓘(ℝ, K) g (f x) t = 0 := by
      have : t ∈ LinearMap.ker (mfderiv J 𝓘(ℝ, K) g (f x)).toLinearMap := by rwa [hdg_ker]
      exact this
    rw [← hvt, map_add, hgt, add_zero]
  · rw [hderiv]
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_apply,
      Submodule.mem_comap, ← hdg_ker]
    exact Iff.rfl

omit [FiniteDimensional ℝ F] in
/-- **Transverse Preimage Submanifold Theorem.** If `f : M → N` is a `C^r` map (`1 ≤ r`) between
finite-dimensional boundaryless `C^r` manifolds that is transverse to a `d`-dimensional `C^r`
embedded submanifold `Z ⊆ N`, and `finrank ℝ F ≤ finrank ℝ E + d`, then `f ⁻¹' Z` is a `C^r`
embedded submanifold of `M` of dimension `finrank ℝ E + d - finrank ℝ F`. -/
theorem IsEmbeddedSubmanifold.preimage_of_isTransverseToSubmanifold {r : ℕ∞ω} [IsManifold I r M]
    [IsManifold J r N] (hr : 1 ≤ r) {d : ℕ} {f : M → N} {Z : Set N}
    (hf : ContMDiff I J r f) (hZ : IsEmbeddedSubmanifold J r d Z)
    (htrans : IsTransverseToSubmanifold I J f Z)
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E + d) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E + d - Module.finrank ℝ F) (f ⁻¹' Z) := by
  have hd : d ≤ Module.finrank ℝ F := ((isEmbeddedSubmanifold_def J r d Z).1 hZ).1
  have hcod : Module.finrank ℝ E - (Module.finrank ℝ E + d - Module.finrank ℝ F) =
      Module.finrank ℝ F - d := by omega
  refine isEmbeddedSubmanifold_of_local_submersion hr (by omega) fun x hx ↦ ?_
  obtain ⟨U, h, hU, hxU, hh, hZU, hsurj, -⟩ :=
    transverse_preimage_local_submersion hr hf hZ hx (htrans x)
  let e : (Fin (Module.finrank ℝ F - d) → ℝ) ≃L[ℝ]
      (Fin (Module.finrank ℝ E - (Module.finrank ℝ E + d - Module.finrank ℝ F)) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hcod)).toContinuousLinearEquiv
  refine ⟨U, e ∘ h, hU, hxU, e.contDiff.contMDiff.comp_contMDiffOn hh, ?_, ?_⟩
  · rw [hZU]
    ext z
    simp only [mem_ofPred_eq, Function.comp_apply, map_eq_zero_iff e e.injective]
  · have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
    have hh_mdiff : MDifferentiableAt I 𝓘(ℝ, Fin (Module.finrank ℝ F - d) → ℝ) h x :=
      (hh.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hr0
    have hcomp : mfderiv I _ (e ∘ h) x =
        e.toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ F - d) → ℝ) h x) :=
      (e.toContinuousLinearMap.hasMFDerivAt.comp x hh_mdiff.hasMFDerivAt).mfderiv
    rw [hcomp]
    exact e.surjective.comp hsurj

/-- Nonempty form of the Transverse Preimage Submanifold Theorem: when `f ⁻¹' Z` is nonempty, the
dimension inequality `finrank ℝ F ≤ finrank ℝ E + d` holds automatically. -/
theorem IsEmbeddedSubmanifold.preimage_of_isTransverseToSubmanifold_of_nonempty {r : ℕ∞ω}
    [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r) {d : ℕ} {f : M → N} {Z : Set N}
    (hf : ContMDiff I J r f) (hZ : IsEmbeddedSubmanifold J r d Z)
    (htrans : IsTransverseToSubmanifold I J f Z) (hne : (f ⁻¹' Z).Nonempty) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E + d - Module.finrank ℝ F) (f ⁻¹' Z) := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact hZ.preimage_of_isTransverseToSubmanifold hr hf htrans
    (finrank_le_add_of_isTransverseToSubmanifoldAt hr hZ hx₀ (htrans x₀))

omit [FiniteDimensional ℝ F] in
/-- **Tangent space of a transverse preimage.** Under the hypotheses of the transverse preimage
theorem, the intrinsic tangent subspace of `f ⁻¹' Z` at any point `x ∈ f ⁻¹' Z` is the preimage
`(submanifoldTangentSubspace J Z (f x)).comap (mfderiv I J f x).toLinearMap`. -/
theorem submanifoldTangentSubspace_preimage_of_isTransverseToSubmanifold {r : ℕ∞ω}
    [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r) {d : ℕ} {f : M → N} {Z : Set N}
    (hf : ContMDiff I J r f) (hZ : IsEmbeddedSubmanifold J r d Z)
    {x : M} (hx : x ∈ f ⁻¹' Z) (htrans : IsTransverseToSubmanifoldAt I J f Z x) :
    submanifoldTangentSubspace I (f ⁻¹' Z) x =
      (submanifoldTangentSubspace J Z (f x)).comap (mfderiv I J f x).toLinearMap := by
  obtain ⟨U, h, hU, hxU, hh, hZU, hsurj, hker⟩ :=
    transverse_preimage_local_submersion hr hf hZ hx htrans
  rw [submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion hr hU hxU hx hh hZU hsurj, hker]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] [J.Boundaryless] [TopologicalSpace N] [ChartedSpace G N] in
/-- On any finite-dimensional boundaryless `C^r` manifold (`1 ≤ r`), every `d`-dimensional `C^r`
embedded submanifold `Z` inherits a `C^r` manifold structure modeled on `Fin d → ℝ` for which
`Subtype.val : Z → M` is a `C^r` smooth embedding. -/
theorem IsEmbeddedSubmanifold.exists_inducedManifold_isSmoothEmbedding {r : ℕ∞ω}
    [IsManifold I r M] (hr : 1 ≤ r) {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) :
    ∃ C : ChartedSpace (Fin d → ℝ) Z,
      let _ := C
      IsManifold 𝓘(ℝ, Fin d → ℝ) r Z ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I r (Subtype.val : Z → M) := by
  classical
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  choose e hcover hslice hs hi using fun z : Z ↦
      ((isEmbeddedSubmanifold_def I r d Z).1 hZ).2 z z.property
  let C : ChartedSpace (Fin d → ℝ) Z := TauCeti.linearSliceChartedSpace e hslice hcover
  have hman : IsManifold 𝓘(ℝ, Fin d → ℝ) r Z :=
    TauCeti.isManifold_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hs x).contMDiffAt ((e x).open_source.mem_nhds hz))
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover
  have hcont : ContMDiff 𝓘(ℝ, Fin d → ℝ) I r (Subtype.val : Z → M) :=
    TauCeti.contMDiff_subtypeVal_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover
  have hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : Z → M) z) := by
    intro z
    have : IsManifold 𝓘(ℝ, Fin d → ℝ) 1 Z := .of_le hr
    let p : M → (Fin d → ℝ) := fun y ↦ (e z y).1
    have hp_mdiff : MDifferentiableAt I 𝓘(ℝ, Fin d → ℝ) p z.val := by
      have hp_cd : ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) r p z.val :=
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ)
          (Fin (Module.finrank ℝ E - d) → ℝ)).contDiff.contMDiff.contMDiffAt.comp
          z.val ((hs z).contMDiffAt ((e z).open_source.mem_nhds (hcover z)))
      exact hp_cd.mdifferentiableAt hr0
    have hval_mdiff : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : Z → M) z :=
      (hcont z).mdifferentiableAt hr0
    have hcomp_eq : (p ∘ (Subtype.val : Z → M)) =ᶠ[𝓝 z] (extChartAt 𝓘(ℝ, Fin d → ℝ) z) := by
      have hsrc : z ∈ (TauCeti.linearSliceChart e hslice z).source := by
        rw [TauCeti.linearSliceChart_source]
        exact hcover z
      filter_upwards [(TauCeti.linearSliceChart e hslice z).open_source.mem_nhds hsrc] with w _
      simp only [Function.comp_apply, p, extChartAt_coe, modelWithCornersSelf_coe, id_eq,
        C, TauCeti.linearSliceChartedSpace_chartAt, TauCeti.linearSliceChart_apply]
    have hmf_comp : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (p ∘ (Subtype.val : Z → M)) z =
        (mfderiv I 𝓘(ℝ, Fin d → ℝ) p z.val).comp
          (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : Z → M) z) :=
      mfderiv_comp z hp_mdiff hval_mdiff
    have hmf_eq := hcomp_eq.mfderiv_eq (I := 𝓘(ℝ, Fin d → ℝ)) (I' := 𝓘(ℝ, Fin d → ℝ))
    have hinv := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℝ)) (x := z)
      (mem_extChartAt_source z)
    have hsurj_comp : Injective
        ((mfderiv I 𝓘(ℝ, Fin d → ℝ) p z.val) ∘
          (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : Z → M) z)) := by
      rw [← ContinuousLinearMap.coe_comp, ← hmf_comp, hmf_eq]
      exact hinv.injective
    exact hsurj_comp.of_comp
  exact ⟨C, hman, ⟨hcont.isImmersion_of_injective_mfderiv hr hinj, IsEmbedding.subtypeVal⟩⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] [J.Boundaryless] [TopologicalSpace N] [ChartedSpace G N] in
/-- For any `C^r` smooth embedding structure (`1 ≤ r`) on a `d`-dimensional `C^r` embedded
submanifold `Z ⊆ M` modeled on a `d`-dimensional space `E_Z`, the image of the differential of
`Subtype.val : Z → M` at `z : Z` equals `submanifoldTangentSubspace I Z z.1`. -/
theorem range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace
    {E_Z H_Z : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [TopologicalSpace H_Z] {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r) {d : ℕ} {Z : Set M}
    [ChartedSpace H_Z Z] (hZ : IsEmbeddedSubmanifold I r d Z)
    (hEmb : IsSmoothEmbedding I_Z I r (Subtype.val : Z → M))
    (hdim : Module.finrank ℝ E_Z = d) (z : Z) :
    LinearMap.range (mfderiv I_Z I (Subtype.val : Z → M) z).toLinearMap =
      submanifoldTangentSubspace I Z z.val := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨U, g, hU, hzU, hg, hZU, -, hker⟩ := hZ.exists_local_submersion hr z.property
  have hev : ∀ᶠ w in 𝓝 z, g w.val = 0 := by
    filter_upwards [hEmb.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)]
      with w hw
    exact (hZU ▸ ⟨w.property, hw⟩ : w.val ∈ {y ∈ U | g y = 0}).2
  have hle : LinearMap.range (mfderiv I_Z I (Subtype.val : Z → M) z).toLinearMap ≤
      submanifoldTangentSubspace I Z z.val := by
    rw [← hker]
    exact TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq hev
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hinj : Injective (mfderiv I_Z I (Subtype.val : Z → M) z) :=
    hEmb.isImmersion.mfderiv_injective hr0 z
  rw [LinearMap.finrank_range_of_inj hinj, hZ.finrank_submanifoldTangentSubspace hr z.property]
  exact hdim

end TransversePreimage

/-! ### Open-subset transfer and Manifold Quantitative Sard–Federer Theorem -/

section QuantitativeSard

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- For an open subset `U : Opens M`, a subset `S ⊆ U` has chartwise `s`-dimensional Hausdorff
measure zero in `U` if and only if its image `Subtype.val '' S` has chartwise `s`-dimensional
Hausdorff measure zero in `M`. -/
theorem isChartHausdorffMeasureZero_opens_subtypeVal_image_iff
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] [IsManifold I 1 M]
    (U : TopologicalSpace.Opens M) [LindelofSpace U] (s : ℝ) (S : Set U) :
    IsChartHausdorffMeasureZero I s (Subtype.val '' S) ↔ IsChartHausdorffMeasureZero I s S := by
  constructor
  · intro hS
    rw [isChartHausdorffMeasureZero_iff]
    intro x
    have hset : extChartAt I x '' (S ∩ (extChartAt I x).source) ⊆
        extChartAt I x.val '' ((Subtype.val '' S) ∩ (extChartAt I x.val).source) := by
      rintro _ ⟨z, ⟨hzS, hzsrc⟩, rfl⟩
      have hzsrc' : z.val ∈ (extChartAt I x.val).source := by
        rw [extChartAt_source] at hzsrc ⊢
        simpa only [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source,
          mem_preimage] using hzsrc
      refine ⟨z.val, ⟨⟨z, hzS, rfl⟩, hzsrc'⟩, ?_⟩
      rfl
    exact measure_mono_null hset (hS.chartwise x.val)
  · intro hS
    exact hS.image_of_contMDiff contMDiff_subtypeVal

/-- For an open subset `U : Opens M` of a finite-dimensional boundaryless `C¹` manifold, a subset
`S ⊆ U` is chartwise Haar-null (`TauCeti.IsNullSet`) in `U` if and only if `Subtype.val '' S` is
chartwise Haar-null in `M`. -/
theorem isNullSet_opens_subtypeVal_image_iff
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] [IsManifold I 1 M]
    (U : TopologicalSpace.Opens M) [LindelofSpace U] (S : Set U) :
    TauCeti.IsNullSet I (Subtype.val '' S) ↔ TauCeti.IsNullSet I S := by
  rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet,
    ← isChartHausdorffMeasureZero_finrank_iff_isNullSet]
  exact isChartHausdorffMeasureZero_opens_subtypeVal_image_iff U (Module.finrank ℝ E) S

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- **Manifold Quantitative Sard–Federer Theorem.** Let `f : M → N` be a `C^r` map (`1 ≤ r : ℕ`)
from a Lindelöf finite-dimensional boundaryless `C^r` manifold `M` to a finite-dimensional `C^r`
manifold `N` with `finrank ℝ F ≤ finrank ℝ E`. Then the critical values of `f` have chartwise
`s`-dimensional Hausdorff measure zero for every
`s ≥ (finrank ℝ F - 1) + (finrank ℝ E - finrank ℝ F + 1) / r`. -/
theorem isChartHausdorffMeasureZero_criticalValues_of_le
    [FiniteDimensional ℝ E] [I.Boundaryless] [LindelofSpace M] [FiniteDimensional ℝ F]
    {r : ℕ} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} (hf : ContMDiff I J r f) (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E)
    {s : ℝ}
    (hs : (Module.finrank ℝ F : ℝ) - 1 +
      ((Module.finrank ℝ E - Module.finrank ℝ F + 1 : ℕ) : ℝ) / (r : ℝ) ≤ s) :
    IsChartHausdorffMeasureZero J s (f '' {x : M | ¬ TauCeti.IsRegularPoint I J f x}) := by
  by_cases hF0 : Module.finrank ℝ F = 0
  · have hsub : Subsingleton F := Module.finrank_zero_iff.1 hF0
    have hempty : {x : M | ¬ TauCeti.IsRegularPoint I J f x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not, TauCeti.isRegularPoint_iff]
      have : Subsingleton (TangentSpace J (f x)) := hsub
      exact Function.surjective_to_subsingleton (β := TangentSpace J (f x)) _
    rw [hempty, image_empty]
    exact isChartHausdorffMeasureZero_empty J s
  · have hF1 : 1 ≤ Module.finrank ℝ F := Nat.pos_of_ne_zero hF0
    have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
    have hr0 : ((r : ℕ) : ℕ∞ω) ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr1
    have : IsManifold I 1 M := .of_le hr1
    have : IsManifold J 1 N := .of_le hr1
    refine isChartHausdorffMeasureZero_image_of_forall_extChartAt (I := I) fun x₀ y₀ ↦ ?_
    let U : Set E :=
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (chartAt G y₀).source)
    let g : E → F := extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm
    have hU_open : IsOpen U := by
      have hcont : ContinuousOn (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
        hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm x₀)
      simpa only [U, Set.preimage_comp] using
        hcont.isOpen_inter_preimage (isOpen_extChartAt_target x₀) (chartAt G y₀).open_source
    have hg_cd : ContDiffOn ℝ r g U := by
      have h1 := hf.contMDiffOn (s := (chartAt H x₀).source ∩ f ⁻¹' (chartAt G y₀).source)
      have h2 : ContMDiffOn I 𝓘(ℝ, F) r (extChartAt J y₀ ∘ f)
          ((chartAt H x₀).source ∩ f ⁻¹' (chartAt G y₀).source) :=
        (contMDiffOn_extChartAt (I := J) (x := y₀)).comp h1 fun _ hz ↦ hz.2
      have h3 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) r g U := by
        refine h2.comp ((contMDiffOn_extChartAt_symm (I := I) (x := x₀)).mono inter_subset_left) ?_
        intro z hz
        exact ⟨by
          have := (extChartAt I x₀).map_target hz.1
          rwa [extChartAt_source] at this, hz.2⟩
      exact h3.contDiffOn
    have hsub : extChartAt I x₀ ''
        ({x : M | ¬ TauCeti.IsRegularPoint I J f x} ∩ (chartAt H x₀).source ∩
          f ⁻¹' (chartAt G y₀).source) ⊆
        {z ∈ U | ¬ Surjective (fderiv ℝ g z)} := by
      rintro _ ⟨x, ⟨⟨hcrit, hxsrc⟩, hfxsrc⟩, rfl⟩
      have hxsrc' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
      refine ⟨⟨(extChartAt I x₀).map_source hxsrc', ?_⟩, ?_⟩
      · simpa only [mem_preimage, (extChartAt I x₀).left_inv hxsrc'] using hfxsrc
      · exact (TauCeti.isRegularPoint_iff_surjective_fderiv_extChartAt
          ((hf x).mdifferentiableAt hr0) hxsrc hfxsrc).not.1 hcrit
    exact measure_mono_null (image_mono hsub)
      (MeasureTheory.hausdorffMeasure_criticalValuesOn_eq_zero_of_le
        hU_open hr hg_cd hF1 hdim hs)

/-- The range of a `C¹` map from a Lindelöf finite-dimensional boundaryless `C¹` manifold `M` to
any `C¹` manifold `N` has chartwise `s`-dimensional Hausdorff measure zero for every
`s > finrank ℝ E`. -/
theorem isChartHausdorffMeasureZero_range_of_gt_finrank
    [FiniteDimensional ℝ E] [I.Boundaryless] [LindelofSpace M]
    [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} (hf : ContMDiff I J 1 f) {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    IsChartHausdorffMeasureZero J s (Set.range f) := by
  borelize E
  simpa only [Set.image_univ] using
    (isChartHausdorffMeasureZero_of_finrank_lt (I := I) hs (Set.univ : Set M)).image_of_contMDiff hf

/-- The critical values of a `C¹` map from a Lindelöf finite-dimensional boundaryless `C¹`
manifold `M` to any `C¹` manifold `N` have chartwise `s`-dimensional Hausdorff measure zero for
every `s > finrank ℝ E` (in particular, when `finrank ℝ E < finrank ℝ F`, this holds at every
scale above the domain dimension). -/
theorem isChartHausdorffMeasureZero_criticalValues_of_gt_finrank
    [FiniteDimensional ℝ E] [I.Boundaryless] [LindelofSpace M]
    [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} (hf : ContMDiff I J 1 f) {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    IsChartHausdorffMeasureZero J s (f '' {x : M | ¬ TauCeti.IsRegularPoint I J f x}) :=
  (isChartHausdorffMeasureZero_range_of_gt_finrank hf hs).mono (Set.image_subset_range f _)

end QuantitativeSard

/-! ### Nontrivial witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: `id : ℝ → ℝ` is transverse to `{0}` at `0`. -/
theorem isTransverseToSubmanifoldAt_id_zero_real :
    IsTransverseToSubmanifoldAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) ({0} : Set ℝ) 0 := by
  rw [isTransverseToSubmanifoldAt_singleton_iff, TauCeti.isRegularPoint_iff]
  intro _
  rw [mfderiv_id]
  exact Function.surjective_id

/-- Positive global witness: `id : ℝ → ℝ` is transverse to `{0}`. -/
theorem isTransverseToSubmanifold_id_zero_real :
    IsTransverseToSubmanifold 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) ({0} : Set ℝ) := by
  rw [isTransverseToSubmanifold_singleton_iff, TauCeti.isRegularValue_iff]
  intro x _
  rw [TauCeti.isRegularPoint_iff, mfderiv_id]
  exact Function.surjective_id

/-- Negative witness: `x ↦ x ^ 2` on `ℝ` is not transverse to `{0}` at `0`. -/
theorem not_isTransverseToSubmanifoldAt_sq_zero_real :
    ¬ IsTransverseToSubmanifoldAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) 0 := by
  rw [isTransverseToSubmanifoldAt_singleton_iff]
  intro h
  have hreg := h (by norm_num)
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv] at hreg
  have hfd : fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    ext
    simp [hd.hasFDerivAt.fderiv]
  rw [hfd] at hreg
  obtain ⟨v, hv⟩ := hreg (1 : ℝ)
  simp at hv

/-- Negative global witness: `x ↦ x ^ 2` on `ℝ` is not transverse to `{0}`. -/
theorem not_isTransverseToSubmanifold_sq_zero_real :
    ¬ IsTransverseToSubmanifold 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) :=
  fun h ↦ not_isTransverseToSubmanifoldAt_sq_zero_real (h 0)

/-- Quantitative defect witness: `x ↦ x ^ 2` on `ℝ` has transversality defect `1` with respect to
`{0}` at `0`. -/
theorem transversalityDefectAt_sq_zero_real :
    transversalityDefectAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) 0 = 1 := by
  have hle : transversalityDefectAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) 0 ≤ 1 := by
    simpa only [Module.finrank_self] using
      transversalityDefectAt_le_finrank 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) 0
  have hpos : 0 < transversalityDefectAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) 0 :=
    transversalityDefectAt_pos_iff.2 not_isTransverseToSubmanifoldAt_sq_zero_real
  omega

end Witnesses

end Manifold
