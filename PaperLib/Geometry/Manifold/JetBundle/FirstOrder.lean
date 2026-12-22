module

public import PaperLib.Geometry.Manifold.JetBundle.LinearCorank
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# First-Order Jet Bundles, Corank Strata, and Jet Transversality

Reusable Layer 3 first-order jet space and corank-`k` singularity stratum infrastructure built
directly on `TauCeti.FirstJetBundle I F (Bundle.Trivial X F)` and
`PaperLib.Geometry.Manifold.JetBundle.LinearCorank`.

## Main declarations

- `Manifold.FirstJetSpace`, `Manifold.firstJetExt`, `Manifold.firstJetExt_def`,
  `Manifold.firstJetExt_proj`, `Manifold.firstJetExt_val`, `Manifold.firstJetExt_deriv`,
  `Manifold.firstJetExt_deriv_boundaryless`, `Manifold.firstJetExt_deriv_eq_mfderiv`,
  `ContMDiff.firstJetExt`, `ContMDiffOn.firstJetExt`, `Manifold.mfderiv_firstJetExt_apply`.
- `Manifold.firstJetCorankStratum`, `Manifold.firstJetCorankStratum_def`,
  `Manifold.mem_firstJetCorankStratum_iff`, `Manifold.linearCorank_trivializationAt_snd`,
  `Manifold.mem_firstJetCorankStratum_iff_trivializationAt`,
  `Manifold.isEmbeddedSubmanifold_firstJetCorankStratum`,
  `Manifold.submanifoldTangentSubspace_firstJetCorankStratum`.
- `Manifold.contMDiff_firstJetExt_add_linear`, `Manifold.firstJetExt_add_linear_transverse_at`,
  `Manifold.firstJetExt_add_linear_transverse`.
- `Manifold.isManifoldNondegenerateCriticalPoint_iff_firstJetExt`,
  `Manifold.firstJetExt_mem_and_transverse_corankOne_iff_chart`.
- `Manifold.firstJetExt_sq_mem_corankOne_zero`, `Manifold.firstJetExt_id_notMem_corankOne_zero`.
-/

public section

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### First-order jet space and 1-jet extensions -/

section FirstJetDefs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (X : Type*) [TopologicalSpace X] [ChartedSpace H X]

/-- The first-order jet space `J¹(X, F)` of maps `X → F`, realized as the total space of the
first-jet vector bundle `TauCeti.FirstJetBundle I F (Bundle.Trivial X F)`. -/
abbrev FirstJetSpace [IsManifold I 1 X] : Type _ :=
  Bundle.TotalSpace (F × (E →L[ℝ] F)) (TauCeti.FirstJetBundle I F (Bundle.Trivial X F))

variable {X}

/-- The 1-jet extension `j¹f : X → J¹(X, F)` of a map `f : X → F`, built directly from
`TauCeti.FirstJetBundle.jet` on the trivial bundle `Bundle.Trivial X F`. -/
noncomputable def firstJetExt [IsManifold I 1 X] (f : X → F) (x : X) : FirstJetSpace I F X :=
  Bundle.TotalSpace.mk' (F × (E →L[ℝ] F)) x
    (TauCeti.FirstJetBundle.jet I F (V := Bundle.Trivial X F) f x)

/-- Defining formula for `Manifold.firstJetExt`. -/
theorem firstJetExt_def [IsManifold I 1 X] (f : X → F) (x : X) :
    firstJetExt I F f x = Bundle.TotalSpace.mk' (F × (E →L[ℝ] F)) x
      (TauCeti.FirstJetBundle.jet I F (V := Bundle.Trivial X F) f x) := by rfl

/-- The base projection of `firstJetExt I F f x` is `x`. -/
@[simp]
theorem firstJetExt_proj [IsManifold I 1 X] (f : X → F) (x : X) :
    (firstJetExt I F f x).proj = x := by rfl

/-- The value coordinate of `firstJetExt I F f x` is `f x`. -/
@[simp]
theorem firstJetExt_val [IsManifold I 1 X] (f : X → F) (x : X) :
    (firstJetExt I F f x).snd.1 = f x := by
  rw [firstJetExt_def]; exact TauCeti.FirstJetBundle.jet_fst I F (V := Bundle.Trivial X F) f x

omit [NormedSpace ℝ F] in
private theorem localRep_trivial_eq (f : X → F) (i : X) :
    TauCeti.FirstJetBundle.localRep I F (V := Bundle.Trivial X F) f i =
      f ∘ (extChartAt I i).symm :=
  funext fun z ↦ TauCeti.FirstJetBundle.localRep_apply I F (V := Bundle.Trivial X F) f i z

/-- The derivative coordinate of `firstJetExt I F f x` is the chart derivative of
`f ∘ (extChartAt I x).symm` within `range I` at `extChartAt I x x`. -/
theorem firstJetExt_deriv [IsManifold I 1 X] (f : X → F) (x : X) :
    (firstJetExt I F f x).snd.2 =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (Set.range I) (extChartAt I x x) := by
  rw [firstJetExt_def, ← localRep_trivial_eq I F f x]
  exact TauCeti.FirstJetBundle.jet_snd I F (V := Bundle.Trivial X F) f x

variable {I F}

/-- On a boundaryless manifold, the derivative coordinate of `firstJetExt I F f x` is the
unconstrained Fréchet derivative `fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)`. -/
theorem firstJetExt_deriv_boundaryless [I.Boundaryless] [IsManifold I 1 X] (f : X → F) (x : X) :
    (firstJetExt I F f x).snd.2 =
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [firstJetExt_deriv, I.range_eq_univ, fderivWithin_univ]

/-- On a boundaryless manifold, the derivative coordinate of `firstJetExt I F f x` agrees with
`mfderiv I 𝓘(ℝ, F) f x` at every point of differentiability. -/
theorem firstJetExt_deriv_eq_mfderiv [I.Boundaryless] [IsManifold I 1 X] {f : X → F} {x : X}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    (firstJetExt I F f x).snd.2 = mfderiv I 𝓘(ℝ, F) f x := by
  rw [firstJetExt_deriv_boundaryless]
  have h1 := hf.hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h1
  change fderiv ℝ (writtenInExtChartAt I 𝓘(ℝ, F) x f) (extChartAt I x x) = _
  rw [h1.fderiv]; exact ContinuousLinearMap.ext fun _ ↦ rfl

end FirstJetDefs

/-! ### Trivial-bundle coordinate changes and regularity of 1-jet extensions -/

section TrivialBundleCoordChange

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private theorem firstJetBundle_trivial_baseSet (i : X) :
    TauCeti.FirstJetBundle.baseSet (H := H) F (Bundle.Trivial X F) i = (chartAt H i).source := by
  ext y; simp [TauCeti.FirstJetBundle.mem_baseSet_iff]

private theorem trivializationAt_firstJet_baseSet [IsManifold I 1 X] (i : X) :
    (trivializationAt (F × (E →L[ℝ] F))
      (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) i).baseSet = (chartAt H i).source := by
  change (TauCeti.firstJetBundleCore I F (Bundle.Trivial X F)).baseSet
    ((TauCeti.firstJetBundleCore I F (Bundle.Trivial X F)).indexAt i) = (chartAt H i).source
  rw [TauCeti.firstJetBundleCore_baseSet, TauCeti.firstJetBundleCore_indexAt,
    firstJetBundle_trivial_baseSet]

private theorem extChartAt_firstJet_apply [IsManifold I 1 X] (j₀ j : FirstJetSpace I F X) :
    extChartAt (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j₀ j =
      (extChartAt I j₀.proj ((trivializationAt (F × (E →L[ℝ] F))
          (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) j₀.proj j).1),
       (trivializationAt (F × (E →L[ℝ] F))
          (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) j₀.proj j).2) := by
  rw [FiberBundle.extChartAt]; rfl

private theorem firstJetBundle_trivial_coordChange_apply [IsManifold I 1 X]
    {i j y : X} (hy : y ∈ (chartAt H j).source) (v : F × (E →L[ℝ] F)) :
    TauCeti.FirstJetBundle.coordChange I F (Bundle.Trivial X F) i j y v =
      (v.1, v.2.comp (tangentCoordChange I j i y)) := by
  have hy' : y ∈ (extChartAt I j).source := by rwa [extChartAt_source]
  have hfiber : TauCeti.FirstJetBundle.fiberCoordChange I F (Bundle.Trivial X F) i j =
      fun _ ↦ ContinuousLinearMap.id ℝ F :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp [TauCeti.FirstJetBundle.fiberCoordChange_apply]
  have hderiv :
      fderivWithin ℝ (TauCeti.FirstJetBundle.fiberCoordChange I F (Bundle.Trivial X F) i j)
        (Set.range I) (extChartAt I j y) = 0 := by
    rw [hfiber]
    exact (hasFDerivWithinAt_const (ContinuousLinearMap.id ℝ F) _ _).fderivWithin
      (I.uniqueDiffOn _ (extChartAt_target_subset_range j ((extChartAt I j).map_source hy')))
  rw [TauCeti.FirstJetBundle.coordChange_apply, hderiv]
  exact Prod.ext (by simp) (ContinuousLinearMap.ext fun _ ↦ by simp)

private theorem mem_firstJet_trivializationAt_source [IsManifold I 1 X]
    {i : X} {j : FirstJetSpace I F X} (hj : j.proj ∈ (chartAt H i).source) :
    j ∈ (trivializationAt (F × (E →L[ℝ] F))
      (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) i).source := by
  rw [Trivialization.source_eq, trivializationAt_firstJet_baseSet]; exact hj

private noncomputable def tangentCoordChangeEquiv [IsManifold I 1 X]
    {i j y : X} (hi : y ∈ (chartAt H i).source) (hj : y ∈ (chartAt H j).source) : E ≃L[ℝ] E :=
  have hi' : y ∈ (extChartAt I i).source := by rwa [extChartAt_source]
  have hj' : y ∈ (extChartAt I j).source := by rwa [extChartAt_source]
  ContinuousLinearEquiv.ofContinuousLinearMap (tangentCoordChange I j i y)
    (tangentCoordChange I i j y)
    (ContinuousLinearMap.ext fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [tangentCoordChange_comp (I := I) (w := i) (x := j) (y := i) (z := y)
        ⟨⟨hi', hj'⟩, hi'⟩, tangentCoordChange_self hi'])
    (ContinuousLinearMap.ext fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [tangentCoordChange_comp (I := I) (w := j) (x := i) (y := j) (z := y)
        ⟨⟨hj', hi'⟩, hj'⟩, tangentCoordChange_self hj'])

private theorem mdifferentiableAt_trivialSection {f : X → F} {y : X}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun x ↦ Bundle.TotalSpace.mk' F (E := Bundle.Trivial X F) x (f x)) y :=
  ((trivializationAt F (Bundle.Trivial X F) y).mdifferentiableAt_section_iff I f
    (mem_baseSet_trivializationAt F (Bundle.Trivial X F) y)).2 hf

private theorem contMDiffOn_trivialSection {n : ℕ∞ω} {f : X → F} {U : Set X}
    (hf : ContMDiffOn I 𝓘(ℝ, F) n f U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun x ↦ Bundle.TotalSpace.mk' F (E := Bundle.Trivial X F) x (f x)) U :=
  fun x hx ↦ (Bundle.contMDiffWithinAt_section_iff (s :=
    (f : ∀ x, Bundle.Trivial X F x))).2 (hf x hx)

/-- In the preferred trivialization of `FirstJetBundle` at `i`, the 1-jet extension of a map
differentiable at `y ∈ (chartAt H i).source` consists of `f y` and the chart derivative of
`f ∘ (extChartAt I i).symm` within `range I` at `extChartAt I i y`. -/
theorem trivializationAt_firstJetExt [IsManifold I 1 X] {f : X → F} {i y : X}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) (hy : y ∈ (chartAt H i).source) :
    (trivializationAt (F × (E →L[ℝ] F)) (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) i
      (firstJetExt I F f y)).2 =
      (f y, fderivWithin ℝ (f ∘ (extChartAt I i).symm) (Set.range I) (extChartAt I i y)) := by
  have hyb : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F (Bundle.Trivial X F) i := by
    rw [firstJetBundle_trivial_baseSet]; exact hy
  rw [firstJetExt_def]
  have hjet := TauCeti.FirstJetBundle.trivializationAt_jet I F (V := Bundle.Trivial X F)
    (mdifferentiableAt_trivialSection hf) hyb
  rwa [localRep_trivial_eq I F f i] at hjet

/-- Boundaryless form of `Manifold.trivializationAt_firstJetExt`: the chart derivative is the
unconstrained Fréchet derivative. -/
theorem trivializationAt_firstJetExt_boundaryless [I.Boundaryless] [IsManifold I 1 X]
    {f : X → F} {i y : X} (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) (hy : y ∈ (chartAt H i).source) :
    (trivializationAt (F × (E →L[ℝ] F)) (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) i
      (firstJetExt I F f y)).2 =
      (f y, fderiv ℝ (f ∘ (extChartAt I i).symm) (extChartAt I i y)) := by
  rw [trivializationAt_firstJetExt hf hy, I.range_eq_univ, fderivWithin_univ]

/-- The 1-jet extension of a `C^{n+1}` map on an open set `U ⊆ X` is `C^n` on `U`. -/
theorem _root_.ContMDiffOn.firstJetExt {n : ℕ∞ω} [IsManifold I (n + 1) X]
    {f : X → F} {U : Set X} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, F) (n + 1) f U) :
    let _ : IsManifold I 1 X := .of_le (n := n + 1) le_add_self
    ContMDiffOn I (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) n (firstJetExt I F f) U :=
  TauCeti.FirstJetBundle.contMDiffOn_jet I F (V := Bundle.Trivial X F) hU
    (contMDiffOn_trivialSection hf)

/-- The 1-jet extension of a `C^{n+1}` map `f : X → F` is a `C^n` section of `FirstJetSpace`. -/
theorem _root_.ContMDiff.firstJetExt {n : ℕ∞ω} [IsManifold I (n + 1) X]
    {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f) :
    let _ : IsManifold I 1 X := .of_le (n := n + 1) le_add_self
    ContMDiff I (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) n (firstJetExt I F f) :=
  TauCeti.FirstJetBundle.contMDiff_jet I F (V := Bundle.Trivial X F)
    (by rw [← contMDiffOn_univ] at hf ⊢; exact contMDiffOn_trivialSection hf)

/-! ### Corank-`k` strata in the first-order jet space -/

variable (I F) in
/-- The corank-`k` singularity stratum `S^k(X, F)` in `FirstJetSpace I F X`, consisting of all
1-jets whose linear part has corank `k`. -/
def firstJetCorankStratum [IsManifold I 1 X] (k : ℕ) : Set (FirstJetSpace I F X) :=
  {j | linearCorank j.snd.2 = k}

/-- Defining formula for `Manifold.firstJetCorankStratum`. -/
theorem firstJetCorankStratum_def [IsManifold I 1 X] (k : ℕ) :
    firstJetCorankStratum (X :=
        X) I F k = {j : FirstJetSpace I F X | linearCorank j.snd.2 = k} := by
  rfl

/-- Membership characterization for `Manifold.firstJetCorankStratum`. -/
@[simp]
theorem mem_firstJetCorankStratum_iff [IsManifold I 1 X] {k : ℕ} {j : FirstJetSpace I F X} :
    j ∈ firstJetCorankStratum I F k ↔ linearCorank j.snd.2 = k := by rfl

/-- The linear corank of the derivative coordinate of a 1-jet is invariant under passing to any
preferred trivialization of `FirstJetBundle`. -/
theorem linearCorank_trivializationAt_snd [IsManifold I 1 X] {i : X} {j : FirstJetSpace I F X}
    (hj : j.proj ∈ (chartAt H i).source) :
    linearCorank ((trivializationAt (F × (E →L[ℝ] F))
      (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) i j).2).2 = linearCorank j.snd.2 := by
  let v : F × (E →L[ℝ] F) := j.snd
  have htriv : (trivializationAt (F × (E →L[ℝ] F))
      (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) i j).2 =
      (v.1, v.2.comp (tangentCoordChange I i j.proj j.proj)) := by
    rw [TauCeti.FirstJetBundle.trivializationAt_apply_snd]
    exact firstJetBundle_trivial_coordChange_apply hj v
  rw [htriv]
  exact linearCorank_comp_equiv_right v.2
    (tangentCoordChangeEquiv (I := I) (mem_chart_source H j.proj) hj)

/-- Membership in `Manifold.firstJetCorankStratum` is equivalent to membership of the trivialized
derivative coordinate in `Manifold.linearCorankStratum`. -/
theorem mem_firstJetCorankStratum_iff_trivializationAt [IsManifold I 1 X] {i : X}
    {j : FirstJetSpace I F X} (hj : j.proj ∈ (chartAt H i).source) {k : ℕ} :
    j ∈ firstJetCorankStratum I F k ↔
      ((trivializationAt (F × (E →L[ℝ] F))
        (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) i j).2).2 ∈
        linearCorankStratum E F k := by
  rw [mem_firstJetCorankStratum_iff, mem_linearCorankStratum_iff,
    linearCorank_trivializationAt_snd hj]

private theorem extChartAt_firstJet_self [IsManifold I 1 X] (j : FirstJetSpace I F X) :
    extChartAt (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j j =
        (extChartAt I j.proj j.proj, (j.snd.1, j.snd.2)) := by
  let v : F × (E →L[ℝ] F) := j.snd
  rw [extChartAt_firstJet_apply]
  refine Prod.ext (by rw [Trivialization.coe_fst' _ (mem_baseSet_trivializationAt _ _ j.proj)]) ?_
  rw [TauCeti.FirstJetBundle.trivializationAt_apply_snd]
  exact TauCeti.FirstJetBundle.coordChange_self_apply
    (TauCeti.FirstJetBundle.mem_baseSet_self F (Bundle.Trivial X F) j.proj) v

private theorem extChartAt_firstJet_source_iff [IsManifold I 1 X] (j₀ j : FirstJetSpace I F X) :
    j ∈ (extChartAt (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j₀).source ↔
      j.proj ∈ (chartAt H j₀.proj).source := by
  have hbase := trivializationAt_firstJet_baseSet (I := I) (F := F) j₀.proj
  rw [FiberBundle.extChartAt, PartialEquiv.trans_source]
  simp only [Trivialization.source_eq, hbase, PartialEquiv.prod_source, PartialEquiv.refl_source,
    extChartAt_source, mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  change (trivializationAt (F × (E →L[ℝ] F))
    (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) j₀.proj j).1 ∈ (chartAt H j₀.proj).source
  rwa [Trivialization.coe_fst' _ (hbase.symm ▸ h)]

private theorem extChartAt_image_firstJetCorankStratum [IsManifold I 1 X]
    (j₀ : FirstJetSpace I F X) (k : ℕ) :
    extChartAt (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j₀ ''
      (firstJetCorankStratum I F k ∩ (extChartAt (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j₀).source) =
      (extChartAt I j₀.proj).target ×ˢ (Set.univ ×ˢ linearCorankStratum E F k) := by
  let IJet := I.prod 𝓘(ℝ, F × (E →L[ℝ] F))
  have htgt : (extChartAt IJet j₀).target = (extChartAt I j₀.proj).target ×ˢ Set.univ := by
    rw [FiberBundle.extChartAt_target, trivializationAt_firstJet_baseSet]
    congr 1; ext u; simp only [mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
    intro hu; have hmap := (extChartAt I j₀.proj).map_target hu; rwa [extChartAt_source] at hmap
  ext ⟨u, w, L⟩; constructor
  · rintro ⟨j, ⟨hj_str, hj_src⟩, hEq⟩
    have hj1 := (extChartAt_firstJet_source_iff j₀ j).1 hj_src
    have hmem_tgt : (u, (w, L)) ∈ (extChartAt IJet j₀).target :=
      hEq ▸ (extChartAt IJet j₀).map_source hj_src
    rw [htgt] at hmem_tgt
    refine ⟨hmem_tgt.1, trivial, ?_⟩
    rw [extChartAt_firstJet_apply] at hEq
    rw [congrArg (fun p : E × (F × (E →L[ℝ] F)) ↦ p.2.2) hEq.symm]
    exact (mem_firstJetCorankStratum_iff_trivializationAt hj1).1 hj_str
  · rintro ⟨hu, -, hL⟩
    have hpt_tgt : (u, (w, L)) ∈ (extChartAt IJet j₀).target := htgt.symm ▸ ⟨hu, trivial⟩
    let j := (extChartAt IJet j₀).symm (u, (w, L))
    have hj_src := (extChartAt IJet j₀).map_target hpt_tgt
    have hj_app := (extChartAt IJet j₀).right_inv hpt_tgt
    have hj1 := (extChartAt_firstJet_source_iff j₀ j).1 hj_src
    have htriv : ((trivializationAt (F × (E →L[ℝ] F))
        (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) j₀.proj j).2).2 = L := by
      have h2 := congrArg (fun p : E × (F × (E →L[ℝ] F)) ↦ p.2.2) hj_app
      rwa [extChartAt_firstJet_apply] at h2
    exact ⟨j, ⟨(mem_firstJetCorankStratum_iff_trivializationAt hj1).2 (htriv.symm ▸ hL),
      hj_src⟩, hj_app⟩

private theorem finrank_continuousLinearMap' {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Module.finrank ℝ (A →L[ℝ] B) = Module.finrank ℝ A * Module.finrank ℝ B := by
  rw [(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := A) (F' := B)).symm.finrank_eq,
    Module.finrank_linearMap]

/-- **Embedded submanifold structure of corank-`k` 1-jet strata.** On a finite-dimensional
boundaryless `C^{r+1}` manifold `(X, I)` (`r : ℕ∞ω`), for every finite-dimensional real normed
space `F` and `k ≤ min (finrank ℝ E) (finrank ℝ F)`, the corank-`k` stratum
`firstJetCorankStratum I F k` is a `C^r` embedded submanifold of `FirstJetSpace I F X` of
dimension `finrank ℝ E + finrank ℝ F + finrank ℝ E * finrank ℝ F - corankCodim`. -/
theorem isEmbeddedSubmanifold_firstJetCorankStratum
    [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F]
    {r : ℕ∞ω} [IsManifold I (r + 1) X] {k : ℕ}
    (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F)) :
    let _ : IsManifold I 1 X := .of_le (n := r + 1) le_add_self
    IsEmbeddedSubmanifold (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) r
      (Module.finrank ℝ E + Module.finrank ℝ F +
        Module.finrank ℝ E * Module.finrank ℝ F -
        corankCodim (Module.finrank ℝ E) (Module.finrank ℝ F) k)
      (firstJetCorankStratum (X := X) I F k) := by
  dsimp only
  have : IsManifold I 1 X := .of_le (n := r + 1) le_add_self
  have : IsManifold I r X := .of_le (n := r + 1) le_self_add
  have : ContMDiffVectorBundle r (F × (E →L[ℝ] F))
      (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) I :=
    TauCeti.FirstJetBundle.contMDiffVectorBundle I F (Bundle.Trivial X F)
  let dLin := Module.finrank ℝ E * Module.finrank ℝ F -
    corankCodim (Module.finrank ℝ E) (Module.finrank ℝ F) k
  let c := Module.finrank ℝ (E →L[ℝ] F) - dLin
  have hcod_le := corankCodim_le_mul hk
  have hc_eq : c = corankCodim (Module.finrank ℝ E) (Module.finrank ℝ F) k := by
    dsimp only [c, dLin]; rw [finrank_continuousLinearMap']; omega
  refine isEmbeddedSubmanifold_of_sliceCharts
    (F := E × F × (Fin dLin → ℝ)) (G := Fin c → ℝ) ?_ ?_ fun j₀ hj₀ ↦ ?_
  · simp only [Module.finrank_prod, Module.finrank_fin_fun, dLin]; omega
  · simp only [Module.finrank_prod, finrank_continuousLinearMap', Module.finrank_fin_fun, dLin,
      hc_eq]; omega
  · obtain ⟨eLin, hj₀_lin, hsliceLin, heLin, heLin_symm⟩ :=
      ((isEmbeddedSubmanifold_def _ _ _ _).1
        (isEmbeddedSubmanifold_linearCorankStratum (E := E) (F := F) r hk)).2 j₀.snd.2
        (mem_linearCorankStratum_iff.2 (mem_firstJetCorankStratum_iff.1 hj₀))
    let IJet := I.prod 𝓘(ℝ, F × (E →L[ℝ] F))
    let φ := (chartAt (ModelProd H (F × (E →L[ℝ] F))) j₀).transHomeomorph IJet.toHomeomorph
    let prodChart := (OpenPartialHomeomorph.refl E).prod ((OpenPartialHomeomorph.refl F).prod eLin)
    let perm : (E × (F × ((Fin dLin → ℝ) × (Fin c → ℝ)))) ≃L[ℝ]
        ((E × F × (Fin dLin → ℝ)) × (Fin c → ℝ)) :=
      { toFun := fun p ↦ ((p.1, p.2.1, p.2.2.1), p.2.2.2)
        invFun := fun q ↦ (q.1.1, q.1.2.1, (q.1.2.2, q.2))
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    let e := (φ.trans prodChart).transHomeomorph perm.toHomeomorph
    have hφ_src : φ.source = (extChartAt IJet j₀).source := by
      rw [OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source]
    have hφ_tgt : φ.target = (extChartAt IJet j₀).target := by
      ext w; simp only [φ, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
        ModelWithCorners.toHomeomorph_symm_apply, extChartAt_target, IJet.range_eq_univ,
        mem_inter_iff, mem_univ, and_true]
    have hj₀_e : j₀ ∈ e.source := by
      rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source, hφ_src]
      refine ⟨mem_extChartAt_source j₀, ?_⟩
      change extChartAt IJet j₀ j₀ ∈ Set.univ ×ˢ (Set.univ ×ˢ eLin.source)
      rw [extChartAt_firstJet_self j₀]; exact ⟨trivial, trivial, hj₀_lin⟩
    have hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin c → ℝ)))
        (firstJetCorankStratum I F k) := by
      refine TauCeti.isSliceChart_iff.2 fun j hj ↦ ?_
      rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
        hφ_src] at hj
      have hj_base := (extChartAt_firstJet_source_iff j₀ j).1 hj.1
      have hφj_snd : (φ j).2.2 = ((trivializationAt (F × (E →L[ℝ] F))
          (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) j₀.proj j).2).2 := by
        change (extChartAt IJet j₀ j).2.2 = _; rw [extChartAt_firstJet_apply]
      rw [mem_firstJetCorankStratum_iff_trivializationAt hj_base, ← hφj_snd,
        hsliceLin.mem_iff hj.2.2.2]
      simp only [mem_prod, mem_univ, mem_singleton_iff, true_and]; rfl
    have hφ_sm : ContMDiffOn IJet 𝓘(ℝ, E × (F × (E →L[ℝ] F))) r φ φ.source := by
      rw [hφ_src, extChartAt_source]; exact contMDiffOn_extChartAt (I := IJet) (x := j₀)
    have hφ_symm : ContMDiffOn 𝓘(ℝ, E × (F × (E →L[ℝ] F))) IJet r φ.symm φ.target := by
      rw [hφ_tgt]; exact contMDiffOn_extChartAt_symm (I := IJet) (x := j₀)
    have hprod_sm : ContMDiffOn 𝓘(ℝ, E × (F × (E →L[ℝ] F)))
        𝓘(ℝ, E × (F × ((Fin dLin → ℝ) × (Fin c → ℝ)))) r prodChart prodChart.source :=
      contMDiffOn_iff_contDiffOn.2 <| contDiff_fst.contDiffOn.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk ((contMDiffOn_iff_contDiffOn.1
          heLin).comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hp ↦ hp.2.2))
    have hprod_symm : ContMDiffOn 𝓘(ℝ, E × (F × ((Fin dLin → ℝ) × (Fin c → ℝ))))
        𝓘(ℝ, E × (F × (E →L[ℝ] F))) r prodChart.symm prodChart.target :=
      contMDiffOn_iff_contDiffOn.2 <| contDiff_fst.contDiffOn.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk ((contMDiffOn_iff_contDiffOn.1
          heLin_symm).comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hp ↦ hp.2.2))
    have he_symm_sub : ContMDiffOn 𝓘(ℝ, E × (F × ((Fin dLin → ℝ) × (Fin c → ℝ)))) IJet r
        (φ.trans prodChart).symm (φ.trans prodChart).target :=
      hφ_symm.comp (hprod_symm.mono fun _ h ↦ h.1) fun _ h ↦ h.2
    exact ⟨e, hj₀_e, hslice,
      perm.contDiff.contMDiff.comp_contMDiffOn
        (hprod_sm.comp (hφ_sm.mono fun _ h ↦ h.1) fun _ h ↦ h.2),
      he_symm_sub.comp perm.symm.contDiff.contMDiff.contMDiffOn fun _ h ↦ h⟩

/-- **Subfiber-bundle tangent space theorem.** For `j ∈ firstJetCorankStratum I F k`
(`k ≤ min (finrank ℝ E) (finrank ℝ F)`), a tangent vector `(v, w, H)` to `FirstJetSpace I F X` at
`j` lies in the intrinsic tangent subspace of `firstJetCorankStratum I F k` if and only if its
derivative component `H` lies in the intrinsic tangent subspace of `linearCorankStratum E F k` at
`j.2.2`. -/
theorem submanifoldTangentSubspace_firstJetCorankStratum
    [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold I 1 X] {k : ℕ}
    (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F))
    {j : FirstJetSpace I F X} (hj : j ∈ firstJetCorankStratum I F k)
    (v : E) (w : F) (H : E →L[ℝ] F) :
    ((v, w, H) : TangentSpace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j) ∈
      submanifoldTangentSubspace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
        (firstJetCorankStratum I F k) j ↔
      H ∈ submanifoldTangentSubspace 𝓘(ℝ, E →L[ℝ] F) (linearCorankStratum E F k) j.snd.2 := by
  have hmem_iff :
      ((v, w, H) : TangentSpace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j) ∈
        submanifoldTangentSubspace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
          (firstJetCorankStratum I F k) j ↔
      ((v, w, H) : E × (F × (E →L[ℝ] F))) ∈
        submanifoldTangentSubspace (𝓘(ℝ, E).prod (𝓘(ℝ, F).prod 𝓘(ℝ, E →L[ℝ] F)))
          ((extChartAt I j.proj).target ×ˢ (Set.univ ×ˢ linearCorankStratum E F k))
          (extChartAt I j.proj j.proj, j.snd.1, j.snd.2) := by
    rw [submanifoldTangentSubspace_def, submanifoldTangentSubspace_def,
      extChartAt_image_firstJetCorankStratum (I := I) (F := F) j k, extChartAt_firstJet_self j]
    have hself : extChartAt (𝓘(ℝ, E).prod (𝓘(ℝ, F).prod 𝓘(ℝ, E →L[ℝ] F)))
        (extChartAt I j.proj j.proj, j.snd.1, j.snd.2) = PartialEquiv.refl _ := by
      rw [extChartAt_prod, extChartAt_model_space_eq_id, extChartAt_prod,
        extChartAt_model_space_eq_id, extChartAt_model_space_eq_id,
        PartialEquiv.refl_prod_refl, PartialEquiv.refl_prod_refl]
    rw [hself]
    simp only [PartialEquiv.refl_source, inter_univ, PartialEquiv.refl_coe, image_id, id_eq]; rfl
  have hT_sub := isEmbeddedSubmanifold_isOpen (I := 𝓘(ℝ, E)) (r := 1)
    (isOpen_extChartAt_target (I := I) j.proj)
  have hF_sub := isEmbeddedSubmanifold_isOpen (I := 𝓘(ℝ, F)) (r := 1) (isOpen_univ (X := F))
  have hL_sub := isEmbeddedSubmanifold_linearCorankStratum (E := E) (F := F) 1 hk
  have hj_lin : j.snd.2 ∈ linearCorankStratum E F k :=
    mem_linearCorankStratum_iff.2 (mem_firstJetCorankStratum_iff.1 hj)
  have hj2 : ((j.snd.1, j.snd.2) : F × (E →L[ℝ] F)) ∈ Set.univ ×ˢ linearCorankStratum E F k :=
    ⟨trivial, hj_lin⟩
  rw [hmem_iff,
    submanifoldTangentSubspace_prod (r := 1) le_rfl hT_sub
      (isEmbeddedSubmanifold_prod hF_sub hL_sub) (mem_extChartAt_target j.proj) hj2,
    submanifoldTangentSubspace_prod (r := 1) le_rfl hF_sub hL_sub (mem_univ j.snd.1) hj_lin,
    submanifoldTangentSubspace_of_isOpen (isOpen_extChartAt_target j.proj)
        (mem_extChartAt_target j.proj),
    submanifoldTangentSubspace_of_isOpen isOpen_univ (mem_univ j.snd.1)]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨trivial, trivial, h⟩⟩

private theorem add_mem_sup_normed {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {p q : Submodule ℝ M} {x y : M} (hx : x ∈ p) (hy : y ∈ q) : x + y ∈ p ⊔ q :=
  Submodule.add_mem_sup hx hy

private theorem mem_sup_firstJetCorankStratum
    [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold I 1 X]
    {k : ℕ} (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F))
    {j : FirstJetSpace I F X} (hj : j ∈ firstJetCorankStratum I F k)
    {p : Submodule ℝ (TangentSpace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j)}
    {v₁ v : E} {w₁ w : F} {H₁ H : E →L[ℝ] F} (h1 : (v₁, (w₁, H₁)) ∈ p)
    (hH : H - H₁ ∈ submanifoldTangentSubspace 𝓘(ℝ, E →L[ℝ] F) (linearCorankStratum E F k) j.snd.2) :
    ((v, (w, H)) : TangentSpace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j) ∈
      p ⊔ submanifoldTangentSubspace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
        (firstJetCorankStratum I F k) j := by
  have h2 :=
    (submanifoldTangentSubspace_firstJetCorankStratum hk hj (v - v₁) (w - w₁) (H - H₁)).2 hH
  have hdec : ((v, (w, H)) : E × (F × (E →L[ℝ] F))) =
      (v₁, (w₁, H₁)) + (v - v₁, (w - w₁, H - H₁)) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [hdec]; exact add_mem_sup_normed h1 h2

/-! ### Parametric linear perturbation jet map -/

section ParametricLinearPerturbation

variable {Eₘ : Type*} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]

private theorem contDiffAt_of_contMDiffAt_boundaryless [I.Boundaryless]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} {u : X → G} {q : X} (hu : ContMDiffAt I 𝓘(ℝ, G) r u q) :
    ContDiffAt ℝ r (u ∘ (extChartAt I q).symm) (extChartAt I q q) := by
  have h1 := contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffAt_iff_source.1 hu)
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h1

private theorem eventually_mdifferentiableAt_of_contMDiffAt [I.Boundaryless] [IsManifold I 1 X]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : X → G} {q₀ : X} (hu : ContMDiffAt I 𝓘(ℝ, G) 1 u q₀) :
    ∀ᶠ q in 𝓝 q₀, MDifferentiableAt I 𝓘(ℝ, G) u q := by
  let uRep : E → G := u ∘ (extChartAt I q₀).symm
  have hev : ∀ᶠ z in 𝓝 (extChartAt I q₀ q₀), DifferentiableAt ℝ uRep z := by
    filter_upwards [(contDiffAt_of_contMDiffAt_boundaryless hu).eventually (by simp)] with z hz
    exact hz.differentiableAt one_ne_zero
  filter_upwards [(continuousAt_extChartAt q₀).preimage_mem_nhds hev,
    (chartAt H q₀).open_source.mem_nhds (mem_chart_source H q₀)] with q hq_diff hq_src
  have hcomp : MDifferentiableAt I 𝓘(ℝ, G) (uRep ∘ extChartAt I q₀) q :=
    (mdifferentiableAt_iff_differentiableAt.2 hq_diff).comp q
      ((contMDiffAt_extChartAt' (I := I) (x := q₀) hq_src).mdifferentiableAt one_ne_zero)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H q₀).open_source.mem_nhds hq_src] with y hy
  have hy' : y ∈ (extChartAt I q₀).source := by rwa [extChartAt_source]
  simp only [uRep, Function.comp_apply, (extChartAt I q₀).left_inv hy']

private theorem contMDiffAt_firstJetExt_add_linear_of_contMDiffAt [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I (r + 1) X]
    {f : X → Eₘ} {g : Eₘ → F} {q₀ : X} {T₀ : Eₘ →L[ℝ] F}
    (hf : ContMDiffAt I 𝓘(ℝ, Eₘ) (r + 1) f q₀)
    (hg : ContMDiffAt 𝓘(ℝ, Eₘ) 𝓘(ℝ, F) (r + 1) g (f q₀)) :
    let _ : IsManifold I 1 X := .of_le (n := r + 1) le_add_self
    ContMDiffAt (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) r
      (fun p : X × (Eₘ →L[ℝ] F) ↦ firstJetExt I F (fun x ↦ g (f x) + p.2 (f x)) p.1)
      (q₀, T₀) := by
  dsimp only
  have : IsManifold I 1 X := .of_le (n := r + 1) le_add_self
  have : IsManifold I r X := .of_le (n := r + 1) le_self_add
  let fRep := f ∘ (extChartAt I q₀).symm
  let hRep := (g ∘ f) ∘ (extChartAt I q₀).symm
  have hgf := hg.comp q₀ hf
  have hfRep_cd := contDiffAt_of_contMDiffAt_boundaryless hf
  have hhRep_cd := contDiffAt_of_contMDiffAt_boundaryless hgf
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_fst, ?_⟩
  change ContMDiffAt (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) 𝓘(ℝ, F × (E →L[ℝ] F)) r
    (fun p : X × (Eₘ →L[ℝ] F) ↦
      (trivializationAt (F × (E →L[ℝ] F)) (TauCeti.FirstJetBundle I F (Bundle.Trivial X F)) q₀
        (firstJetExt I F (fun x ↦ g (f x) + p.2 (f x)) p.1)).2) (q₀, T₀)
  have hf_ev := eventually_mdifferentiableAt_of_contMDiffAt (hf.of_le le_add_self)
  have hgf_ev := eventually_mdifferentiableAt_of_contMDiffAt (hgf.of_le le_add_self)
  have hfRep_ev : ∀ᶠ z in 𝓝 (extChartAt I q₀ q₀), DifferentiableAt ℝ fRep z :=
    ((hfRep_cd.of_le le_add_self).eventually (by simp)).mono fun _ hz ↦
      hz.differentiableAt one_ne_zero
  have hhRep_ev : ∀ᶠ z in 𝓝 (extChartAt I q₀ q₀), DifferentiableAt ℝ hRep z :=
    ((hhRep_cd.of_le le_add_self).eventually (by simp)).mono fun _ hz ↦
      hz.differentiableAt one_ne_zero
  have hfst : ContMDiffAt (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) I r Prod.fst (q₀, T₀) := contMDiffAt_fst
  have hfp := (hf.of_le le_self_add).comp (q₀, T₀) hfst
  have hval := ((hgf.of_le le_self_add).comp (q₀, T₀) hfst).add
    (isBoundedBilinearMap_apply.contDiff.contMDiff.contMDiffAt.comp (q₀, T₀)
      (contMDiffAt_snd.prodMk_space hfp))
  have hext := contMDiffAt_extChartAt.comp (q₀, T₀) hfst
  have hder := ((hhRep_cd.fderiv_right le_rfl).contMDiffAt.comp (q₀, T₀) hext).add
    ((ContinuousLinearMap.compL ℝ E Eₘ F).isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt.comp
      (q₀, T₀) (contMDiffAt_snd.prodMk_space
        ((hfRep_cd.fderiv_right le_rfl).contMDiffAt.comp (q₀, T₀) hext)))
  refine (hval.prodMk_space hder).congr_of_eventuallyEq ?_
  have hq_ev : ∀ᶠ q in 𝓝 q₀, q ∈ (chartAt H q₀).source ∧ MDifferentiableAt I 𝓘(ℝ, Eₘ) f q ∧
      MDifferentiableAt I 𝓘(ℝ, F) (g ∘ f) q ∧ DifferentiableAt ℝ fRep (extChartAt I q₀ q) ∧
      DifferentiableAt ℝ hRep (extChartAt I q₀ q) := by
    have hcont := continuousAt_extChartAt (I := I) q₀
    filter_upwards [(chartAt H q₀).open_source.mem_nhds (mem_chart_source H q₀),
      hf_ev, hgf_ev, hcont.preimage_mem_nhds hfRep_ev, hcont.preimage_mem_nhds hhRep_ev]
      with q h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hq_ev] with ⟨q, T⟩
    ⟨hq_src, hfq, hgfq, hfRep_q, hhRep_q⟩
  have hsum : MDifferentiableAt I 𝓘(ℝ, F) (fun x ↦ g (f x) + T (f x)) q := hgfq.add
    ((T.contDiff.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero).comp q hfq)
  rw [trivializationAt_firstJetExt_boundaryless hsum hq_src]
  exact Prod.ext rfl (hhRep_q.hasFDerivAt.fun_add
    (T.hasFDerivAt.comp (extChartAt I q₀ q) hfRep_q.hasFDerivAt)).fderiv

/-- **Regularity of the parametric linear perturbation jet map.** Given a `C^{r+1}` map
`f : X → Eₘ` into an open subset `V ⊆ Eₘ` and a `C^{r+1}` map `g : Eₘ → F` on `V`, the
parametrized 1-jet map `(q, T) ↦ firstJetExt I F (fun x ↦ g (f x) + T (f x)) q` is `C^r`. -/
theorem contMDiff_firstJetExt_add_linear [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I (r + 1) X]
    {V : Set Eₘ} (hV : IsOpen V) {f : X → Eₘ} {g : Eₘ → F}
    (hf : ContMDiff I 𝓘(ℝ, Eₘ) (r + 1) f) (hfV : ∀ x, f x ∈ V)
    (hg : ContMDiffOn 𝓘(ℝ, Eₘ) 𝓘(ℝ, F) (r + 1) g V) :
    let _ : IsManifold I 1 X := .of_le (n := r + 1) le_add_self
    ContMDiff (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) r
      (fun p : X × (Eₘ →L[ℝ] F) ↦ firstJetExt I F (fun x ↦ g (f x) + p.2 (f x)) p.1) := by
  dsimp only; rintro ⟨q₀, T₀⟩
  exact contMDiffAt_firstJetExt_add_linear_of_contMDiffAt (hf q₀)
    (hg.contMDiffAt (hV.mem_nhds (hfV q₀)))

private theorem exists_leftInverse_of_injective [FiniteDimensional ℝ Eₘ]
    {A : E →L[ℝ] Eₘ} (hA : Injective A) :
    ∃ P : Eₘ →L[ℝ] E, P.comp A = ContinuousLinearMap.id ℝ E := by
  let R := LinearMap.range A.toLinearMap
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl R
  let eA : E ≃ₗ[ℝ] R := LinearEquiv.ofBijective A.toLinearMap.rangeRestrict
    ⟨fun _ _ hxy ↦ hA (congrArg Subtype.val hxy), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let split := Submodule.prodEquivOfIsCompl R W hRW
  refine ⟨((eA.symm.toLinearMap.comp (LinearMap.fst ℝ R W)).comp
    split.symm.toLinearMap).toContinuousLinearMap, ContinuousLinearMap.ext fun x ↦ ?_⟩
  change eA.symm (split.symm (A x)).1 = x
  have hpair : split (⟨A x, ⟨x, rfl⟩⟩, 0) = A x := by simp [split]
  rw [split.symm_apply_eq.2 hpair.symm]; exact eA.symm_apply_apply x

/-- **Local transversality of the parametric linear perturbation jet map.** On a finite-dimensional
boundaryless `C²` manifold, if `f` and `g` are `C²` at `q` and `f q` respectively and
`mfderiv I 𝓘(ℝ, Eₘ) f q` is injective, then the parametrized 1-jet map
`Γ(x, T) = firstJetExt I F (fun y ↦ g (f y) + T (f y)) x` is transverse to
`firstJetCorankStratum I F k` at `(q, T)` whenever `Γ(q, T) ∈ firstJetCorankStratum I F k`. -/
theorem firstJetExt_add_linear_transverse_at
    [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Eₘ]
    [IsManifold I 2 X] {f : X → Eₘ} {g : Eₘ → F} {q : X} {T : Eₘ →L[ℝ] F} {k : ℕ}
    (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F))
    (hf : ContMDiffAt I 𝓘(ℝ, Eₘ) 2 f q) (hg : ContMDiffAt 𝓘(ℝ, Eₘ) 𝓘(ℝ, F) 2 g (f q))
    (hinj : Injective (mfderiv I 𝓘(ℝ, Eₘ) f q))
    (hmem : firstJetExt I F (fun x ↦ g (f x) + T (f x)) q ∈ firstJetCorankStratum I F k) :
    LinearMap.range
      (mfderiv (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
        (fun p : X × (Eₘ →L[ℝ] F) ↦ firstJetExt I F (fun x ↦ g (f x) + p.2 (f x)) p.1)
        (q, T)).toLinearMap ⊔
      submanifoldTangentSubspace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
        (firstJetCorankStratum I F k)
        (firstJetExt I F (fun x ↦ g (f x) + T (f x)) q) = ⊤ := by
  let Γ : X × (Eₘ →L[ℝ] F) → FirstJetSpace I F X :=
    fun p ↦ firstJetExt I F (fun x ↦ g (f x) + p.2 (f x)) p.1
  have hΓ_mdiff : MDifferentiableAt (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F))
      (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) Γ (q, T) := by
    have h2 : (1 : ℕ∞ω) + 1 = 2 := by norm_num
    have : IsManifold I ((1 : ℕ∞ω) + 1) X := by rwa [h2]
    exact (contMDiffAt_firstJetExt_add_linear_of_contMDiffAt (r := 1) (h2.symm ▸ hf)
      (h2.symm ▸ hg)).mdifferentiableAt one_ne_zero
  let ι : (Eₘ →L[ℝ] F) → X × (Eₘ →L[ℝ] F) := fun T' ↦ (q, T')
  have hι_has : HasMFDerivAt 𝓘(ℝ, Eₘ →L[ℝ] F) (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) ι T
      (ContinuousLinearMap.inr ℝ E (Eₘ →L[ℝ] F)) :=
    (hasMFDerivAt_const q T).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ, Eₘ →L[ℝ] F)) (x := T))
  have hcomp_has := hΓ_mdiff.hasMFDerivAt.comp T hι_has
  let A : E →L[ℝ] Eₘ := mfderiv I 𝓘(ℝ, Eₘ) f q
  have hfq_mdiff := hf.mdifferentiableAt two_ne_zero
  have hgfq_mdiff := (hg.comp q hf).mdifferentiableAt two_ne_zero
  have hfRep_diff := (contDiffAt_of_contMDiffAt_boundaryless hf).differentiableAt two_ne_zero
  have hhRep_diff :=
    (contDiffAt_of_contMDiffAt_boundaryless (hg.comp q hf)).differentiableAt two_ne_zero
  have hA_eq : fderiv ℝ (f ∘ (extChartAt I q).symm) (extChartAt I q q) = A := by
    rw [← firstJetExt_deriv_boundaryless, firstJetExt_deriv_eq_mfderiv hfq_mdiff]
  let L₀ : (Eₘ →L[ℝ] F) →L[ℝ] E × (F × (E →L[ℝ] F)) :=
    (0 : (Eₘ →L[ℝ] F) →L[ℝ] E).prod ((ContinuousLinearMap.apply ℝ F (f q)).prod
      ((ContinuousLinearMap.compL ℝ E Eₘ F).flip A))
  have hslice_has : HasMFDerivAt 𝓘(ℝ, Eₘ →L[ℝ] F) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) (Γ ∘ ι) T L₀ := by
    refine ⟨hΓ_mdiff.continuousAt.comp hι_has.continuousAt, ?_⟩
    rw [(modelWithCornersSelf ℝ (Eₘ →L[ℝ] F)).range_eq_univ, hasFDerivWithinAt_univ]
    have hwritten :
        writtenInExtChartAt 𝓘(ℝ, Eₘ →L[ℝ] F) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) T (Γ ∘ ι) =
          fun T' : Eₘ →L[ℝ] F ↦ (extChartAt I q q, (g (f q) + T' (f q),
            fderiv ℝ ((g ∘ f) ∘ (extChartAt I q).symm) (extChartAt I q q) + T'.comp A)) := by
      funext T'
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_apply, id_eq, Γ, ι]
      rw [extChartAt_firstJet_apply, firstJetExt_proj]
      have hq_base := mem_firstJet_trivializationAt_source
        (j := firstJetExt I F (fun x ↦ g (f x) + T' (f x)) q) (mem_chart_source H q)
      refine Prod.ext (by rw [Trivialization.coe_fst _ hq_base, firstJetExt_proj]) ?_
      have hsum : MDifferentiableAt I 𝓘(ℝ, F) (fun x ↦ g (f x) + T' (f x)) q := hgfq_mdiff.add
        ((T'.contDiff.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero).comp q hfq_mdiff)
      rw [trivializationAt_firstJetExt_boundaryless hsum (mem_chart_source H q)]
      refine Prod.ext rfl (by rw [← hA_eq]; exact (hhRep_diff.hasFDerivAt.fun_add
        (T'.hasFDerivAt.comp (extChartAt I q q) hfRep_diff.hasFDerivAt)).fderiv)
    rw [hwritten]
    have hval_df := (hasFDerivAt_const (g (f q)) T).fun_add
      (ContinuousLinearMap.apply ℝ F (f q)).hasFDerivAt
    have hder_df := (hasFDerivAt_const
      (fderiv ℝ ((g ∘ f) ∘ (extChartAt I q).symm) (extChartAt I q q)) T).fun_add
      ((ContinuousLinearMap.compL ℝ E Eₘ F).flip A).hasFDerivAt
    rw [zero_add] at hval_df hder_df
    exact (hasFDerivAt_const _ _).prodMk (hval_df.prodMk hder_df)
  have hmf_slice : ∀ dT : Eₘ →L[ℝ] F,
      (mfderiv (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) Γ (q, T)) (0, dT) =
        (0, (dT (f q), dT.comp A)) := fun dT ↦
    DFunLike.congr_fun (hasMFDerivAt_unique hcomp_has hslice_has) dT
  obtain ⟨P, hPA⟩ := exists_leftInverse_of_injective (A := A) hinj
  refine eq_top_iff.2 fun ⟨v, w, H⟩ _ ↦ ?_
  let dT : Eₘ →L[ℝ] F := H.comp P
  have hdT_comp : dT.comp A = H := by
    change (H.comp P).comp A = H
    rw [ContinuousLinearMap.comp_assoc, hPA, ContinuousLinearMap.comp_id]
  exact mem_sup_firstJetCorankStratum hk hmem
    ⟨(0, dT), by
      change (mfderiv (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) Γ (q, T)) (0, dT) = _
      rw [hmf_slice dT, hdT_comp]⟩
    (by rw [sub_self]; exact Submodule.zero_mem _)

/-- **Global `C^{r+1}` transversality of the parametric linear perturbation jet map.** For `1 ≤ r`,
`f : X → Eₘ` (`C^{r+1}` into open `V ⊆ Eₘ`), and `g : Eₘ → F` (`C^{r+1}` on `V`), if `df_q` is
injective and `Γ(q, T) ∈ firstJetCorankStratum I F k`, then `Γ` is transverse to
`firstJetCorankStratum I F k` at `(q, T)`. -/
theorem firstJetExt_add_linear_transverse
    [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Eₘ]
    {r : ℕ∞ω} [IsManifold I (r + 1) X] (hr : 1 ≤ r)
    {V : Set Eₘ} (hV : IsOpen V) {f : X → Eₘ} {g : Eₘ → F}
    (hf : ContMDiff I 𝓘(ℝ, Eₘ) (r + 1) f) (hfV : ∀ x, f x ∈ V)
    (hg : ContMDiffOn 𝓘(ℝ, Eₘ) 𝓘(ℝ, F) (r + 1) g V)
    {k : ℕ} (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F))
    {q : X} {T : Eₘ →L[ℝ] F} (hinj : Injective (mfderiv I 𝓘(ℝ, Eₘ) f q)) :
    let _ : IsManifold I 1 X := .of_le (n := r + 1) le_add_self
    firstJetExt I F (fun x ↦ g (f x) + T (f x)) q ∈ firstJetCorankStratum I F k →
    LinearMap.range
      (mfderiv (I.prod 𝓘(ℝ, Eₘ →L[ℝ] F)) (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
        (fun p : X × (Eₘ →L[ℝ] F) ↦ firstJetExt I F (fun x ↦ g (f x) + p.2 (f x)) p.1)
        (q, T)).toLinearMap ⊔
      submanifoldTangentSubspace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
        (firstJetCorankStratum I F k)
        (firstJetExt I F (fun x ↦ g (f x) + T (f x)) q) = ⊤ := by
  dsimp only
  have h2le : (2 : ℕ∞ω) ≤ r + 1 := (by norm_num : (2 : ℕ∞ω) = 1 + 1).trans_le (add_le_add_left hr 1)
  have : IsManifold I 2 X := .of_le h2le
  exact fun hmem ↦ firstJetExt_add_linear_transverse_at hk ((hf q).of_le h2le)
    ((hg.contMDiffAt (hV.mem_nhds (hfV q))).of_le h2le) hinj hmem

end ParametricLinearPerturbation

/-! ### Differential of `firstJetExt`, Morse transversality, and `S¹` chart characterization -/

/-- **Chart formula for the differential of a 1-jet extension.** On a boundaryless `C²` manifold,
if `h : X → F` is `C²` at `q`, then the differential of `firstJetExt I F h` at `q` sends `v : E`
to `(v, D hRep(x₀) v, D² hRep(x₀) v)` where `hRep = h ∘ (extChartAt I q).symm` and
`x₀ = extChartAt I q q`. -/
theorem mfderiv_firstJetExt_apply [I.Boundaryless] [IsManifold I 2 X]
    {h : X → F} {q : X} (hh : ContMDiffAt I 𝓘(ℝ, F) 2 h q) (v : E) :
    (mfderiv I (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) (firstJetExt I F h) q) v =
      (v,
        (fderiv ℝ (h ∘ (extChartAt I q).symm) (extChartAt I q q) v,
         fderiv ℝ (fderiv ℝ (h ∘ (extChartAt I q).symm)) (extChartAt I q q) v)) := by
  let hRep := h ∘ (extChartAt I q).symm
  let x₀ := extChartAt I q q
  have hhRep_cd := contDiffAt_of_contMDiffAt_boundaryless hh
  have hh_ev := eventually_mdifferentiableAt_of_contMDiffAt (hh.of_le one_le_two)
  have hcont : ContinuousAt (firstJetExt I F h) q := by
    have hsec : ContMDiffAt I (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) 1 (firstJetExt I F h) q := by
      rw [show firstJetExt I F h = fun y ↦ Bundle.TotalSpace.mk' (F × (E →L[ℝ] F)) y
        (TauCeti.FirstJetBundle.jet I F (V := Bundle.Trivial X F) h y) from rfl,
        Bundle.contMDiffAt_section_iff]
      have hder := (hhRep_cd.fderiv_right (m := 1) (by norm_num)).contMDiffAt.comp q
        contMDiffAt_extChartAt
      refine ((hh.of_le one_le_two).prodMk_space hder).congr_of_eventuallyEq ?_
      filter_upwards [hh_ev, (chartAt H q).open_source.mem_nhds (mem_chart_source H q)]
        with y hy_m hy_s using trivializationAt_firstJetExt_boundaryless hy_m hy_s
    exact hsec.continuousAt
  let D : E →L[ℝ] E × (F × (E →L[ℝ] F)) :=
    (ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ hRep x₀).prod (fderiv ℝ (fderiv ℝ hRep) x₀))
  have hhas : HasMFDerivAt I (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) (firstJetExt I F h) q D := by
    refine ⟨hcont, ?_⟩
    rw [I.range_eq_univ, hasFDerivWithinAt_univ]
    have hD_fderiv : HasFDerivAt (fun z : E ↦ (z, (hRep z, fderiv ℝ hRep z))) D x₀ :=
      (hasFDerivAt_id x₀).prodMk ((hhRep_cd.differentiableAt two_ne_zero).hasFDerivAt.prodMk
        (hhRep_cd.hasFDerivAt_fderiv le_rfl))
    refine hD_fderiv.congr_of_eventuallyEq ?_
    have hsymm_x₀ : (extChartAt I q).symm x₀ = q :=
      (extChartAt I q).left_inv (mem_extChartAt_source q)
    have hev_m := (continuousAt_extChartAt_symm q).eventually (by rwa [hsymm_x₀])
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q), hev_m]
      with z hz_tgt hz_m
    have hy_src : (extChartAt I q).symm z ∈ (chartAt H q).source := by
      have h1 := (extChartAt I q).map_target hz_tgt; rwa [extChartAt_source] at h1
    have hq_base := mem_firstJet_trivializationAt_source
      (j := firstJetExt I F h ((extChartAt I q).symm z)) hy_src
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_firstJet_apply,
      firstJetExt_proj]
    refine Prod.ext ?_ ?_
    · rw [Trivialization.coe_fst _ hq_base, firstJetExt_proj, (extChartAt I q).right_inv hz_tgt]
    · rw [trivializationAt_firstJetExt_boundaryless hz_m hy_src, (extChartAt I q).right_inv hz_tgt]
      rfl
  rw [hhas.mfderiv]; rfl

private theorem mem_sup_of_eq_top {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {p q : Submodule ℝ M} (h : p ⊔ q = ⊤) (x : M) :
    ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top)

/-- **Morse 1-jet transversality equivalence.** On a nontrivial finite-dimensional boundaryless
`C²` manifold `(X, I)`, a `C²` function `h : X → ℝ` has a nondegenerate critical point at `x` in
the sense of `TauCeti.IsManifoldNondegenerateCriticalPoint` if and only if its 1-jet
`firstJetExt I ℝ h x` lies in `firstJetCorankStratum I ℝ 1` and `firstJetExt I ℝ h` is transverse
to `firstJetCorankStratum I ℝ 1` at `x`. -/
theorem isManifoldNondegenerateCriticalPoint_iff_firstJetExt
    [FiniteDimensional ℝ E] [Nontrivial E] [I.Boundaryless] [IsManifold I 2 X]
    {h : X → ℝ} {x : X} (hh : ContMDiffAt I 𝓘(ℝ) 2 h x) :
    TauCeti.IsManifoldNondegenerateCriticalPoint I h x ↔
      firstJetExt I ℝ h x ∈ firstJetCorankStratum I ℝ 1 ∧
      LinearMap.range
        (mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (firstJetExt I ℝ h) x).toLinearMap ⊔
        submanifoldTangentSubspace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (firstJetCorankStratum I ℝ 1) (firstJetExt I ℝ h x) = ⊤ := by
  let hRep := h ∘ (extChartAt I x).symm
  let x₀ := extChartAt I x x
  have hk1 : (1 : ℕ) ≤ min (Module.finrank ℝ E) (Module.finrank ℝ ℝ) := by
    rw [Module.finrank_self, min_eq_right Module.finrank_pos]
  have hmem_iff : firstJetExt I ℝ h x ∈ firstJetCorankStratum I ℝ 1 ↔ fderiv ℝ hRep x₀ = 0 := by
    rw [mem_firstJetCorankStratum_iff, firstJetExt_deriv_boundaryless,
      linearCorank_eq_one_real_iff]
  have hinv_iff_surj :
      (fderiv ℝ (fderiv ℝ hRep) x₀).IsInvertible ↔ Surjective (fderiv ℝ (fderiv ℝ hRep) x₀) := by
    refine ⟨ContinuousLinearMap.IsInvertible.surjective, fun hsurj ↦ ?_⟩
    have hfin_eq : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
      rw [finrank_continuousLinearMap', Module.finrank_self, mul_one]
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ (fderiv ℝ hRep) x₀).toLinearMap
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).2 hsurj,
        hsurj⟩).toContinuousLinearEquiv, rfl⟩
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]; constructor
  · intro hnd
    have hmem := hmem_iff.2 hnd.fderiv_eq_zero
    refine ⟨hmem, eq_top_iff.2 fun ⟨v, w, H⟩ _ ↦ ?_⟩
    obtain ⟨u, hu⟩ := hinv_iff_surj.1 hnd.isInvertible H
    exact mem_sup_firstJetCorankStratum hk1 hmem
      ⟨u, by
        change (mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (firstJetExt I ℝ h) x) u = _
        rw [mfderiv_firstJetExt_apply hh u, hu]⟩
      (by rw [sub_self]; exact Submodule.zero_mem _)
  · rintro ⟨hmem, htrans⟩
    have hcrit := hmem_iff.1 hmem
    refine ⟨contDiffAt_of_contMDiffAt_boundaryless hh, hcrit, hinv_iff_surj.2 fun H ↦ ?_⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hsum⟩ := mem_sup_of_eq_top htrans (0, (0, H))
    obtain ⟨u, rfl⟩ := hp₁
    have hp₂_H : p₂.2.2 = 0 := by
      have hmem_lin : (firstJetExt I ℝ h x).snd.2 ∈ linearCorankStratum E ℝ 1 :=
        mem_linearCorankStratum_iff.2 (mem_firstJetCorankStratum_iff.1 hmem)
      have htan := (submanifoldTangentSubspace_linearCorankStratum hk1 hmem_lin p₂.2.2).1
        ((submanifoldTangentSubspace_firstJetCorankStratum hk1 hmem p₂.1 p₂.2.1 p₂.2.2).1 hp₂)
      have hderiv0 : (firstJetExt I ℝ h x).snd.2 = 0 := by
        rw [firstJetExt_deriv_boundaryless]; exact hcrit
      refine ContinuousLinearMap.ext fun w ↦ ?_
      obtain ⟨z, hz⟩ := hderiv0 ▸ htan w (by simp [hderiv0])
      simpa using hz.symm
    have h22 := congrArg (fun p : E × (ℝ × (E →L[ℝ] ℝ)) ↦ p.2.2) hsum
    change ((mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (firstJetExt I ℝ h) x) u).2.2 + p₂.2.2 = H
      at h22
    rw [mfderiv_firstJetExt_apply hh u, hp₂_H, add_zero] at h22
    exact ⟨u, h22⟩

/-- **Chart-level 1-jet transversality characterization for `S¹(X, F)`.** On a finite-dimensional
boundaryless `C²` manifold `(X, I)` with `finrank ℝ E ≤ finrank ℝ F`, a `C²` map `h : X → F`
satisfies `firstJetExt I F h q ∈ firstJetCorankStratum I F 1` and is transverse to
`firstJetCorankStratum I F 1` at `q` if and only if its local representative
`hRep = h ∘ (extChartAt I q).symm` at `x₀ = extChartAt I q q` has a 1-dimensional kernel
`ker (D hRep(x₀))` and for every nonzero `v ∈ ker (D hRep(x₀))`, the map `w ↦ D² hRep(x₀)(w, v)`
spans `F` together with `range (D hRep(x₀))`. -/
theorem firstJetExt_mem_and_transverse_corankOne_iff_chart
    [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold I 2 X]
    (hle : Module.finrank ℝ E ≤ Module.finrank ℝ F)
    {h : X → F} {q : X} (hh : ContMDiffAt I 𝓘(ℝ, F) 2 h q) :
    (firstJetExt I F h q ∈ firstJetCorankStratum I F 1 ∧
      LinearMap.range
        (mfderiv I (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) (firstJetExt I F h) q).toLinearMap ⊔
        submanifoldTangentSubspace (I.prod 𝓘(ℝ, F × (E →L[ℝ] F)))
          (firstJetCorankStratum I F 1) (firstJetExt I F h q) = ⊤) ↔
    let hRep := h ∘ (extChartAt I q).symm
    let x₀ := extChartAt I q q
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ hRep x₀).toLinearMap) = 1 ∧
      ∀ v ∈ LinearMap.ker (fderiv ℝ hRep x₀).toLinearMap, v ≠ 0 →
        LinearMap.range (((fderiv ℝ (fderiv ℝ hRep) x₀).flip v).toLinearMap) ⊔
          LinearMap.range (fderiv ℝ hRep x₀).toLinearMap = ⊤ := by
  dsimp only
  let hRep := h ∘ (extChartAt I q).symm
  let x₀ := extChartAt I q q
  let L₀ := fderiv ℝ hRep x₀
  let B := fderiv ℝ (fderiv ℝ hRep) x₀
  have hmem_iff : firstJetExt I F h q ∈ firstJetCorankStratum I F 1 ↔
      Module.finrank ℝ (LinearMap.ker L₀.toLinearMap) = 1 := by
    rw [mem_firstJetCorankStratum_iff, firstJetExt_deriv_boundaryless,
      linearCorank_eq_finrank_ker L₀ hle]
  have hderiv_eq : (firstJetExt I F h q).snd.2 = L₀ := firstJetExt_deriv_boundaryless h q
  by_cases hker1 : Module.finrank ℝ (LinearMap.ker L₀.toLinearMap) = 1
  · have hmem := hmem_iff.2 hker1
    have hmem_lin : (firstJetExt I F h q).snd.2 ∈ linearCorankStratum E F 1 :=
      mem_linearCorankStratum_iff.2 (mem_firstJetCorankStratum_iff.1 hmem)
    have hk1 : (1 : ℕ) ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F) := by
      rw [min_eq_left hle]
      have hleE : Module.finrank ℝ (LinearMap.ker L₀.toLinearMap) ≤ Module.finrank ℝ E :=
        Submodule.finrank_le _
      omega
    refine and_congr hmem_iff ⟨fun htrans v hvK hv0 ↦ ?_, fun hspan ↦ ?_⟩
    · refine eq_top_iff.2 fun y _ ↦ ?_
      have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
      obtain ⟨φ, hφ⟩ := exists_dual_vector ℝ v hnorm
      let H : E →L[ℝ] F := ((‖v‖⁻¹ : ℝ) • φ).smulRight y
      have hHv : H v = y := by
        simp only [H, ContinuousLinearMap.smulRight_apply, smul_apply, hφ.2,
          RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
        rw [inv_mul_cancel₀ hnorm, one_smul]
      obtain ⟨p₁, hp₁, p₂, hp₂, hsum⟩ := mem_sup_of_eq_top htrans (0, (0, H))
      obtain ⟨w, rfl⟩ := hp₁
      have hp₂_tan := (submanifoldTangentSubspace_linearCorankStratum hk1 hmem_lin p₂.2.2).1
        ((submanifoldTangentSubspace_firstJetCorankStratum hk1 hmem p₂.1 p₂.2.1 p₂.2.2).1 hp₂)
      rw [hderiv_eq] at hp₂_tan
      have h22 := congrArg (fun p : E × (F × (E →L[ℝ] F)) ↦ p.2.2 v) hsum
      change (((mfderiv I (I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) (firstJetExt I F h) q) w).2.2 + p₂.2.2) v =
        H v at h22
      rw [mfderiv_firstJetExt_apply hh w, add_apply, hHv] at h22
      rw [← h22]; exact Submodule.add_mem_sup ⟨w, rfl⟩ (hp₂_tan v hvK)
    · obtain ⟨⟨v₀, hv₀K⟩, hv₀_ne, hv₀_span⟩ := finrank_eq_one_iff'.1 hker1
      have hv₀0 : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
      refine eq_top_iff.2 fun ⟨u, y, H⟩ _ ↦ ?_
      obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := mem_sup_of_eq_top (hspan v₀ hv₀K hv₀0) (H v₀)
      obtain ⟨w, rfl⟩ := hy₁
      have hH_sub : H - B w ∈ submanifoldTangentSubspace 𝓘(ℝ, E →L[ℝ] F)
          (linearCorankStratum E F 1) (firstJetExt I F h q).snd.2 := by
        rw [submanifoldTangentSubspace_linearCorankStratum hk1 hmem_lin, hderiv_eq]
        intro v hvK
        obtain ⟨c, hc⟩ := hv₀_span ⟨v, hvK⟩
        have hv_eq : v = c • v₀ := (congrArg Subtype.val hc).symm
        rw [hv_eq, map_smul, sub_apply]
        have hdiff : H v₀ - B w v₀ = y₂ := by
          change B w v₀ + y₂ = H v₀ at hsum; rw [← hsum, add_sub_cancel_left]
        rw [hdiff]; exact Submodule.smul_mem _ c hy₂
      exact mem_sup_firstJetCorankStratum hk1 hmem ⟨w, mfderiv_firstJetExt_apply hh w⟩ hH_sub
  · exact iff_of_false (fun h ↦ hker1 (hmem_iff.1 h.1)) (fun h ↦ hker1 h.1)

end TrivialBundleCoordChange

/-! ### Nontrivial witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: for `h(x) = x^2` on `ℝ`, the 1-jet at `0` belongs to
`firstJetCorankStratum 𝓘(ℝ) ℝ 1` and `j¹h` is transverse to it at `0`. -/
theorem firstJetExt_sq_mem_corankOne_zero :
    firstJetExt 𝓘(ℝ) ℝ (fun x : ℝ ↦ x ^ 2) 0 ∈ firstJetCorankStratum 𝓘(ℝ) ℝ 1 ∧
      LinearMap.range
        (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ)))
          (firstJetExt 𝓘(ℝ) ℝ (fun x : ℝ ↦ x ^ 2)) 0).toLinearMap ⊔
        submanifoldTangentSubspace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ)))
          (firstJetCorankStratum 𝓘(ℝ) ℝ 1)
          (firstJetExt 𝓘(ℝ) ℝ (fun x : ℝ ↦ x ^ 2) 0) = ⊤ := by
  have hh : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun x : ℝ ↦ x ^ 2) 0 :=
    (contDiff_id.pow 2).contMDiff.contMDiffAt
  rw [← isManifoldNondegenerateCriticalPoint_iff_firstJetExt hh,
    TauCeti.isManifoldNondegenerateCriticalPoint_modelSpace_iff,
    show (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ x x from
      funext fun x ↦ sq x]
  refine ContinuousLinearMap.isNondegenerateCriticalPoint_apply_self
    (ContinuousLinearMap.mul ℝ ℝ) ?_
  rw [show (ContinuousLinearMap.mul ℝ ℝ).flip + ContinuousLinearMap.mul ℝ ℝ =
      (2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ from
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [two_smul]]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ((2 : ℝ)⁻¹ • ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))) ?_
    (ContinuousLinearMap.ext fun _ ↦ by simp)
  refine ContinuousLinearMap.ext fun f ↦ ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.apply_apply, smul_eq_mul]
  have hfx : f x = x * f 1 := by simpa only [smul_eq_mul, mul_one] using f.map_smul x (1 : ℝ)
  rw [hfx]; ring

/-- Negative witness: for `h(x) = x` on `ℝ`, the 1-jet at `0` does not belong to
`firstJetCorankStratum 𝓘(ℝ) ℝ 1`. -/
theorem firstJetExt_id_notMem_corankOne_zero :
    firstJetExt 𝓘(ℝ) ℝ (fun x : ℝ ↦ x) 0 ∉ firstJetCorankStratum 𝓘(ℝ) ℝ 1 := by
  rw [mem_firstJetCorankStratum_iff, firstJetExt_deriv_boundaryless, linearCorank_eq_one_real_iff,
    show (fun x : ℝ ↦ x) ∘ (extChartAt 𝓘(ℝ) (0 : ℝ)).symm = id from funext fun _ ↦ by simp,
    fderiv_id]
  intro h; simpa using DFunLike.congr_fun h (1 : ℝ)

end Witnesses

end Manifold
