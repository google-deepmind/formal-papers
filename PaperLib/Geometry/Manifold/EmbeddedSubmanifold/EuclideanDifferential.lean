module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Euclidean Tangent Subspaces, Intrinsic Differentials, and Pointwise `C^1` Norms

Intrinsic differential calculus on subsets and embedded submanifolds
`N ⊆ EuclideanSpace ℝ (Fin n)`.

1. **Euclidean tangent subspace**: `Manifold.euclideanTangentSubspace N x` is the linear span of
   the tangent cone `tangentConeAt ℝ N x` in `EuclideanSpace ℝ (Fin n)`. It is linearly
   equivalent to the chart-based intrinsic tangent subspace
   `Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N x` via
   `Manifold.euclideanTangentSubspaceEquiv`, has dimension `d` at every point `x ∈ N` of a
   `d`-dimensional `C^r` embedded submanifold (`1 ≤ r`), is invariant under intersection with open
   neighborhoods (`Manifold.euclideanTangentSubspace_isOpen_inter`), and equals the range of the
   derivative of any `C^r` slice parameterization `u ↦ e.symm (u, 0)`
   (`Manifold.range_fderiv_sliceParam_eq_euclideanTangentSubspace`), whose derivative is injective
   (`Manifold.injective_fderiv_sliceParam`).
2. **Intrinsic differential along `N`**: `Manifold.submanifoldFDeriv N f x` restricts
   `fderivWithin ℝ f N x` to `Manifold.euclideanTangentSubspace N x`. Even without
   `UniqueDiffWithinAt ℝ N x`, any `HasFDerivWithinAt` witness `L` along `N` uniquely determines
   `submanifoldFDeriv N f x` (`Manifold.submanifoldFDeriv_eq_of_hasFDerivWithinAt`), yielding
   local-extension agreement, congruence, identity, linearity, tangent-cone preservation, and
   the chain rule.
3. **Pointwise `C^1` norms**: `Manifold.pointwiseMapNorm`, `Manifold.submanifoldDerivNorm`, and
   `Manifold.submanifoldC1Norm` quantify the pointwise value, intrinsic derivative operator norm,
   and their sum along `N`, controlling displacement and tangential derivative perturbation under
   `submanifoldC1Norm N (fun y ↦ h y - y) x < c`.
4. **Nontrivial witnesses**: positive and negative witnesses on `Set.univ ⊆ ℝ^n` and on the
   coordinate axis `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}`, exhibiting tangential vs. normal
   vectors, a nontrivial `submanifoldC1Norm`, and vanishing intrinsic differential of a map with
   nonzero ambient differential.

## Main declarations

- `Manifold.euclideanTangentSubspace`, `Manifold.euclideanTangentSubspace_def`,
  `Manifold.mem_euclideanTangentSubspace_iff`,
  `Manifold.tangentConeAt_subset_euclideanTangentSubspace`,
  `Manifold.euclideanTangentSubspace_mono`, `Manifold.euclideanTangentSubspace_isOpen_inter`,
  `Manifold.euclideanTangentSubspace_of_isOpen`,
  `Manifold.mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace`,
  `Manifold.euclideanTangentSubspaceEquiv`, `Manifold.coe_euclideanTangentSubspaceEquiv_apply`,
  `Manifold.coe_euclideanTangentSubspaceEquiv_symm_apply`,
  `Manifold.IsEmbeddedSubmanifold.finrank_euclideanTangentSubspace`.
- `Manifold.sliceChart_fderiv_inv`, `Manifold.sliceParam_fderiv`,
  `Manifold.injective_fderiv_sliceParam`,
  `Manifold.range_fderiv_sliceParam_eq_euclideanTangentSubspace`,
  `Manifold.fderiv_sliceParam_mem_euclideanTangentSubspace`.
- `Manifold.submanifoldFDeriv`, `Manifold.submanifoldFDeriv_def`,
  `Manifold.submanifoldFDeriv_apply`, `Manifold.submanifoldFDeriv_eq_of_hasFDerivWithinAt`,
  `Manifold.submanifoldFDeriv_eq_of_differentiableAt`,
  `Manifold.submanifoldFDeriv_eq_of_hasFDerivAt_of_eqOn`, `Manifold.submanifoldFDeriv_congr`,
  `Manifold.submanifoldFDeriv_id`, `Manifold.submanifoldFDeriv_id_apply`,
  `Manifold.submanifoldFDeriv_add`, `Manifold.submanifoldFDeriv_sub`,
  `Manifold.submanifoldFDeriv_mem_tangent`, `Manifold.submanifoldFDeriv_comp_apply`.
- `Manifold.pointwiseMapNorm`, `Manifold.pointwiseMapNorm_def`,
  `Manifold.pointwiseMapNorm_apply`, `Manifold.submanifoldDerivNorm`,
  `Manifold.submanifoldDerivNorm_def`, `Manifold.submanifoldDerivNorm_apply`,
  `Manifold.submanifoldC1Norm`, `Manifold.submanifoldC1Norm_def`,
  `Manifold.submanifoldC1Norm_apply`, `Manifold.pointwiseMapNorm_le_submanifoldC1Norm`,
  `Manifold.submanifoldDerivNorm_le_submanifoldC1Norm`,
  `Manifold.norm_sub_lt_of_submanifoldC1Norm_lt`,
  `Manifold.norm_submanifoldFDeriv_sub_lt_of_submanifoldC1Norm_lt`.
- `Manifold.euclideanTangentSubspace_univ`, `Manifold.mem_euclideanTangentSubspace_coordLine`,
  `Manifold.not_mem_euclideanTangentSubspace_coordLine`,
  `Manifold.submanifoldC1Norm_smul_coordLine`,
  `Manifold.submanifoldFDeriv_normalProj_coordLine_eq_zero`.

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

/-! ### Euclidean tangent subspaces and slice parameterizations -/

section TangentSubspace

/-- The Euclidean tangent subspace of `N ⊆ EuclideanSpace ℝ (Fin n)` at `x`, defined as the
linear span of its tangent cone `tangentConeAt ℝ N x`. -/
noncomputable def euclideanTangentSubspace {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (tangentConeAt ℝ N x)

/-- Definitional unfolding of `Manifold.euclideanTangentSubspace`. -/
theorem euclideanTangentSubspace_def {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanTangentSubspace N x = Submodule.span ℝ (tangentConeAt ℝ N x) := by
  rfl

/-- Membership characterization for `Manifold.euclideanTangentSubspace`. -/
@[simp, grind =]
theorem mem_euclideanTangentSubspace_iff {n : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))} {x u : EuclideanSpace ℝ (Fin n)} :
    u ∈ euclideanTangentSubspace N x ↔ u ∈ Submodule.span ℝ (tangentConeAt ℝ N x) := by
  rfl

/-- The tangent cone is contained in `Manifold.euclideanTangentSubspace`. -/
theorem tangentConeAt_subset_euclideanTangentSubspace {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    tangentConeAt ℝ N x ⊆ (euclideanTangentSubspace N x : Set (EuclideanSpace ℝ (Fin n))) :=
  Submodule.subset_span

/-- Monotonicity of `Manifold.euclideanTangentSubspace` with respect to set inclusion. -/
theorem euclideanTangentSubspace_mono {n : ℕ}
    {N₁ N₂ : Set (EuclideanSpace ℝ (Fin n))} (hN : N₁ ⊆ N₂) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanTangentSubspace N₁ x ≤ euclideanTangentSubspace N₂ x :=
  Submodule.span_mono (tangentConeAt_mono hN)

/-- Membership in `Manifold.submanifoldTangentSubspace` on Euclidean space coincides with
membership in `Manifold.euclideanTangentSubspace`. -/
theorem mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace {n : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))} {x v : EuclideanSpace ℝ (Fin n)} :
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) ∈
      submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N x ↔
        v ∈ euclideanTangentSubspace N x := by
  rw [submanifoldTangentSubspace_def, euclideanTangentSubspace_def]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ,
    PartialEquiv.refl_coe, image_id', id_eq]
  rfl

/-- Intersecting with an open neighborhood does not change
`Manifold.euclideanTangentSubspace`. -/
theorem euclideanTangentSubspace_isOpen_inter {n : ℕ}
    {N U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) :
    euclideanTangentSubspace (N ∩ U) x = euclideanTangentSubspace N x := by
  ext v
  rw [← mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace,
    ← mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace,
    submanifoldTangentSubspace_inter_isOpen hU hxU]

/-- At every point `x ∈ U` of an open subset `U ⊆ EuclideanSpace ℝ (Fin n)`,
`Manifold.euclideanTangentSubspace U x` is the full space `⊤`. -/
theorem euclideanTangentSubspace_of_isOpen {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) :
    euclideanTangentSubspace U x = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace,
    submanifoldTangentSubspace_of_isOpen hU hxU]
  trivial

/-- Canonical linear equivalence identifying `Manifold.submanifoldTangentSubspace` on
`EuclideanSpace ℝ (Fin n)` with `Manifold.euclideanTangentSubspace`. -/
noncomputable def euclideanTangentSubspaceEquiv {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N x ≃ₗ[ℝ]
      euclideanTangentSubspace N x where
  toFun u := ⟨u.val, mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace.1 u.property⟩
  invFun u := ⟨u.val, mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace.2 u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward application of `Manifold.euclideanTangentSubspaceEquiv` preserves underlying
vectors. -/
@[simp, grind =]
theorem coe_euclideanTangentSubspaceEquiv_apply {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (u : submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N x) :
    ((euclideanTangentSubspaceEquiv N x u : euclideanTangentSubspace N x) :
      EuclideanSpace ℝ (Fin n)) = u.val := by
  rfl

/-- Inverse application of `Manifold.euclideanTangentSubspaceEquiv` preserves underlying
vectors. -/
@[simp, grind =]
theorem coe_euclideanTangentSubspaceEquiv_symm_apply {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (u : euclideanTangentSubspace N x) :
    (((euclideanTangentSubspaceEquiv N x).symm u :
      submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N x) :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) =
      (u.val : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) := by
  rfl

/-- At every point `x ∈ N` of a `d`-dimensional `C^r` embedded submanifold (`1 ≤ r`),
`Manifold.euclideanTangentSubspace N x` has dimension `d`. -/
theorem IsEmbeddedSubmanifold.finrank_euclideanTangentSubspace {n d : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (hN : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N) :
    Module.finrank ℝ (euclideanTangentSubspace N x) = d :=
  (euclideanTangentSubspaceEquiv N x).symm.finrank_eq.trans
    (hN.finrank_submanifoldTangentSubspace hr hx)

/-- In a `C^r` (`1 ≤ r`) chart `e` between normed spaces around `x ∈ e.source`, both `e` and
`e.symm` are differentiable at `x` and `e x` respectively, with mutually inverse Fréchet
derivatives. -/
theorem sliceChart_fderiv_inv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞ω} (hr : 1 ≤ r)
    {x : E} {e : OpenPartialHomeomorph E F} (hx : x ∈ e.source)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) r e.symm e.target) :
    DifferentiableAt ℝ e x ∧ DifferentiableAt ℝ e.symm (e x) ∧
      (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ F := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hed : DifferentiableAt ℝ e x :=
    ((contMDiffOn_iff_contDiffOn.1 he).contDiffAt
      (e.open_source.mem_nhds hx)).differentiableAt hr0
  have hesd : DifferentiableAt ℝ e.symm (e x) :=
    ((contMDiffOn_iff_contDiffOn.1 hesymm).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).differentiableAt hr0
  have hcomp1 : HasFDerivAt (e.symm ∘ e)
      ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) x :=
    hesd.hasFDerivAt.comp x hed.hasFDerivAt
  have hid1 : id =ᶠ[𝓝 x] (e.symm ∘ e) := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact (e.left_inv hz).symm
  have h1 : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E :=
    hcomp1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hid1.symm)
  have hcomp2 : HasFDerivAt (e ∘ e.symm)
      ((fderiv ℝ e (e.symm (e x))).comp (fderiv ℝ e.symm (e x))) (e x) :=
    (by rwa [e.left_inv hx] : DifferentiableAt ℝ e (e.symm (e x))).hasFDerivAt.comp (e x)
      hesd.hasFDerivAt
  have hid2 : id =ᶠ[𝓝 (e x)] (e ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with w hw
    exact (e.right_inv hw).symm
  have h2 : (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ F := by
    rw [e.left_inv hx] at hcomp2
    exact hcomp2.unique ((hasFDerivAt_id (e x)).congr_of_eventuallyEq hid2.symm)
  exact ⟨hed, hesd, h1, h2⟩

/-- In a `C^r` (`1 ≤ r`) slice chart `e` flattening `N` onto `F × {0}` around `x ∈ N`, the
slice parameterization `u ↦ e.symm (u, 0)` has derivative `(fderiv ℝ e.symm (e x)).comp inl` at
`(e x).1`. -/
theorem sliceParam_fderiv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} (hr : 1 ≤ r) {N : Set E} {x : E} {e : OpenPartialHomeomorph E (F × G)}
    (hx : x ∈ e.source) (hxN : x ∈ N)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) N)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    fderiv ℝ (fun u : F ↦ e.symm (u, 0)) (e x).1 =
      (fderiv ℝ e.symm (e x)).comp (ContinuousLinearMap.inl ℝ F G) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hesd : DifferentiableAt ℝ e.symm (e x) :=
    ((contMDiffOn_iff_contDiffOn.1 hesymm).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).differentiableAt hr0
  have hx2 : (e x).2 = 0 := ((hslice.mem_iff hx).1 hxN).2
  have hex : ((e x).1, (0 : G)) = e x := Prod.ext rfl hx2.symm
  have hesd' : HasFDerivAt e.symm (fderiv ℝ e.symm (e x))
      ((ContinuousLinearMap.inl ℝ F G) (e x).1) := by
    simpa only [ContinuousLinearMap.inl_apply, hex] using hesd.hasFDerivAt
  exact (hesd'.comp (e x).1 (ContinuousLinearMap.inl ℝ F G).hasFDerivAt).fderiv

/-- In a `C^r` (`1 ≤ r`) slice chart `e` of `N` around `x ∈ N`, the slice parameterization
`g u = e.symm (u, 0)` has injective derivative at `(e x).1`. -/
theorem injective_fderiv_sliceParam {n d k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {N : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × (Fin k → ℝ))}
    (hx : x ∈ e.source) (hxN : x ∈ N)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin k → ℝ))) N)
    (he : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ)) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r e.symm e.target) :
    Function.Injective (fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) (e x).1) := by
  obtain ⟨-, -, -, hcomp2⟩ := sliceChart_fderiv_inv hr hx he hesymm
  rw [sliceParam_fderiv hr hx hxN hslice hesymm]
  intro u₁ u₂ hu
  have h1 := congrArg (fderiv ℝ e x) hu
  simp only [ContinuousLinearMap.comp_apply] at h1
  have h2 := DFunLike.congr_fun hcomp2 (u₁, (0 : Fin k → ℝ))
  have h3 := DFunLike.congr_fun hcomp2 (u₂, (0 : Fin k → ℝ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.inl_apply] at h1 h2 h3
  exact congrArg Prod.fst (h2.symm.trans (h1.trans h3))

/-- In a `C^r` (`1 ≤ r`) slice chart `e` of `N` around `x ∈ N`, the range of the derivative of
the slice parameterization `g u = e.symm (u, 0)` at `(e x).1` equals
`Manifold.euclideanTangentSubspace N x`. -/
theorem range_fderiv_sliceParam_eq_euclideanTangentSubspace {n d k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {N : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × (Fin k → ℝ))}
    (hx : x ∈ e.source) (hxN : x ∈ N)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin k → ℝ))) N)
    (he : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ)) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r e.symm e.target) :
    (fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) (e x).1).range =
      euclideanTangentSubspace N x := by
  obtain ⟨hed, -, hcomp1, hcomp2⟩ := sliceChart_fderiv_inv hr hx he hesymm
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r (EuclideanSpace ℝ (Fin n)) := inferInstance
  have he_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ)) e x :=
    (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt hr0
  have hmf_eq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ)) e x = fderiv ℝ e x := by
    rw [he_md.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, Function.id_comp, id_eq]
    rfl
  have hker := submanifoldTangentSubspace_eq_ker_snd_mfderiv
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hr hx hxN hslice he hesymm
  ext w
  rw [← mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace, hker, hmf_eq,
    sliceParam_fderiv hr hx hxN hslice hesymm]
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  change (∃ u : Fin d → ℝ, (fderiv ℝ e.symm (e x)) (u, 0) = w) ↔ (fderiv ℝ e x w).2 = 0
  constructor
  · rintro ⟨u, rfl⟩
    have h := DFunLike.congr_fun hcomp2 (u, (0 : Fin k → ℝ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [h]
  · intro hw
    refine ⟨(fderiv ℝ e x w).1, ?_⟩
    have hprod : ((fderiv ℝ e x w).1, (0 : Fin k → ℝ)) = fderiv ℝ e x w := Prod.ext rfl hw.symm
    rw [hprod]
    exact DFunLike.congr_fun hcomp1 w

/-- The slice-parameterization derivative sends every vector in `Fin d → ℝ` into
`Manifold.euclideanTangentSubspace N x`. -/
theorem fderiv_sliceParam_mem_euclideanTangentSubspace {n d k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {N : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × (Fin k → ℝ))}
    (hx : x ∈ e.source) (hxN : x ∈ N)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin k → ℝ))) N)
    (he : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ)) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin k → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r e.symm e.target)
    (v : Fin d → ℝ) :
    fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) (e x).1 v ∈ euclideanTangentSubspace N x := by
  rw [← range_fderiv_sliceParam_eq_euclideanTangentSubspace hr hx hxN hslice he hesymm]
  exact LinearMap.mem_range_self _ v

end TangentSubspace

/-! ### Intrinsic differential along Euclidean subsets -/

section IntrinsicDifferential

/-- Intrinsic differential of `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` along
`N` at `x`, obtained by restricting `fderivWithin ℝ f N x` to
`Manifold.euclideanTangentSubspace N x`. Because any two `HasFDerivWithinAt` derivatives along
`N` agree on `tangentConeAt ℝ N x` and hence on its linear span, this is independent of the
choice of ambient extension. -/
noncomputable def submanifoldFDeriv {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanTangentSubspace N x →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (fderivWithin ℝ f N x).comp (euclideanTangentSubspace N x).subtypeL

/-- Definitional unfolding of `Manifold.submanifoldFDeriv`. -/
theorem submanifoldFDeriv_def {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldFDeriv N f x =
      (fderivWithin ℝ f N x).comp (euclideanTangentSubspace N x).subtypeL := by
  rfl

/-- Evaluation of `Manifold.submanifoldFDeriv` on a tangent vector. -/
@[simp, grind =]
theorem submanifoldFDeriv_apply {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : euclideanTangentSubspace N x) :
    submanifoldFDeriv N f x u = fderivWithin ℝ f N x u := by
  rfl

/-- Uniqueness of `Manifold.submanifoldFDeriv` from any `HasFDerivWithinAt` witness along `N`,
requiring no `UniqueDiffWithinAt` hypothesis. -/
theorem submanifoldFDeriv_eq_of_hasFDerivWithinAt {n k : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)} (hL : HasFDerivWithinAt f L N x) :
    submanifoldFDeriv N f x = L.comp (euclideanTangentSubspace N x).subtypeL := by
  have hEq : EqOn (fderivWithin ℝ f N x) L (tangentConeAt ℝ N x) :=
    hL.differentiableWithinAt.hasFDerivWithinAt.unique_on hL
  refine ContinuousLinearMap.ext fun ⟨u, hu⟩ ↦ ?_
  simp only [submanifoldFDeriv_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [euclideanTangentSubspace_def] at hu
  induction hu using Submodule.span_induction with
  | mem y hy => exact hEq hy
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [hy]

/-- When `f` is differentiable at `x`, `Manifold.submanifoldFDeriv N f x` is the restriction of
`fderiv ℝ f x` to `Manifold.euclideanTangentSubspace N x`. -/
theorem submanifoldFDeriv_eq_of_differentiableAt {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    submanifoldFDeriv N f x =
      (fderiv ℝ f x).comp (euclideanTangentSubspace N x).subtypeL :=
  submanifoldFDeriv_eq_of_hasFDerivWithinAt hf.hasFDerivAt.hasFDerivWithinAt

/-- When `f` agrees on `N ∩ W` (`W ∈ 𝓝 x`, `x ∈ N`) with an ambient function `F` satisfying
`HasFDerivAt F L x`, `Manifold.submanifoldFDeriv N f x` equals the restriction of `L`. -/
theorem submanifoldFDeriv_eq_of_hasFDerivAt_of_eqOn {n k : ℕ}
    {N W : Set (EuclideanSpace ℝ (Fin n))}
    {f F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N) (hW : W ∈ 𝓝 x)
    (hF : HasFDerivAt F L x) (heq : Set.EqOn F f (N ∩ W)) :
    submanifoldFDeriv N f x = L.comp (euclideanTangentSubspace N x).subtypeL := by
  have hfW : HasFDerivWithinAt f L (N ∩ W) x :=
    hF.hasFDerivWithinAt.congr (fun y hy ↦ (heq hy).symm)
      (heq ⟨hx, mem_of_mem_nhds hW⟩).symm
  have hfN : HasFDerivWithinAt f L N x :=
    hfW.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hW))
  exact submanifoldFDeriv_eq_of_hasFDerivWithinAt hfN

/-- Congruence of `Manifold.submanifoldFDeriv` when two maps agree on `N` near `x ∈ N`. -/
theorem submanifoldFDeriv_congr {n k : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)} (hfg : Set.EqOn f g N) (hx : x ∈ N) :
    submanifoldFDeriv N f x = submanifoldFDeriv N g x := by
  rw [submanifoldFDeriv_def, submanifoldFDeriv_def, fderivWithin_congr hfg (hfg hx)]

/-- The intrinsic differential of the identity map is the tangent-subspace inclusion. -/
@[simp]
theorem submanifoldFDeriv_id {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldFDeriv N (fun y ↦ y) x = (euclideanTangentSubspace N x).subtypeL :=
  (submanifoldFDeriv_eq_of_hasFDerivWithinAt (hasFDerivAt_id x).hasFDerivWithinAt).trans
    (ContinuousLinearMap.id_comp _)

/-- Evaluation of the intrinsic differential of the identity map. -/
@[grind =]
theorem submanifoldFDeriv_id_apply {n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (u : euclideanTangentSubspace N x) :
    submanifoldFDeriv N (fun y ↦ y) x u = u := by
  simp [submanifoldFDeriv_id]

/-- Additivity of `Manifold.submanifoldFDeriv` without requiring `UniqueDiffWithinAt`. -/
theorem submanifoldFDeriv_add {n k : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableWithinAt ℝ f N x) (hg : DifferentiableWithinAt ℝ g N x) :
    submanifoldFDeriv N (fun y ↦ f y + g y) x =
      submanifoldFDeriv N f x + submanifoldFDeriv N g x := by
  have hadd : HasFDerivWithinAt (fun y ↦ f y + g y)
      (fderivWithin ℝ f N x + fderivWithin ℝ g N x) N x :=
    hf.hasFDerivWithinAt.add hg.hasFDerivWithinAt
  rw [submanifoldFDeriv_eq_of_hasFDerivWithinAt hadd]
  ext u
  simp

/-- Subtraction rule for `Manifold.submanifoldFDeriv` without requiring `UniqueDiffWithinAt`. -/
theorem submanifoldFDeriv_sub {n k : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableWithinAt ℝ f N x) (hg : DifferentiableWithinAt ℝ g N x) :
    submanifoldFDeriv N (fun y ↦ f y - g y) x =
      submanifoldFDeriv N f x - submanifoldFDeriv N g x := by
  have hsub : HasFDerivWithinAt (fun y ↦ f y - g y)
      (fderivWithin ℝ f N x - fderivWithin ℝ g N x) N x :=
    hf.hasFDerivWithinAt.sub hg.hasFDerivWithinAt
  rw [submanifoldFDeriv_eq_of_hasFDerivWithinAt hsub]
  ext u
  simp

/-- The intrinsic differential of a map sending `N` into `M` maps
`Manifold.euclideanTangentSubspace N x` into `Manifold.euclideanTangentSubspace M (f x)`. -/
theorem submanifoldFDeriv_mem_tangent {n k : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))} {M : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableWithinAt ℝ f N x) (hmaps : Set.MapsTo f N M)
    (u : euclideanTangentSubspace N x) :
    submanifoldFDeriv N f x u ∈ euclideanTangentSubspace M (f x) := by
  have htc : Set.MapsTo (fderivWithin ℝ f N x) (tangentConeAt ℝ N x) (tangentConeAt ℝ M (f x)) :=
    hf.hasFDerivWithinAt.mapsTo_tangent_cone.mono_right (tangentConeAt_mono hmaps.image_subset)
  obtain ⟨v, hv⟩ := u
  simp only [submanifoldFDeriv_apply]
  rw [euclideanTangentSubspace_def] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (htc hy)
  | zero => simp
  | add y z _ _ hy hz => simpa only [map_add] using Submodule.add_mem _ hy hz
  | smul c y _ hy => simpa only [map_smul] using Submodule.smul_mem _ c hy

/-- Chain rule for `Manifold.submanifoldFDeriv` along `N → M → ℝ^l`. -/
theorem submanifoldFDeriv_comp_apply {n k l : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))} {M : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableWithinAt ℝ g M (f x)) (hf : DifferentiableWithinAt ℝ f N x)
    (hmaps : Set.MapsTo f N M) (u : euclideanTangentSubspace N x) :
    submanifoldFDeriv N (g ∘ f) x u =
      submanifoldFDeriv M g (f x)
        ⟨submanifoldFDeriv N f x u, submanifoldFDeriv_mem_tangent hf hmaps u⟩ := by
  have hcomp : HasFDerivWithinAt (g ∘ f)
      ((fderivWithin ℝ g M (f x)).comp (fderivWithin ℝ f N x)) N x :=
    hg.hasFDerivWithinAt.comp x hf.hasFDerivWithinAt hmaps
  rw [submanifoldFDeriv_eq_of_hasFDerivWithinAt hcomp]
  rfl

end IntrinsicDifferential

/-! ### Pointwise `C^1` norms along subsets -/

section PointwiseNorms

/-- Pointwise norm `‖f x‖` of a map `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)`. -/
noncomputable def pointwiseMapNorm {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖f x‖

/-- Definitional unfolding of `Manifold.pointwiseMapNorm`. -/
theorem pointwiseMapNorm_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    pointwiseMapNorm f x = ‖f x‖ := by
  rfl

/-- Evaluation of `Manifold.pointwiseMapNorm`. -/
@[simp, grind =]
theorem pointwiseMapNorm_apply {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    pointwiseMapNorm f x = ‖f x‖ := by
  rfl

/-- Pointwise operator norm `‖submanifoldFDeriv N f x‖` of the intrinsic differential along
`N`. -/
noncomputable def submanifoldDerivNorm {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖submanifoldFDeriv N f x‖

/-- Definitional unfolding of `Manifold.submanifoldDerivNorm`. -/
theorem submanifoldDerivNorm_def {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldDerivNorm N f x = ‖submanifoldFDeriv N f x‖ := by
  rfl

/-- Evaluation of `Manifold.submanifoldDerivNorm`. -/
@[simp, grind =]
theorem submanifoldDerivNorm_apply {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldDerivNorm N f x = ‖submanifoldFDeriv N f x‖ := by
  rfl

/-- Pointwise `C^1` norm `‖f x‖ + ‖submanifoldFDeriv N f x‖` along `N`. -/
noncomputable def submanifoldC1Norm {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pointwiseMapNorm f x + submanifoldDerivNorm N f x

/-- Definitional unfolding of `Manifold.submanifoldC1Norm`. -/
theorem submanifoldC1Norm_def {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldC1Norm N f x = pointwiseMapNorm f x + submanifoldDerivNorm N f x := by
  rfl

/-- Evaluation of `Manifold.submanifoldC1Norm`. -/
@[simp, grind =]
theorem submanifoldC1Norm_apply {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldC1Norm N f x = ‖f x‖ + ‖submanifoldFDeriv N f x‖ := by
  rfl

/-- The pointwise map norm is bounded by `Manifold.submanifoldC1Norm`. -/
theorem pointwiseMapNorm_le_submanifoldC1Norm {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    pointwiseMapNorm f x ≤ submanifoldC1Norm N f x := by
  rw [submanifoldC1Norm_def, submanifoldDerivNorm_def]
  exact le_add_of_nonneg_right (norm_nonneg (submanifoldFDeriv N f x))

/-- The pointwise intrinsic derivative norm is bounded by `Manifold.submanifoldC1Norm`. -/
theorem submanifoldDerivNorm_le_submanifoldC1Norm {n k : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    submanifoldDerivNorm N f x ≤ submanifoldC1Norm N f x := by
  rw [submanifoldC1Norm_def, pointwiseMapNorm_def]
  exact le_add_of_nonneg_left (norm_nonneg (f x))

/-- A `submanifoldC1Norm` bound on `h - id` bounds the displacement `‖h x - x‖`. -/
theorem norm_sub_lt_of_submanifoldC1Norm_lt {n : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : submanifoldC1Norm N (fun y ↦ h y - y) x < c) :
    ‖h x - x‖ < c :=
  (pointwiseMapNorm_le_submanifoldC1Norm N (fun y ↦ h y - y) x).trans_lt hc

/-- A `submanifoldC1Norm` bound on `h - id` bounds `‖submanifoldFDeriv N h x u - u‖` on every
unit tangent vector `u ∈ euclideanTangentSubspace N x`. -/
theorem norm_submanifoldFDeriv_sub_lt_of_submanifoldC1Norm_lt {n : ℕ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hh : DifferentiableWithinAt ℝ h N x)
    (hc : submanifoldC1Norm N (fun y ↦ h y - y) x < c)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ euclideanTangentSubspace N x) (hu1 : ‖u‖ = 1) :
    ‖submanifoldFDeriv N h x ⟨u, hu⟩ - u‖ < c := by
  have hid : DifferentiableWithinAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y) N x :=
    differentiableWithinAt_id
  have hsub : submanifoldFDeriv N (fun y ↦ h y - y) x ⟨u, hu⟩ =
      submanifoldFDeriv N h x ⟨u, hu⟩ - u := by
    rw [submanifoldFDeriv_sub hh hid]
    change (submanifoldFDeriv N h x) ⟨u, hu⟩ - (submanifoldFDeriv N (fun y ↦ y) x) ⟨u, hu⟩ = _
    rw [submanifoldFDeriv_id_apply]
  rw [← hsub]
  calc
    ‖submanifoldFDeriv N (fun y ↦ h y - y) x ⟨u, hu⟩‖
        ≤ ‖submanifoldFDeriv N (fun y ↦ h y - y) x‖ *
            ‖(⟨u, hu⟩ : euclideanTangentSubspace N x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = submanifoldDerivNorm N (fun y ↦ h y - y) x := by
          change ‖submanifoldFDeriv N (fun y ↦ h y - y) x‖ * ‖u‖ = _
          rw [hu1, mul_one, submanifoldDerivNorm_apply]
    _ ≤ submanifoldC1Norm N (fun y ↦ h y - y) x :=
          submanifoldDerivNorm_le_submanifoldC1Norm N _ x
    _ < c := hc

end PointwiseNorms

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness: at every point `x` of `EuclideanSpace ℝ (Fin n)`, the Euclidean tangent
subspace of `Set.univ` is the whole ambient space `⊤`. -/
theorem euclideanTangentSubspace_univ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanTangentSubspace (Set.univ : Set (EuclideanSpace ℝ (Fin n))) x = ⊤ :=
  euclideanTangentSubspace_of_isOpen isOpen_univ (mem_univ x)

private noncomputable def coordProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (1 : Fin 2)

private theorem mem_euclideanTangentSubspace_coordLine_iff
    {x v : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    v ∈ euclideanTangentSubspace {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} x ↔ v 1 = 0 := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  constructor
  · intro hv
    rw [mem_euclideanTangentSubspace_iff] at hv
    have hcone : tangentConeAt ℝ L x ⊆ (LinearMap.ker coordProj1.toLinearMap : Set _) := by
      intro w hw
      rcases exists_fun_of_mem_tangentConeAt hw with ⟨ι, l, hl, c, d, -, hds, hcd⟩
      have : l.NeBot := hl
      have hzero : ∀ᶠ k in l, coordProj1 (c k • d k) = 0 := by
        filter_upwards [hds] with k hk
        have hxdk : (x + d k) 1 = 0 := hk
        have hdk1 : d k 1 = 0 := by simpa [hx] using hxdk
        change c k * d k 1 = 0
        rw [hdk1, mul_zero]
      have hlim : Filter.Tendsto (fun k ↦ coordProj1 (c k • d k)) l (𝓝 (coordProj1 w)) :=
        coordProj1.continuous.continuousAt.tendsto.comp hcd
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))
    exact Submodule.span_le.2 hcone hv
  · intro hv1
    refine tangentConeAt_subset_euclideanTangentSubspace L x ?_
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : ℝ)) Filter.tendsto_id ?_
    exact Filter.Eventually.of_forall fun t ↦ by
      change (x + t • v) 1 = 0
      simp [hx, hv1]

/-- Positive witness: the first standard basis vector `e₀` lies in the Euclidean tangent
subspace of the horizontal axis `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` at `x` (`x 1 = 0`). -/
theorem mem_euclideanTangentSubspace_coordLine
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      euclideanTangentSubspace {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} x := by
  rw [mem_euclideanTangentSubspace_coordLine_iff hx]
  simp

/-- Negative witness: the second standard basis vector `e₁` does not lie in the Euclidean
tangent subspace of `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` at `x` (`x 1 = 0`). -/
theorem not_mem_euclideanTangentSubspace_coordLine
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉
      euclideanTangentSubspace {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} x := by
  rw [mem_euclideanTangentSubspace_coordLine_iff hx]
  simp

/-- Positive non-zero witness: along `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}`, the scaling
map `y ↦ 2 • y` at the unit basis point `e₀` has `submanifoldC1Norm = 4`. -/
theorem submanifoldC1Norm_smul_coordLine :
    submanifoldC1Norm {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 4 := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (2 : ℝ) • y
  have hf_diff : DifferentiableAt ℝ f x₀ :=
    differentiableAt_id.const_smul (2 : ℝ)
  have hf_has : HasFDerivAt f
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x₀ :=
    (hasFDerivAt_id x₀).const_smul (2 : ℝ)
  have hf_fderiv : fderiv ℝ f x₀ =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    hf_has.fderiv
  have hsub : submanifoldFDeriv L f x₀ =
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
        (euclideanTangentSubspace L x₀).subtypeL := by
    rw [submanifoldFDeriv_eq_of_differentiableAt L hf_diff, hf_fderiv]
  have hop_le : ‖submanifoldFDeriv L f x₀‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    rw [hsub]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, Submodule.subtypeL_apply, norm_smul, Real.norm_ofNat]
    rfl
  have hx₀_L : x₀ 1 = 0 := by simp [x₀]
  have hx₀_mem : x₀ ∈ euclideanTangentSubspace L x₀ :=
    mem_euclideanTangentSubspace_coordLine hx₀_L
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hop_ge : 2 ≤ ‖submanifoldFDeriv L f x₀‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (submanifoldFDeriv L f x₀) ⟨x₀, hx₀_mem⟩
    have hval : ‖submanifoldFDeriv L f x₀ ⟨x₀, hx₀_mem⟩‖ = 2 := by
      rw [hsub]
      simp [norm_smul, hx₀_norm]
    have hnorm : ‖(⟨x₀, hx₀_mem⟩ : euclideanTangentSubspace L x₀)‖ = 1 := hx₀_norm
    rw [hval, hnorm, mul_one] at h1
    exact h1
  have hop_eq : ‖submanifoldFDeriv L f x₀‖ = 2 := le_antisymm hop_le hop_ge
  have hfx_norm : ‖f x₀‖ = 2 := by simp [f, norm_smul, hx₀_norm]
  rw [submanifoldC1Norm_apply, hfx_norm, hop_eq]
  norm_num

/-- Intrinsic-vs-ambient negative witness: the normal projection
`g y = y 1 • EuclideanSpace.single 1 1` vanishes identically on
`L = {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}`, so `submanifoldFDeriv L g x = 0` at every `x ∈ L`,
even though its ambient Fréchet derivative `fderiv ℝ g x` is nonzero. -/
theorem submanifoldFDeriv_normalProj_coordLine_eq_zero
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    submanifoldFDeriv {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      x = 0 ∧
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x ≠ 0 := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ y 1 • e₁
  have hxL : x ∈ L := hx
  have hEq : Set.EqOn g (fun _ ↦ 0) L := fun y hy ↦ by
    have hy1 : y 1 = 0 := hy
    simp [g, hy1]
  have hg_sub : submanifoldFDeriv L g x = 0 := by
    rw [submanifoldFDeriv_congr hEq hxL,
      submanifoldFDeriv_eq_of_differentiableAt L (differentiableAt_const 0),
      (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x).fderiv]
    ext u
    simp
  have hg_has : HasFDerivAt g (coordProj1.smulRight e₁) x :=
    coordProj1.hasFDerivAt.smul_const e₁
  have hg_ne : fderiv ℝ g x ≠ 0 := by
    rw [hg_has.fderiv]
    intro h0
    have h1 := DFunLike.congr_fun h0 e₁
    simp [coordProj1, e₁] at h1
  exact ⟨hg_sub, hg_ne⟩

end Witnesses

end Manifold
