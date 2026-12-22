module

public import PaperLib.Geometry.Lie.HomogeneousSpace.ChartedSpace
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import TauCeti.Geometry.Manifold.Submersion.Basic

import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph

/-!
# Smooth Quotient Submersion, Local Sections, Action, and Isotropy Differential on `G ⧸ K`

Building on the exponential coset slice atlas `LieGroup.homogeneousChartedSpace` from
`PaperLib.Geometry.Lie.HomogeneousSpace.ChartedSpace`, this module establishes the global
differential-geometric properties of the quotient projection `QuotientGroup.mk : G → G ⧸ K` and
the left coset action of a finite-dimensional smooth real Lie group `G` modulo a closed subgroup
`K`:

1. **Quotient smoothness, local sections, smooth action, and submersion normal form**:
   `QuotientGroup.mk : G → G ⧸ K` is `C^∞` (`LieGroup.contMDiff_quotientMk`), admits explicit `C^∞`
   local sections through every group element (`LieGroup.exists_localSection_quotientMk`), satisfies
   the universal quotient smoothness property (`LieGroup.contMDiff_comp_quotientMk_iff`), makes left
   coset multiplication `G × (G ⧸ K) → G ⧸ K` smooth (`LieGroup.contMDiffSMul_homogeneousSpace`),
   and is a smooth submersion with fiber model `(lieSubalgebraOfSubgroup K).toSubmodule`
   (`LieGroup.isSubmersionOfComplement_quotientMk`, `LieGroup.isSubmersion_quotientMk`).
2. **Infinitesimal generators, isotropy kernel, and base tangent isomorphism**:
   In the tangent Lie algebra `GroupLieAlgebra I G`, the differential `dπ_1` of `QuotientGroup.mk`
   at `1 : G` intertwines left translation (`LieGroup.mfderiv_smul_comp_mfderiv_quotientMk`), pushes
   right-invariant vector fields on `G` to fundamental vector fields on `G ⧸ K`
   (`LieGroup.mfderiv_quotientMk_mulRightInvariantVectorField`), has kernel
   `LieGroup.tangentSubalgebra K` (`LieGroup.ker_mfderiv_quotientMk_one`), and restricts on
   `LieGroup.tangentComplement q` to a linear equivalence onto the base tangent space
   (`LieGroup.mfderivQuotientMkOneEquiv`).

## Main declarations

* `LieGroup.contMDiff_quotientMk`, `LieGroup.exists_localSection_quotientMk`,
  `LieGroup.contMDiff_comp_quotientMk_iff`, `LieGroup.contMDiffSMul_homogeneousSpace`,
  `LieGroup.isSubmersionOfComplement_quotientMk`, `LieGroup.isSubmersion_quotientMk`
* `LieGroup.tangentSubalgebra`, `LieGroup.tangentLieSubalgebra`, `LieGroup.tangentComplement`,
  `LieGroup.isCompl_tangentSubalgebra_tangentComplement`
* `LieGroup.mfderiv_smul_comp_mfderiv_quotientMk`,
  `LieGroup.mfderiv_quotientMk_mulRightInvariantVectorField`,
  `LieGroup.fundamentalVectorField_one_eq_mfderiv_quotientMk_one`,
  `LieGroup.fundamentalVectorField_one_eq_zero_iff`,
  `LieGroup.ker_mfderiv_quotientMk_one`, `LieGroup.mfderivQuotientMkOneEquiv`

## References

* Gabor Lippner, Dan Mangoubi, Zachary McGuirk, Rachel Yovel, *Strong convexity for harmonic
  functions on compact symmetric spaces*, arXiv:2103.06904 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Bundle Function Manifold Set Topology TauCeti TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Smoothness of `QuotientGroup.mk`, local sections, smooth action, and submersion -/

section Submersion

/-- The quotient projection `QuotientGroup.mk : G → G ⧸ K` is smooth (`C^∞`) with respect to
`homogeneousChartedSpace hK q hq`. -/
theorem contMDiff_quotientMk {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ContMDiff I 𝓘(ℝ, q) ∞ (QuotientGroup.mk : G → G ⧸ K) := by
  dsimp only
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let ψinv := cosetSlicePartialDiffeomorph hK q hq
  intro g
  let φ := translatedCosetChart hK q hq g
  have hφ_max := translatedCosetChart_mem_maximalAtlas hK q hq g
  have hφ_symm_smooth : ContMDiffOn 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ φ.symm φ.target := by
    simpa [OpenPartialHomeomorph.extend_coe_symm] using contMDiffOn_extend_symm hφ_max
  have h1_src := one_mem_cosetSlicePartialDiffeomorph_source hK q hq
  let p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  have hcoord : ContMDiffAt I 𝓘(ℝ, q) ∞ (fun x : G ↦ (ψinv (g⁻¹ * x)).1) g := by
    have hmul : ContMDiffAt I I ∞ (fun x : G ↦ g⁻¹ * x) g := contMDiff_mul_left.contMDiffAt
    have hinv_at : ContMDiffAt I 𝓘(ℝ, q × p) ∞ ψinv (g⁻¹ * g) := by
      rw [inv_mul_cancel]
      exact ψinv.contMDiffOn_toFun.contMDiffAt (ψinv.open_source.mem_nhds h1_src)
    exact contDiff_fst.contMDiff.contMDiffAt.comp g (hinv_at.comp g hmul)
  have hφ_target_0 : (ψinv (g⁻¹ * g)).1 ∈ φ.target := by
    rw [inv_mul_cancel, cosetSlicePartialDiffeomorph_one]
    exact zero_mem_translatedCosetChart_target hK q hq g
  have hφ_symm_at : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ φ.symm (ψinv (g⁻¹ * g)).1 :=
    hφ_symm_smooth.contMDiffAt (φ.open_target.mem_nhds hφ_target_0)
  have hcomp : ContMDiffAt I 𝓘(ℝ, q) ∞ (fun x : G ↦ φ.symm (ψinv (g⁻¹ * x)).1) g :=
    hφ_symm_at.comp g hcoord
  have hU : (fun x : G ↦ g⁻¹ * x) ⁻¹' ψinv.source ∈ 𝓝 g := by
    apply (continuous_const_mul g⁻¹).continuousAt.preimage_mem_nhds
    rw [inv_mul_cancel]
    exact ψinv.open_source.mem_nhds h1_src
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  obtain ⟨hx_φ, hval_φ⟩ := translatedCosetChart_quotientMk_of_inv_mul_mem_source hK q hq hx
  exact ((congrArg φ.symm hval_φ).symm.trans (φ.left_inv hx_φ)).symm

/-- Around every coset `QuotientGroup.mk g` in `G ⧸ K`, there exists an open neighborhood `U` and a
smooth local section `s : G ⧸ K → G` satisfying `s (QuotientGroup.mk g) = g` and
`QuotientGroup.mk (s y) = y` for all `y ∈ U`. -/
theorem exists_localSection_quotientMk {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ∃ U : Set (G ⧸ K), IsOpen U ∧ QuotientGroup.mk g ∈ U ∧
      ∃ s : G ⧸ K → G, ContMDiffOn 𝓘(ℝ, q) I ∞ s U ∧
        s (QuotientGroup.mk g) = g ∧ ∀ y ∈ U, QuotientGroup.mk (s y) = y := by
  dsimp only
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let φ := translatedCosetChart hK q hq g
  have hφ_max := translatedCosetChart_mem_maximalAtlas hK q hq g
  have hφ_smooth : ContMDiffOn 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ φ φ.source := by
    simpa [OpenPartialHomeomorph.extend_coe] using φ.contMDiffOn_extend hφ_max
  have hg_mem := quotientMk_mem_translatedCosetChart_source hK q hq g
  let s : G ⧸ K → G := fun y ↦ g * lieExp (I := I) ((φ y : q) : LeftInvariantDerivation I G)
  have hexp : ContMDiff 𝓘(ℝ, q) I ∞
      (fun m : q ↦ g * lieExp (I := I) (m : LeftInvariantDerivation I G)) :=
    contMDiff_mul_left.comp
      ((contMDiff_lieExp (I := I) (G := G)).comp q.subtypeL.contDiff.contMDiff)
  refine ⟨φ.source, φ.open_source, hg_mem, s, hexp.comp_contMDiffOn hφ_smooth, ?_, ?_⟩
  · simp [s, φ, translatedCosetChart_quotientMk_self]
  · intro y hy
    change QuotientGroup.mk (g * lieExp (I := I) ((φ y : q) : LeftInvariantDerivation I G)) = y
    rw [← translatedCosetChart_symm_apply hK q hq g (φ y)]
    exact φ.left_inv hy

/-- Universal smoothness property of the coset space `G ⧸ K`: a map `f : G ⧸ K → N` into any
charted space is `C^m` (`m ≤ ∞`) if and only if `f ∘ QuotientGroup.mk : G → N` is `C^m`. -/
theorem contMDiff_comp_quotientMk_iff {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {m : ℕ∞ω} (hm : m ≤ ∞)
    {f : G ⧸ K → N} :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ContMDiff 𝓘(ℝ, q) J m f ↔ ContMDiff I J m (f ∘ (QuotientGroup.mk : G → G ⧸ K)) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  refine ⟨fun hf ↦ hf.comp ((contMDiff_quotientMk hK q hq).of_le hm), fun hf y ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨U, hU, hgU, s, hs, _, hs_eq⟩ := exists_localSection_quotientMk hK q hq g
  have hs_at : ContMDiffAt 𝓘(ℝ, q) I m s (QuotientGroup.mk g) :=
    (hs.contMDiffAt (hU.mem_nhds hgU)).of_le hm
  have hcomp : ContMDiffAt 𝓘(ℝ, q) J m ((f ∘ QuotientGroup.mk) ∘ s) (QuotientGroup.mk g) :=
    (hf (s (QuotientGroup.mk g))).comp (QuotientGroup.mk g) hs_at
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hgU] with z hz
  simp [Function.comp_apply, hs_eq z hz]

/-- Left multiplication `G × (G ⧸ K) → G ⧸ K` is smooth (`C^∞`) with respect to
`homogeneousChartedSpace hK q hq`. -/
theorem contMDiffSMul_homogeneousSpace {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ContMDiffSMul I 𝓘(ℝ, q) ∞ G (G ⧸ K) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  constructor
  rintro ⟨b₀, y₀⟩
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective y₀
  obtain ⟨U, hU, hg₀U, s, hs, _, hs_eq⟩ := exists_localSection_quotientMk hK q hq g₀
  have hs_snd : ContMDiffAt (I.prod 𝓘(ℝ, q)) I ∞ (fun z : G × (G ⧸ K) ↦ s z.2)
      (b₀, QuotientGroup.mk g₀) :=
    (hs.contMDiffAt (hU.mem_nhds hg₀U)).comp (b₀, QuotientGroup.mk g₀) contMDiff_snd.contMDiffAt
  have hmul : ContMDiffAt (I.prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
      (fun z : G × (G ⧸ K) ↦ (QuotientGroup.mk (z.1 * s z.2) : G ⧸ K))
      (b₀, QuotientGroup.mk g₀) :=
    (contMDiff_quotientMk hK q hq _).comp _ (contMDiff_fst.contMDiffAt.mul hs_snd)
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod hU).mem_nhds ⟨mem_univ b₀, hg₀U⟩] with z hz
  conv_lhs => rw [← hs_eq z.2 hz.2]
  rfl

/-- The quotient projection `QuotientGroup.mk : G → G ⧸ K` is a smooth submersion with fiber
complement `(lieSubalgebraOfSubgroup K).toSubmodule`. -/
theorem isSubmersionOfComplement_quotientMk {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    Manifold.IsSubmersionOfComplement (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
      I 𝓘(ℝ, q) ∞ (QuotientGroup.mk : G → G ⧸ K) := by
  dsimp only
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : ContMDiffSMul I 𝓘(ℝ, q) ∞ G (G ⧸ K) := contMDiffSMul_homogeneousSpace hK q hq
  let p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  have h1_sub : Manifold.IsSubmersionAtOfComplement p I 𝓘(ℝ, q) ∞
      (QuotientGroup.mk : G → G ⧸ K) (1 : G) := by
    let e_qp : (q × p) ≃L[ℝ] E :=
      (q.prodEquivOfIsCompl p hq.symm).toContinuousLinearEquiv.trans
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
          (I := I) (G := G)).toContinuousLinearEquiv
    let L : E ≃L[ℝ] (q × p) := e_qp.symm
    let v₀ : E := extChartAt I (1 : G) (1 : G)
    let z₀ : q × p := L v₀
    let affEquiv : (q × p) ≃ E :=
      { toFun := fun z ↦ e_qp (z + z₀)
        invFun := fun u ↦ L u - z₀
        left_inv := fun z ↦ by simp [L]
        right_inv := fun u ↦ by simp [L] }
    let aff : PartialDiffeomorph 𝓘(ℝ, q × p) 𝓘(ℝ, E) (q × p) E ∞ :=
      { toPartialEquiv := affEquiv.toPartialEquiv
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun :=
          (e_qp.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn
        contMDiffOn_invFun :=
          (L.contDiff.sub contDiff_const).contMDiff.contMDiffOn }
    have haff_apply (z : q × p) : aff z = e_qp (z + z₀) := rfl
    let ψinv := cosetSlicePartialDiffeomorph hK q hq
    let eExt := extChartPartialDiffeomorph I ∞ (1 : G)
    let Φ₁ : PartialDiffeomorph I 𝓘(ℝ, E) G E ∞ := ψinv.trans aff
    let Φ_G : PartialDiffeomorph I I G G ∞ := Φ₁.trans eExt.symm
    let domChart : OpenPartialHomeomorph G H :=
      Φ_G.toOpenPartialHomeomorph.trans (chartAt H (1 : G))
    have hdom_max : domChart ∈ IsManifold.maximalAtlas I ∞ G :=
      Φ_G.trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (1 : G))
    have h1_eExt : (1 : G) ∈ eExt.source :=
      (mem_extChartPartialDiffeomorph_source I ∞ (1 : G)).mpr
        BoundarylessManifold.isInteriorPoint
    have hv₀_tgt : v₀ ∈ eExt.target := by
      have hmap := eExt.map_source h1_eExt
      rwa [coe_extChartPartialDiffeomorph] at hmap
    have h1_src := one_mem_cosetSlicePartialDiffeomorph_source hK q hq
    have hinv1 := cosetSlicePartialDiffeomorph_one hK q hq
    have haff0 : aff 0 = v₀ := by
      rw [haff_apply, zero_add]
      exact e_qp.apply_symm_apply v₀
    have h1_Φ₁ : (1 : G) ∈ Φ₁.source := by
      rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source,
        ψinv.toOpenPartialHomeomorph_source]
      exact ⟨h1_src, mem_univ _⟩
    have hΦ₁_apply (y : G) : Φ₁ y = aff (ψinv y) := by simp [Φ₁]
    have hΦ₁_1 : Φ₁ 1 = v₀ := by rw [hΦ₁_apply, hinv1, haff0]
    have h1_Φ : (1 : G) ∈ Φ_G.source := by
      rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source,
        Φ₁.toOpenPartialHomeomorph_source]
      refine ⟨h1_Φ₁, ?_⟩
      rw [mem_preimage, Φ₁.toFun'_toOpenPartialHomeomorph, hΦ₁_1,
        eExt.symm.toOpenPartialHomeomorph_source]
      exact hv₀_tgt
    have hΦ_apply (y : G) : Φ_G y = (extChartAt I (1 : G)).symm (aff (ψinv y)) := by
      change eExt.toPartialEquiv.symm (Φ₁ y) = _
      rw [extChartPartialDiffeomorph_symm_apply, hΦ₁_apply]
    have hΦ1 : Φ_G 1 = 1 := by
      rw [hΦ_apply, hinv1, haff0]
      exact extChartAt_to_inv (1 : G)
    have h1_dom : (1 : G) ∈ domChart.source := by
      rw [OpenPartialHomeomorph.trans_source, Φ_G.toOpenPartialHomeomorph_source]
      refine ⟨h1_Φ, ?_⟩
      rw [mem_preimage, Φ_G.toFun'_toOpenPartialHomeomorph, hΦ1]
      exact mem_chart_source H (1 : G)
    let shiftQ : q ≃ₜ q := Homeomorph.addRight z₀.1
    let codChart : OpenPartialHomeomorph (G ⧸ K) q :=
      (baseCosetChart hK q hq).transHomeomorph shiftQ
    have hcod_max : codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, q) ∞ (G ⧸ K) := by
      have hbase_max := baseCosetChart_mem_maximalAtlas hK q hq
      dsimp only at hbase_max
      rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hbase_max ⊢
      refine ⟨?_, ?_⟩
      · have hsh : ContMDiff 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ shiftQ :=
          (contDiff_id.add contDiff_const).contMDiff
        exact hsh.comp_contMDiffOn hbase_max.1
      · have hsh_inv : ContMDiff 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ shiftQ.symm :=
          (contDiff_id.sub contDiff_const).contMDiff
        exact hbase_max.2.comp hsh_inv.contMDiffOn fun u hu ↦ by
          simpa [codChart] using hu
    have h1_cod : (QuotientGroup.mk (1 : G) : G ⧸ K) ∈ codChart.source := by
      simpa [codChart] using one_mem_baseCosetChart_source hK q hq
    refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt
      (contMDiff_quotientMk hK q hq 1).continuousAt L domChart codChart
      h1_dom h1_cod hdom_max hcod_max ?_
    intro u hu
    have hx_dom : (domChart.extend I).symm u ∈ domChart.source := by
      have hx_ext := (domChart.extend I).map_target hu
      rwa [OpenPartialHomeomorph.extend_source] at hx_ext
    let x := (domChart.extend I).symm u
    have hx_ΦG : x ∈ Φ_G.toPartialEquiv.source := by
      have hsrc : x ∈ Φ_G.toOpenPartialHomeomorph.source := hx_dom.1
      rwa [Φ_G.toOpenPartialHomeomorph_source] at hsrc
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source,
      Φ₁.toOpenPartialHomeomorph_source, Φ₁.toFun'_toOpenPartialHomeomorph,
      eExt.symm.toOpenPartialHomeomorph_source] at hx_ΦG
    have hx_Φ₁ : x ∈ Φ₁.toPartialEquiv.source := hx_ΦG.1
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source,
      ψinv.toOpenPartialHomeomorph_source] at hx_Φ₁
    have hx_src : x ∈ ψinv.source := hx_Φ₁.1
    have haff_tgt : aff (ψinv x) ∈ eExt.target := by
      have htgt : Φ₁ x ∈ eExt.symm.source := hx_ΦG.2
      rwa [hΦ₁_apply] at htgt
    have haff_ext_tgt : aff (ψinv x) ∈ (extChartAt I (1 : G)).target := by
      rw [extChartPartialDiffeomorph_target] at haff_tgt
      exact interior_subset haff_tgt
    have hu_eq : u = aff (ψinv x) := by
      have hleft : (domChart.extend I) x = u := (domChart.extend I).right_inv hu
      rw [← hleft]
      have hdom_apply : (domChart.extend I) x = extChartAt I (1 : G) (Φ_G x) := by
        simp [domChart, extChartAt]
      rw [hdom_apply, hΦ_apply]
      exact (extChartAt I (1 : G)).right_inv haff_ext_tgt
    have hLu : (L u).1 = (ψinv x).1 + z₀.1 := by
      rw [hu_eq, haff_apply]
      have hLaff : L (e_qp (ψinv x + z₀)) = ψinv x + z₀ := e_qp.symm_apply_apply _
      rw [hLaff, Prod.fst_add]
    have hcod_val : codChart.extend 𝓘(ℝ, q) (QuotientGroup.mk x) =
        (ψinv x).1 + z₀.1 := by
      have hbase := (baseCosetChart_quotientMk_of_mem_source hK q hq hx_src).2
      simpa [codChart, shiftQ] using congrArg (· + z₀.1) hbase
    exact hcod_val.trans hLu.symm
  rw [Manifold.isSubmersionOfComplement_iff]
  intro g
  have hL_diffeo : IsLocalDiffeomorphAt I I ∞ (fun x : G ↦ g⁻¹ * x) g :=
    (Diffeomorph.smul I I ∞ g⁻¹).isLocalDiffeomorph g
  have h1_at : Manifold.IsSubmersionAtOfComplement p I 𝓘(ℝ, q) ∞
      (QuotientGroup.mk : G → G ⧸ K) (g⁻¹ * g) := by
    rwa [inv_mul_cancel]
  have hpre := hL_diffeo.isSubmersionAtOfComplement_comp h1_at
  have hτ_diffeo : IsLocalDiffeomorphAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (fun y : G ⧸ K ↦ g • y)
      (((QuotientGroup.mk : G → G ⧸ K) ∘ fun x : G ↦ g⁻¹ * x) g) :=
    (Diffeomorph.smul I 𝓘(ℝ, q) ∞ g).isLocalDiffeomorph _
  have hcomp := hτ_diffeo.comp_isSubmersionAtOfComplement hpre
  have heq : ((fun y : G ⧸ K ↦ g • y) ∘ ((QuotientGroup.mk : G → G ⧸ K) ∘ fun x : G ↦ g⁻¹ * x)) =
      (QuotientGroup.mk : G → G ⧸ K) := by
    funext x
    change QuotientGroup.mk (g * (g⁻¹ * x)) = QuotientGroup.mk x
    simp
  rwa [heq] at hcomp

/-- The quotient projection `QuotientGroup.mk : G → G ⧸ K` is a smooth submersion with respect to
`homogeneousChartedSpace hK q hq`. -/
theorem isSubmersion_quotientMk {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    Manifold.IsSubmersion I 𝓘(ℝ, q) ∞ (QuotientGroup.mk : G → G ⧸ K) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  exact (isSubmersionOfComplement_quotientMk hK q hq).isSubmersion

end Submersion

/-! ### 2. Differential of `QuotientGroup.mk` at `1`, isotropy kernel, and equivariance -/

section Differential

/-- The Lie subalgebra of `K` realized as an `ℝ`-submodule of `GroupLieAlgebra I G`, defined as the
image of `(lieSubalgebraOfSubgroup K).toSubmodule` under
`leftInvariantDerivationEquivGroupLieAlgebra`. -/
def tangentSubalgebra (K : Subgroup G) : Submodule ℝ (GroupLieAlgebra I G) :=
  ((lieSubalgebraOfSubgroup (I := I) K).toSubmodule).map
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearMap

/-- Defining equation for `tangentSubalgebra`. -/
theorem tangentSubalgebra_def (K : Subgroup G) :
    tangentSubalgebra (I := I) K =
      ((lieSubalgebraOfSubgroup (I := I) K).toSubmodule).map
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearMap := by rfl

/-- Membership characterization for `tangentSubalgebra`. -/
@[simp, grind =]
theorem mem_tangentSubalgebra_iff {K : Subgroup G} {X : GroupLieAlgebra I G} :
    X ∈ tangentSubalgebra (I := I) K ↔
      (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm X ∈
        lieSubalgebraOfSubgroup (I := I) K := by
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [tangentSubalgebra_def, Submodule.mem_map]
  refine ⟨fun ⟨D, hD, hDX⟩ ↦ ?_, fun hX ↦ ⟨e.symm X, hX, e.apply_symm_apply X⟩⟩
  have hsymm : e.symm X = D := by rw [← hDX]; exact e.symm_apply_apply D
  rwa [hsymm]

/-- `tangentSubalgebra K` is closed under the Lie bracket on `GroupLieAlgebra I G`. -/
theorem lie_mem_tangentSubalgebra {K : Subgroup G} {X Y : GroupLieAlgebra I G}
    (hX : X ∈ tangentSubalgebra (I := I) K) (hY : Y ∈ tangentSubalgebra (I := I) K) :
    ⁅X, Y⁆ ∈ tangentSubalgebra (I := I) K := by
  let h₁ : I.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  have hsymm (Z : GroupLieAlgebra I G) :
      (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G) h₁).symm Z = e.symm Z := by
    apply (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G) h₁).injective; simp [e]
  rw [mem_tangentSubalgebra_iff] at hX hY ⊢
  rw [hsymm] at hX hY ⊢
  rw [e.symm.map_lie]
  exact (lieSubalgebraOfSubgroup (I := I) K).lie_mem hX hY

/-- `tangentSubalgebra K` packaged as a `LieSubalgebra ℝ (GroupLieAlgebra I G)`. -/
def tangentLieSubalgebra (K : Subgroup G) : LieSubalgebra ℝ (GroupLieAlgebra I G) where
  __ := tangentSubalgebra (I := I) K
  lie_mem' := lie_mem_tangentSubalgebra

/-- The underlying `ℝ`-submodule of `tangentLieSubalgebra K` is `tangentSubalgebra K`. -/
@[simp]
theorem tangentLieSubalgebra_toSubmodule (K : Subgroup G) :
    (tangentLieSubalgebra (I := I) K).toSubmodule = tangentSubalgebra (I := I) K := by rfl

/-- Membership in `tangentLieSubalgebra K` coincides with membership in `tangentSubalgebra K`. -/
@[simp, grind =]
theorem mem_tangentLieSubalgebra_iff {K : Subgroup G} {X : GroupLieAlgebra I G} :
    X ∈ tangentLieSubalgebra (I := I) K ↔ X ∈ tangentSubalgebra (I := I) K := by rfl

/-- The subspace of `GroupLieAlgebra I G` corresponding to a submodule `q` of
`LeftInvariantDerivation I G` under `leftInvariantDerivationEquivGroupLieAlgebra`. -/
def tangentComplement (q : Submodule ℝ (LeftInvariantDerivation I G)) :
    Submodule ℝ (GroupLieAlgebra I G) :=
  q.map (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLinearMap

/-- Defining equation for `tangentComplement`. -/
theorem tangentComplement_def (q : Submodule ℝ (LeftInvariantDerivation I G)) :
    tangentComplement (I := I) q =
      q.map (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearMap := by rfl

/-- Membership characterization for `tangentComplement`. -/
@[simp, grind =]
theorem mem_tangentComplement_iff {q : Submodule ℝ (LeftInvariantDerivation I G)}
    {X : GroupLieAlgebra I G} :
    X ∈ tangentComplement (I := I) q ↔
      (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm X ∈ q := by
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [tangentComplement_def, Submodule.mem_map]
  constructor
  · rintro ⟨D, hD, hDX⟩
    have hsymm : e.symm X = D := by
      rw [← hDX]
      exact e.symm_apply_apply D
    rwa [hsymm]
  · intro hX
    exact ⟨e.symm X, hX, e.apply_symm_apply X⟩

/-- If `q` complements `(lieSubalgebraOfSubgroup K).toSubmodule` in `LeftInvariantDerivation I G`,
then `tangentComplement q` complements `tangentSubalgebra K` in `GroupLieAlgebra I G`. -/
theorem isCompl_tangentSubalgebra_tangentComplement {K : Subgroup G}
    {q : Submodule ℝ (LeftInvariantDerivation I G)}
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    IsCompl (tangentSubalgebra (I := I) K) (tangentComplement (I := I) q) := by
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro X hX
    obtain ⟨hXK, hXq⟩ := Submodule.mem_inf.mp hX
    rw [mem_tangentSubalgebra_iff] at hXK
    rw [mem_tangentComplement_iff] at hXq
    have h0 : e.symm X = 0 := hq.disjoint.le_bot ⟨hXK, hXq⟩
    simpa using congrArg e h0
  · rw [eq_top_iff]
    intro X _
    have htop : e.symm X ∈ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule ⊔ q := by
      rw [hq.sup_eq_top]
      trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp htop
    refine Submodule.mem_sup.mpr ⟨e u, ?_, e v, ?_, ?_⟩
    · rw [mem_tangentSubalgebra_iff, e.symm_apply_apply]
      exact hu
    · rw [mem_tangentComplement_iff, e.symm_apply_apply]
      exact hv
    · calc
        e u + e v = e (u + v) := (e.map_add u v).symm
        _ = e (e.symm X) := congrArg e huv
        _ = X := e.apply_symm_apply X

/-- Equivariance of the differential of `QuotientGroup.mk` with respect to left multiplication:
`d(g • ·)_{π h} ∘ dπ_h = dπ_{g * h} ∘ d(g * ·)_h`. -/
theorem mfderiv_smul_comp_mfderiv_quotientMk {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g h : G) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g • ·) (QuotientGroup.mk h : G ⧸ K)).comp
        (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) h) =
      (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (g * h)).comp
        (mfderiv I I (g * ·) h) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : ContMDiffSMul I 𝓘(ℝ, q) ∞ G (G ⧸ K) := contMDiffSMul_homogeneousSpace hK q hq
  have hπ := contMDiff_quotientMk hK q hq
  have hsmul : MDifferentiableAt 𝓘(ℝ, q) 𝓘(ℝ, q) (g • ·) (QuotientGroup.mk h : G ⧸ K) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := 𝓘(ℝ, q)) (n := ∞) g).mdifferentiableAt
      (by simp)
  have hmul : MDifferentiableAt I I (g * ·) h :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiableAt (by simp)
  have hcomp₁ := (mfderiv_comp h hsmul ((hπ h).mdifferentiableAt (by simp))).symm
  have hcomp₂ := mfderiv_comp h ((hπ (g * h)).mdifferentiableAt (by simp)) hmul
  have heq : ((g • ·) ∘ (QuotientGroup.mk : G → G ⧸ K)) =
      ((QuotientGroup.mk : G → G ⧸ K) ∘ (g * ·)) := by
    funext x
    rfl
  exact hcomp₁.trans ((mfderiv_congr heq).trans hcomp₂)

/-- The differential of `QuotientGroup.mk : G → G ⧸ K` pushes each right-invariant vector field on
`G` to the corresponding fundamental vector field on `G ⧸ K`. -/
theorem mfderiv_quotientMk_mulRightInvariantVectorField {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    (X : GroupLieAlgebra I G) (g : G) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) g (mulRightInvariantVectorField X g) =
      fundamentalVectorField 𝓘(ℝ, q) X (QuotientGroup.mk g : G ⧸ K) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : ContMDiffSMul I 𝓘(ℝ, q) ∞ G (G ⧸ K) := contMDiffSMul_homogeneousSpace hK q hq
  let _ : ContMDiffSMul I 𝓘(ℝ, q) 1 G (G ⧸ K) :=
    ContMDiffSMul.of_le (M := G ⧸ K) ENat.LEInfty.out
  have horbit : (fun h : G ↦ h • (QuotientGroup.mk (1 : G) : G ⧸ K)) =
      (QuotientGroup.mk : G → G ⧸ K) := by
    funext h
    change (QuotientGroup.mk (h * 1) : G ⧸ K) = QuotientGroup.mk h
    rw [mul_one]
  have hg1 : g • (QuotientGroup.mk (1 : G) : G ⧸ K) = (QuotientGroup.mk g : G ⧸ K) :=
    congrFun horbit g
  have h := mfderiv_smul_mulRightInvariantVectorField (I := I) (I' := 𝓘(ℝ, q))
    X g (QuotientGroup.mk (1 : G) : G ⧸ K)
  rwa [horbit, hg1] at h

/-- At the base coset `QuotientGroup.mk 1 : G ⧸ K`, the fundamental vector field generated by
`X ∈ GroupLieAlgebra I G` coincides with `mfderiv I 𝓘(ℝ, q) QuotientGroup.mk 1 X`. -/
theorem fundamentalVectorField_one_eq_mfderiv_quotientMk_one {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    (X : GroupLieAlgebra I G) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    fundamentalVectorField 𝓘(ℝ, q) X (QuotientGroup.mk (1 : G) : G ⧸ K) =
      mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) X := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  have horbit : (fun h : G ↦ h • (QuotientGroup.mk (1 : G) : G ⧸ K)) =
      (QuotientGroup.mk : G → G ⧸ K) := by
    funext h
    change (QuotientGroup.mk (h * 1) : G ⧸ K) = QuotientGroup.mk h
    rw [mul_one]
  rw [fundamentalVectorField_apply]
  exact congrArg (fun f : G → G ⧸ K ↦ mfderiv I 𝓘(ℝ, q) f (1 : G) X) horbit

/-- The fundamental vector field of `X ∈ GroupLieAlgebra I G` vanishes at
`QuotientGroup.mk 1 : G ⧸ K` if and only if `X ∈ tangentSubalgebra K`. -/
theorem fundamentalVectorField_one_eq_zero_iff {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    (X : GroupLieAlgebra I G) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    fundamentalVectorField 𝓘(ℝ, q) X (QuotientGroup.mk (1 : G) : G ⧸ K) = 0 ↔
      X ∈ tangentSubalgebra (I := I) K := by
  dsimp only
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : IsClosed (K : Set G) := hK
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) 1 (G ⧸ K) := IsManifold.of_le ENat.LEInfty.out
  let _ : ContMDiffSMul I 𝓘(ℝ, q) ∞ G (G ⧸ K) := contMDiffSMul_homogeneousSpace hK q hq
  let _ : ContMDiffSMul I 𝓘(ℝ, q) 2 G (G ⧸ K) :=
    ContMDiffSMul.of_le (M := G ⧸ K) ENat.LEInfty.out
  rw [← mulInvariantExp_smul_smul_eq_iff (I := I) (I' := 𝓘(ℝ, q)),
    mem_tangentSubalgebra_iff, mem_lieSubalgebraOfSubgroup hK]
  let h₁ : I.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G) h₁
  have hexp (t : ℝ) :
      lieExp (I := I) (t • e.symm X) = mulInvariantExp (I := I) (t • X) := by
    rw [lieExp_eq_mulInvariantExp, map_smul, e.apply_symm_apply]
  refine forall_congr' fun t ↦ ?_
  rw [hexp t]
  change (QuotientGroup.mk (mulInvariantExp (I := I) (t • X) * 1) : G ⧸ K) =
    QuotientGroup.mk (1 : G) ↔ mulInvariantExp (I := I) (t • X) ∈ K
  rw [mul_one, QuotientGroup.eq]
  simp

/-- The kernel of `mfderiv I 𝓘(ℝ, q) QuotientGroup.mk (1 : G)` is `tangentSubalgebra K`. -/
theorem ker_mfderiv_quotientMk_one {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    LinearMap.ker
        (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G)).toLinearMap =
      tangentSubalgebra (I := I) K := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  ext X
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have h1 := fundamentalVectorField_one_eq_mfderiv_quotientMk_one hK q hq X
  have h2 := fundamentalVectorField_one_eq_zero_iff hK q hq X
  dsimp only at h1 h2
  rw [← h1, h2]

/-- Restricting `mfderiv I 𝓘(ℝ, q) QuotientGroup.mk (1 : G)` to `tangentComplement q` yields a
linear equivalence onto `TangentSpace 𝓘(ℝ, q) (QuotientGroup.mk 1 : G ⧸ K)`. -/
def mfderivQuotientMkOneEquiv {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    tangentComplement (I := I) q ≃ₗ[ℝ]
      TangentSpace 𝓘(ℝ, q) (QuotientGroup.mk (1 : G) : G ⧸ K) := by
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let D := (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G)).toLinearMap
  have hcompl := isCompl_tangentSubalgebra_tangentComplement (I := I) hq
  have hker := ker_mfderiv_quotientMk_one hK q hq
  dsimp only at hker
  refine LinearEquiv.ofBijective (D.domRestrict (tangentComplement (I := I) q)) ⟨?_, ?_⟩
  · intro u v huv
    have hsub : D ((u - v : tangentComplement (I := I) q) : GroupLieAlgebra I G) = 0 := by
      simpa [map_sub] using sub_eq_zero.mpr huv
    have hmem_ker : ((u - v : tangentComplement (I := I) q) : GroupLieAlgebra I G) ∈
        tangentSubalgebra (I := I) K := by
      rw [← hker]
      exact hsub
    have hzero : ((u - v : tangentComplement (I := I) q) : GroupLieAlgebra I G) = 0 :=
      hcompl.disjoint.le_bot ⟨hmem_ker, (u - v).property⟩
    exact sub_eq_zero.mp (Subtype.ext hzero)
  · intro w
    have hsub := isSubmersion_quotientMk hK q hq
    dsimp only at hsub
    obtain ⟨X, hX⟩ := hsub.surjective_mfderiv (by simp) (1 : G) w
    have hX_top : X ∈ tangentSubalgebra (I := I) K ⊔ tangentComplement (I := I) q := by
      rw [hcompl.sup_eq_top]
      trivial
    obtain ⟨xK, hxK, xQ, hxQ, hsum⟩ := Submodule.mem_sup.mp hX_top
    have hDxK : D xK = 0 := by
      have hxK_ker : xK ∈ LinearMap.ker D := by rwa [hker]
      exact hxK_ker
    refine ⟨⟨xQ, hxQ⟩, ?_⟩
    change D xQ = w
    calc
      D xQ = D xK + D xQ := by rw [hDxK, zero_add]
      _ = D X := by rw [← map_add, hsum]
      _ = w := hX

/-- Evaluating `mfderivQuotientMkOneEquiv` applies `mfderiv I 𝓘(ℝ, q) QuotientGroup.mk 1`. -/
@[simp]
theorem mfderivQuotientMkOneEquiv_apply {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ∀ X : tangentComplement (I := I) q,
      mfderivQuotientMkOneEquiv hK q hq X =
        mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) (X : GroupLieAlgebra I G) := by
  dsimp only
  intro X
  rfl

/-- Applying `mfderiv I 𝓘(ℝ, q) QuotientGroup.mk 1` to the inverse of
`mfderivQuotientMkOneEquiv` recovers the base tangent vector. -/
@[simp]
theorem mfderiv_quotientMk_one_apply_equiv_symm {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ∀ v : TangentSpace 𝓘(ℝ, q) (QuotientGroup.mk (1 : G) : G ⧸ K),
      mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G)
        ((mfderivQuotientMkOneEquiv hK q hq).symm v : GroupLieAlgebra I G) = v := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  intro v
  exact (mfderivQuotientMkOneEquiv hK q hq).apply_symm_apply v

end Differential

end LieGroup

end
