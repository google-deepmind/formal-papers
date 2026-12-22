module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Geometry.Lie.Exponential.Product.Chart
public import TauCeti.Geometry.Lie.Subgroup.LocalSeparation

/-!
# Exponential Coset Slice Charts and Smooth Manifold Structure on `G ⧸ K`

Let `G` be a finite-dimensional smooth real Lie group (`[LieGroup I ∞ G] [T2Space G]`) and
`K : Subgroup G` a closed subgroup (`IsClosed (K : Set G)`). Given any complementary linear
subspace `q : Submodule ℝ (LeftInvariantDerivation I G)` to
`(lieSubalgebraOfSubgroup K).toSubmodule`, the ordered exponential-product chart
`(m, Y) ↦ lieExp m * lieExp Y` from `TauCeti.Geometry.Lie.Exponential.ProductChart` combined with
the transverse separation bound from `TauCeti.Geometry.Lie.Subgroup.LocalSeparation` produces an
explicit smooth atlas on the left coset space `G ⧸ K` modeled on `q` for its quotient topology.

Under `LieGroup.homogeneousChartedSpace`, `G ⧸ K` is a smooth (`C^∞`) boundaryless Hausdorff
manifold whose atlas consists of all left translates `LieGroup.translatedCosetChart` of the base
exponential slice chart `LieGroup.baseCosetChart` around `QuotientGroup.mk 1 : G ⧸ K`.

## Main declarations

* `LieGroup.cosetSlicePartialDiffeomorph`: local `C^∞` partial diffeomorphism around `1 : G`
  inverting `(m, Y) ↦ lieExp m * lieExp Y` on a transverse slice neighborhood.
* `LieGroup.baseCosetChart`, `LieGroup.translatedCosetChart`: base and left-translated open
  partial homeomorphisms from `G ⧸ K` onto an open neighborhood of `0` in `q`.
* `LieGroup.homogeneousChartedSpace`: canonical `ChartedSpace q (G ⧸ K)` structure on left coset
  spaces of closed Lie subgroups.
* `LieGroup.isManifold_homogeneousSpace`, `LieGroup.boundarylessManifold_homogeneousSpace`,
  `LieGroup.translatedCosetChart_mem_maximalAtlas`, `LieGroup.baseCosetChart_mem_maximalAtlas`:
  `C^∞` compatibility, boundarylessness, and maximal-atlas membership of coset slice charts.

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

/-! ### 1. Transverse exponential slice neighborhoods around `1 : G` -/

private theorem cosetProdLocalDiffeomorph {K : Subgroup G}
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    IsLocalDiffeomorphAt 𝓘(ℝ, q × (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞
      (Submodule.lieExpMulLieExp (I := I) (G := G) q
        (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) 0 :=
  Submodule.isLocalDiffeomorphAt_lieExpMulLieExp_zero_of_isCompl (I := I) (G := G)
    q (lieSubalgebraOfSubgroup (I := I) K).toSubmodule hq.symm

private lemma lieExpMulLieExp_mem_localInverse_source {K : Subgroup G}
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    {z : q × (lieSubalgebraOfSubgroup (I := I) K).toSubmodule}
    (hz : z ∈ (cosetProdLocalDiffeomorph q hq).localInverse.target) :
    Submodule.lieExpMulLieExp (I := I) (G := G) q
        (lieSubalgebraOfSubgroup (I := I) K).toSubmodule z ∈
      (cosetProdLocalDiffeomorph q hq).localInverse.source ∧
    (cosetProdLocalDiffeomorph q hq).localInverse
      (Submodule.lieExpMulLieExp (I := I) (G := G) q
        (lieSubalgebraOfSubgroup (I := I) K).toSubmodule z) = z := by
  let hf := cosetProdLocalDiffeomorph q hq
  let Φ₀ := hf.localInverse.toOpenPartialHomeomorph
  have hz' : z ∈ Φ₀.target := hf.localInverse.toOpenPartialHomeomorph_target.symm ▸ hz
  have hx : Φ₀.symm z ∈ hf.localInverse.source :=
    hf.localInverse.toOpenPartialHomeomorph_source ▸ Φ₀.map_target hz'
  have hright : hf.localInverse (Φ₀.symm z) = z := by
    rw [← hf.localInverse.toFun'_toOpenPartialHomeomorph]
    exact Φ₀.right_inv hz'
  have hψ : Submodule.lieExpMulLieExp (I := I) (G := G) q
      (lieSubalgebraOfSubgroup (I := I) K).toSubmodule z = Φ₀.symm z := by
    conv_lhs => rw [← hright]
    exact hf.localInverse_right_inv hx
  exact ⟨hψ ▸ hx, hf.localInverse_left_inv hz⟩

private lemma isOpen_localInverse_preimage {K : Subgroup G}
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    {S : Set (q × (lieSubalgebraOfSubgroup (I := I) K).toSubmodule)} (hS : IsOpen S) :
    IsOpen ((cosetProdLocalDiffeomorph q hq).localInverse.source ∩
      (cosetProdLocalDiffeomorph q hq).localInverse ⁻¹' S) := by
  let hf := cosetProdLocalDiffeomorph q hq
  let Φ₀ := hf.localInverse.toOpenPartialHomeomorph
  have heq : hf.localInverse.source ∩ hf.localInverse ⁻¹' S = Φ₀.source ∩ Φ₀ ⁻¹' S := by
    rw [hf.localInverse.toOpenPartialHomeomorph_source,
      hf.localInverse.toFun'_toOpenPartialHomeomorph]
  rw [heq]
  exact Φ₀.continuousOn.isOpen_inter_preimage Φ₀.open_source hS

private theorem exists_coset_slice_nhds {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    ∃ W : Set q, ∃ W₁ : Set q, ∃ V : Set (lieSubalgebraOfSubgroup (I := I) K).toSubmodule,
      IsOpen W ∧ IsOpen W₁ ∧ IsOpen V ∧ (0 : q) ∈ W ∧
      (0 : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) ∈ V ∧ W ⊆ W₁ ∧
      W₁ ×ˢ V ⊆ (cosetProdLocalDiffeomorph q hq).localInverse.target ∧
      (∀ X : q, X ∈ W₁ →
        (lieExp (I := I) (X : LeftInvariantDerivation I G) ∈ K ↔ X = 0)) ∧
      (∀ m₁ ∈ W, ∀ m₂ ∈ W,
        (lieExp (I := I) (m₁ : LeftInvariantDerivation I G))⁻¹ *
          lieExp (I := I) (m₂ : LeftInvariantDerivation I G) ∈
          (cosetProdLocalDiffeomorph q hq).localInverse.source ∩
            (cosetProdLocalDiffeomorph q hq).localInverse ⁻¹' (W₁ ×ˢ V)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let hf := cosetProdLocalDiffeomorph q hq
  obtain ⟨ε, hε, hsep⟩ :=
    exists_pos_forall_norm_lt_lieExp_mem_iff_eq_zero_of_disjoint (I := I) hK q hq.disjoint.symm
  have h0_target : ((0 : q), (0 : p)) ∈ hf.localInverse.target := hf.localInverse_mem_target
  obtain ⟨A, B, hA, hB, h0A, h0B, hAB⟩ := isOpen_prod_iff.mp hf.localInverse.open_target 0 0
    h0_target
  let W₁ : Set q := A ∩ Metric.ball (0 : q) ε
  have hW₁_open : IsOpen W₁ := hA.inter Metric.isOpen_ball
  have h0W₁ : (0 : q) ∈ W₁ := ⟨h0A, Metric.mem_ball_self hε⟩
  have hW₁V_sub : W₁ ×ˢ B ⊆ hf.localInverse.target :=
    (prod_mono inter_subset_left Subset.rfl).trans hAB
  let Ω : Set G := hf.localInverse.source ∩ hf.localInverse ⁻¹' (W₁ ×ˢ B)
  have hΩ_open : IsOpen Ω := isOpen_localInverse_preimage q hq (hW₁_open.prod hB)
  have h1_mem_Ω : (1 : G) ∈ Ω := by
    have h00 : (0 : q × p) ∈ W₁ ×ˢ B := ⟨h0W₁, h0B⟩
    have hmem := lieExpMulLieExp_mem_localInverse_source q hq (hW₁V_sub h00)
    have hzero : Submodule.lieExpMulLieExp (I := I) (G := G) q p 0 = 1 :=
      Submodule.lieExpMulLieExp_zero q p
    refine ⟨hzero ▸ hmem.1, ?_⟩
    rw [mem_preimage]
    have hinv1 : hf.localInverse 1 = 0 := hzero ▸ hmem.2
    rw [hinv1]
    exact h00
  let diffExp : q × q → G := fun z ↦
    (lieExp (I := I) (z.1 : LeftInvariantDerivation I G))⁻¹ *
      lieExp (I := I) (z.2 : LeftInvariantDerivation I G)
  have hcont_exp : Continuous (fun m : q ↦ lieExp (I := I) (m : LeftInvariantDerivation I G)) :=
    (contMDiff_lieExp (I := I) (G := G)).continuous.comp continuous_subtypeVal
  have hcont_diff : Continuous diffExp :=
    (hcont_exp.comp continuous_fst).inv.mul (hcont_exp.comp continuous_snd)
  have h00_pre : ((0 : q), (0 : q)) ∈ diffExp ⁻¹' Ω := by
    simpa [diffExp] using h1_mem_Ω
  obtain ⟨U₁, U₂, hU₁, hU₂, h0U₁, h0U₂, hU₁U₂⟩ :=
    isOpen_prod_iff.mp (hΩ_open.preimage hcont_diff) 0 0 h00_pre
  let W : Set q := W₁ ∩ (U₁ ∩ U₂)
  refine ⟨W, W₁, B, hW₁_open.inter (hU₁.inter hU₂), hW₁_open, hB,
    ⟨h0W₁, h0U₁, h0U₂⟩, h0B, inter_subset_left, hW₁V_sub, ?_, ?_⟩
  · intro X hXW₁
    have hXnorm : ‖(X : LeftInvariantDerivation I G)‖ < ε := by
      simpa only [Metric.mem_ball, dist_zero_right, Submodule.norm_coe] using hXW₁.2
    exact (hsep (X : LeftInvariantDerivation I G) X.property hXnorm).trans Submodule.coe_eq_zero
  · intro m₁ hm₁ m₂ hm₂
    have hmem : (m₁, m₂) ∈ U₁ ×ˢ U₂ := ⟨hm₁.2.1, hm₂.2.2⟩
    exact hU₁U₂ hmem

private def cosetSliceW {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) : Set q :=
  (exists_coset_slice_nhds hK q hq).choose

private def cosetSliceW₁ {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) : Set q :=
  (exists_coset_slice_nhds hK q hq).choose_spec.choose

private def cosetSliceV {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    Set (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  (exists_coset_slice_nhds hK q hq).choose_spec.choose_spec.choose

private lemma cosetSlice_spec {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    IsOpen (cosetSliceW hK q hq) ∧ IsOpen (cosetSliceW₁ hK q hq) ∧
      IsOpen (cosetSliceV hK q hq) ∧ (0 : q) ∈ cosetSliceW hK q hq ∧
      (0 : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) ∈ cosetSliceV hK q hq ∧
      cosetSliceW hK q hq ⊆ cosetSliceW₁ hK q hq ∧
      cosetSliceW₁ hK q hq ×ˢ cosetSliceV hK q hq ⊆
        (cosetProdLocalDiffeomorph q hq).localInverse.target ∧
      (∀ X : q, X ∈ cosetSliceW₁ hK q hq →
        (lieExp (I := I) (X : LeftInvariantDerivation I G) ∈ K ↔ X = 0)) ∧
      (∀ m₁ ∈ cosetSliceW hK q hq, ∀ m₂ ∈ cosetSliceW hK q hq,
        (lieExp (I := I) (m₁ : LeftInvariantDerivation I G))⁻¹ *
          lieExp (I := I) (m₂ : LeftInvariantDerivation I G) ∈
          (cosetProdLocalDiffeomorph q hq).localInverse.source ∩
            (cosetProdLocalDiffeomorph q hq).localInverse ⁻¹'
              (cosetSliceW₁ hK q hq ×ˢ cosetSliceV hK q hq)) :=
  (exists_coset_slice_nhds hK q hq).choose_spec.choose_spec.choose_spec

private def cosetExpMap (K : Subgroup G) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (m : q) : G ⧸ K :=
  QuotientGroup.mk (lieExp (I := I) (m : LeftInvariantDerivation I G))

private lemma injOn_cosetExpMap {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    InjOn (cosetExpMap K q) (cosetSliceW hK q hq) := by
  obtain ⟨_, _, _, _, h0V, hWW₁, hW₁V, hsep, hdiff⟩ := cosetSlice_spec hK q hq
  let p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let hf := cosetProdLocalDiffeomorph q hq
  intro m₁ hm₁ m₂ hm₂ heq
  have hxΩ := hdiff m₁ hm₁ m₂ hm₂
  let x := (lieExp (I := I) (m₁ : LeftInvariantDerivation I G))⁻¹ *
    lieExp (I := I) (m₂ : LeftInvariantDerivation I G)
  let z : q × p := hf.localInverse x
  have hzW₁V : z ∈ cosetSliceW₁ hK q hq ×ˢ cosetSliceV hK q hq := hxΩ.2
  have hzprod : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
      lieExp (I := I) (z.2 : LeftInvariantDerivation I G) = x := by
    simpa only [z, Submodule.lieExpMulLieExp_apply] using hf.localInverse_right_inv hxΩ.1
  have hz2K : lieExp (I := I) (z.2 : LeftInvariantDerivation I G) ∈ K :=
    lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK z.2.property
  have hz1K : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) ∈ K := by
    have hmul : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
        lieExp (I := I) (z.2 : LeftInvariantDerivation I G) ∈ K := by
      rw [hzprod]
      exact QuotientGroup.eq.mp heq
    simpa using K.mul_mem hmul (K.inv_mem hz2K)
  have hz1_zero : z.1 = 0 := (hsep z.1 hzW₁V.1).mp hz1K
  have hx_eq : x = lieExp (I := I) (z.2 : LeftInvariantDerivation I G) := by
    rw [← hzprod, hz1_zero, Submodule.coe_zero, lieExp_zero, one_mul]
  have hm₂_eq : Submodule.lieExpMulLieExp (I := I) (G := G) q p (m₁, z.2) =
      Submodule.lieExpMulLieExp (I := I) (G := G) q p (m₂, 0) := by
    rw [Submodule.lieExpMulLieExp_apply, Submodule.lieExpMulLieExp_apply, Submodule.coe_zero,
      lieExp_zero, mul_one, ← hx_eq]
    simp [x]
  have hmem₁ : (m₁, z.2) ∈ hf.localInverse.target := hW₁V ⟨hWW₁ hm₁, hzW₁V.2⟩
  have hmem₂ : (m₂, (0 : p)) ∈ hf.localInverse.target := hW₁V ⟨hWW₁ hm₂, h0V⟩
  have hpair : (m₁, z.2) = (m₂, (0 : p)) := by
    rw [← (lieExpMulLieExp_mem_localInverse_source q hq hmem₁).2, hm₂_eq,
      (lieExpMulLieExp_mem_localInverse_source q hq hmem₂).2]
  exact congrArg Prod.fst hpair

private lemma image_cosetExpMap_eq {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    {U : Set q} (hUW : U ⊆ cosetSliceW hK q hq) :
    cosetExpMap K q '' U =
      (QuotientGroup.mk : G → G ⧸ K) ''
        ((cosetProdLocalDiffeomorph q hq).localInverse.source ∩
          (cosetProdLocalDiffeomorph q hq).localInverse ⁻¹' (U ×ˢ cosetSliceV hK q hq)) := by
  obtain ⟨_, _, _, _, h0V, hWW₁, hW₁V, _, _⟩ := cosetSlice_spec hK q hq
  let p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let hf := cosetProdLocalDiffeomorph q hq
  ext y
  constructor
  · rintro ⟨m, hmU, rfl⟩
    have hm0_target : (m, (0 : p)) ∈ hf.localInverse.target :=
      hW₁V ⟨hWW₁ (hUW hmU), h0V⟩
    obtain ⟨hsrc, hinv⟩ := lieExpMulLieExp_mem_localInverse_source q hq hm0_target
    have hψm : Submodule.lieExpMulLieExp (I := I) (G := G) q p (m, 0) =
        lieExp (I := I) (m : LeftInvariantDerivation I G) := by
      simp [Submodule.lieExpMulLieExp_apply]
    refine ⟨lieExp (I := I) (m : LeftInvariantDerivation I G), ⟨hψm ▸ hsrc, ?_⟩, rfl⟩
    rw [mem_preimage, ← hψm, hinv]
    exact ⟨hmU, h0V⟩
  · rintro ⟨x, ⟨hxsrc, hxUV⟩, rfl⟩
    let z := hf.localInverse x
    have hzUV : z ∈ U ×ˢ cosetSliceV hK q hq := hxUV
    have hzprod : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
        lieExp (I := I) (z.2 : LeftInvariantDerivation I G) = x := by
      simpa only [z, Submodule.lieExpMulLieExp_apply] using hf.localInverse_right_inv hxsrc
    have hz2K : lieExp (I := I) (z.2 : LeftInvariantDerivation I G) ∈ K :=
      lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK z.2.property
    refine ⟨z.1, hzUV.1, ?_⟩
    rw [← hzprod]
    exact (QuotientGroup.mk_mul_of_mem _ hz2K).symm

private lemma isOpen_image_cosetExpMap {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    {U : Set q} (hUW : U ⊆ cosetSliceW hK q hq) (hU : IsOpen U) :
    IsOpen (cosetExpMap K q '' U) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨_, _, hV, _, _, _, _, _, _⟩ := cosetSlice_spec hK q hq
  rw [image_cosetExpMap_eq hK q hq hUW]
  apply QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  exact isOpen_localInverse_preimage q hq (hU.prod hV)

private def cosetSliceOmega {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) : Set G :=
  (cosetProdLocalDiffeomorph q hq).localInverse.source ∩
    (cosetProdLocalDiffeomorph q hq).localInverse ⁻¹'
      (cosetSliceW hK q hq ×ˢ cosetSliceV hK q hq)

private lemma isOpen_cosetSliceOmega {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    IsOpen (cosetSliceOmega hK q hq) := by
  obtain ⟨hW, _, hV, _, _, _, _, _, _⟩ := cosetSlice_spec hK q hq
  exact isOpen_localInverse_preimage q hq (hW.prod hV)

private lemma one_mem_cosetSliceOmega {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    (1 : G) ∈ cosetSliceOmega hK q hq ∧
      (cosetProdLocalDiffeomorph q hq).localInverse 1 = 0 := by
  obtain ⟨_, _, _, h0W, h0V, hWW₁, hW₁V, _, _⟩ := cosetSlice_spec hK q hq
  let p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  have h00_target : (0 : q × p) ∈ (cosetProdLocalDiffeomorph q hq).localInverse.target :=
    hW₁V ⟨hWW₁ h0W, h0V⟩
  obtain ⟨hsrc, hinv⟩ := lieExpMulLieExp_mem_localInverse_source q hq h00_target
  have hzero : Submodule.lieExpMulLieExp (I := I) (G := G) q p 0 = 1 :=
    Submodule.lieExpMulLieExp_zero q p
  have hinv1 : (cosetProdLocalDiffeomorph q hq).localInverse 1 = 0 := hzero ▸ hinv
  refine ⟨⟨hzero ▸ hsrc, ?_⟩, hinv1⟩
  rw [mem_preimage, hinv1]
  exact ⟨h0W, h0V⟩

/-! ### 2. Exponential coset slice charts and `ChartedSpace q (G ⧸ K)` -/

/-- Local `C^∞` partial diffeomorphism around `1 : G` inverting the ordered exponential-product
map `(m, Y) ↦ lieExp m * lieExp Y` on a transverse slice neighborhood of `(0, 0)` in
`q × (lieSubalgebraOfSubgroup K).toSubmodule`. -/
def cosetSlicePartialDiffeomorph {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    PartialDiffeomorph I
      𝓘(ℝ, q × (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) G
      (q × (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) ∞ :=
  (cosetProdLocalDiffeomorph q hq).localInverse.restrOpen
    (cosetSliceOmega hK q hq) (isOpen_cosetSliceOmega hK q hq)

private lemma cosetSlicePartialDiffeomorph_source_eq {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    (cosetSlicePartialDiffeomorph hK q hq).source = cosetSliceOmega hK q hq := by
  change ((cosetProdLocalDiffeomorph q hq).localInverse.restrOpen _ _).source = _
  rw [PartialDiffeomorph.restrOpen_source]
  exact inter_eq_self_of_subset_right inter_subset_left

/-- The identity `1 : G` lies in the source of `cosetSlicePartialDiffeomorph hK q hq`. -/
theorem one_mem_cosetSlicePartialDiffeomorph_source {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    (1 : G) ∈ (cosetSlicePartialDiffeomorph hK q hq).source := by
  rw [cosetSlicePartialDiffeomorph_source_eq]
  exact (one_mem_cosetSliceOmega hK q hq).1

/-- `cosetSlicePartialDiffeomorph hK q hq` maps `1 : G` to `0`. -/
@[simp]
theorem cosetSlicePartialDiffeomorph_one {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    cosetSlicePartialDiffeomorph hK q hq (1 : G) = 0 := by
  change ((cosetProdLocalDiffeomorph q hq).localInverse.restrOpen _ _) (1 : G) = 0
  rw [PartialDiffeomorph.coe_restrOpen]
  exact (one_mem_cosetSliceOmega hK q hq).2

/-- Base open partial homeomorphism on `G ⧸ K` around `QuotientGroup.mk 1` onto an open
neighborhood of `0` in `q`, inverting `m ↦ QuotientGroup.mk (lieExp m)`. -/
def baseCosetChart {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    OpenPartialHomeomorph (G ⧸ K) q := by
  obtain ⟨hW, _, _, _, _, _, _, _, _⟩ := cosetSlice_spec hK q hq
  let W := cosetSliceW hK q hq
  let pe := ((injOn_cosetExpMap hK q hq).toPartialEquiv (cosetExpMap K q) W).symm
  have hsrc : IsOpen pe.source := isOpen_image_cosetExpMap hK q hq Subset.rfl hW
  have hcont_inv : ContinuousOn pe.invFun pe.target := by
    have hcont : Continuous (cosetExpMap K q) :=
      QuotientGroup.continuous_mk.comp
        ((contMDiff_lieExp (I := I) (G := G)).continuous.comp continuous_subtypeVal)
    exact hcont.continuousOn
  have hcont_to : ContinuousOn pe.toFun pe.source := by
    rw [continuousOn_open_iff hsrc]
    intro O hO
    have heq : pe.source ∩ pe.toFun ⁻¹' O = cosetExpMap K q '' (W ∩ O) := by
      ext y
      constructor
      · rintro ⟨hy, hyO⟩
        exact ⟨pe.toFun y, ⟨pe.map_source hy, hyO⟩, pe.left_inv hy⟩
      · rintro ⟨m, ⟨hmW, hmO⟩, rfl⟩
        have hm_src : cosetExpMap K q m ∈ pe.source := ⟨m, hmW, rfl⟩
        have hm_right : pe.toFun (cosetExpMap K q m) = m := pe.right_inv hmW
        exact ⟨hm_src, by rw [mem_preimage, hm_right]; exact hmO⟩
    rw [heq]
    exact isOpen_image_cosetExpMap hK q hq inter_subset_left (hW.inter hO)
  exact
    { toPartialEquiv := pe
      open_source := hsrc
      open_target := hW
      continuousOn_toFun := hcont_to
      continuousOn_invFun := hcont_inv }

/-- The inverse of `baseCosetChart` sends `m : q` to `QuotientGroup.mk (lieExp m)`. -/
@[simp]
theorem baseCosetChart_symm_apply {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (m : q) :
    (baseCosetChart hK q hq).symm m =
      QuotientGroup.mk (lieExp (I := I) (m : LeftInvariantDerivation I G)) := by
  rfl

private lemma baseCosetChart_source_eq {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    (baseCosetChart hK q hq).source = cosetExpMap K q '' cosetSliceW hK q hq :=
  rfl

/-- The origin `0 : q` lies in the target of `baseCosetChart hK q hq`. -/
theorem zero_mem_baseCosetChart_target {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    (0 : q) ∈ (baseCosetChart hK q hq).target :=
  (cosetSlice_spec hK q hq).2.2.2.1

/-- On `(cosetSlicePartialDiffeomorph hK q hq).source`, `baseCosetChart ∘ QuotientGroup.mk` agrees
with the first component of `cosetSlicePartialDiffeomorph`. -/
theorem baseCosetChart_quotientMk_of_mem_source {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q)
    {x : G} (hx : x ∈ (cosetSlicePartialDiffeomorph hK q hq).source) :
    (QuotientGroup.mk x : G ⧸ K) ∈ (baseCosetChart hK q hq).source ∧
      baseCosetChart hK q hq (QuotientGroup.mk x) =
        (cosetSlicePartialDiffeomorph hK q hq x).1 := by
  rw [cosetSlicePartialDiffeomorph_source_eq] at hx
  let hf := cosetProdLocalDiffeomorph q hq
  let z := hf.localInverse x
  have hzprod : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
      lieExp (I := I) (z.2 : LeftInvariantDerivation I G) = x := by
    simpa only [z, Submodule.lieExpMulLieExp_apply] using hf.localInverse_right_inv hx.1
  have hz2K : lieExp (I := I) (z.2 : LeftInvariantDerivation I G) ∈ K :=
    lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK z.2.property
  have hmk : (QuotientGroup.mk x : G ⧸ K) = cosetExpMap K q z.1 := by
    rw [← hzprod]
    exact QuotientGroup.mk_mul_of_mem _ hz2K
  have hsrc : (QuotientGroup.mk x : G ⧸ K) ∈ (baseCosetChart hK q hq).source := by
    rw [baseCosetChart_source_eq, hmk]
    exact ⟨z.1, hx.2.1, rfl⟩
  refine ⟨hsrc, ?_⟩
  rw [hmk]
  have hsymm : (baseCosetChart hK q hq).symm z.1 = cosetExpMap K q z.1 := rfl
  have hcoe : cosetSlicePartialDiffeomorph hK q hq x = z := by
    change ((cosetProdLocalDiffeomorph q hq).localInverse.restrOpen _ _) x = z
    rw [PartialDiffeomorph.coe_restrOpen]
  rw [← hsymm, hcoe]
  exact (baseCosetChart hK q hq).right_inv hx.2.1

/-- The base coset `QuotientGroup.mk 1` lies in `(baseCosetChart hK q hq).source`. -/
theorem one_mem_baseCosetChart_source {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    (QuotientGroup.mk (1 : G) : G ⧸ K) ∈ (baseCosetChart hK q hq).source :=
  (baseCosetChart_quotientMk_of_mem_source hK q hq
    (one_mem_cosetSlicePartialDiffeomorph_source hK q hq)).1

/-- `baseCosetChart hK q hq` maps the base coset `QuotientGroup.mk 1` to `0 : q`. -/
@[simp]
theorem baseCosetChart_one {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    baseCosetChart hK q hq (QuotientGroup.mk (1 : G)) = 0 := by
  rw [(baseCosetChart_quotientMk_of_mem_source hK q hq
    (one_mem_cosetSlicePartialDiffeomorph_source hK q hq)).2,
    cosetSlicePartialDiffeomorph_one]
  rfl

/-- Left-translated coset slice chart at `g : G`, sending `y ↦ baseCosetChart (g⁻¹ • y)`. -/
def translatedCosetChart {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) :
    OpenPartialHomeomorph (G ⧸ K) q :=
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  (Homeomorph.smul g).symm.transOpenPartialHomeomorph (baseCosetChart hK q hq)

/-- Defining equation for `translatedCosetChart`. -/
theorem translatedCosetChart_def {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    translatedCosetChart hK q hq g =
      (Homeomorph.smul g).symm.transOpenPartialHomeomorph (baseCosetChart hK q hq) := by
  rfl

/-- At `g = 1`, `translatedCosetChart` coincides with `baseCosetChart`. -/
@[simp]
theorem translatedCosetChart_one {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    translatedCosetChart hK q hq (1 : G) = baseCosetChart hK q hq := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ext y <;> simp [translatedCosetChart, Homeomorph.smul_symm_apply]

/-- The origin `0 : q` lies in the target of `translatedCosetChart hK q hq g`. -/
theorem zero_mem_translatedCosetChart_target {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) :
    (0 : q) ∈ (translatedCosetChart hK q hq g).target :=
  zero_mem_baseCosetChart_target hK q hq

/-- Every coset `QuotientGroup.mk g` lies in `(translatedCosetChart hK q hq g).source`. -/
theorem quotientMk_mem_translatedCosetChart_source {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) :
    (QuotientGroup.mk g : G ⧸ K) ∈ (translatedCosetChart hK q hq g).source := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hsmul : g⁻¹ • (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk (1 : G) := by
    change (QuotientGroup.mk (g⁻¹ * g) : G ⧸ K) = QuotientGroup.mk (1 : G)
    rw [inv_mul_cancel]
  simpa [translatedCosetChart, Homeomorph.smul_symm_apply, hsmul] using
    one_mem_baseCosetChart_source hK q hq

/-- `translatedCosetChart hK q hq g` maps `QuotientGroup.mk g` to `0 : q`. -/
@[simp]
theorem translatedCosetChart_quotientMk_self {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) :
    translatedCosetChart hK q hq g (QuotientGroup.mk g) = 0 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hsmul : g⁻¹ • (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk (1 : G) := by
    change (QuotientGroup.mk (g⁻¹ * g) : G ⧸ K) = QuotientGroup.mk (1 : G)
    rw [inv_mul_cancel]
  simp [translatedCosetChart, Homeomorph.smul_symm_apply, hsmul]

/-- The inverse of `translatedCosetChart hK q hq g` sends `m : q` to
`QuotientGroup.mk (g * lieExp m)`. -/
@[simp]
theorem translatedCosetChart_symm_apply {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) (m : q) :
    (translatedCosetChart hK q hq g).symm m =
      QuotientGroup.mk (g * lieExp (I := I) (m : LeftInvariantDerivation I G)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [translatedCosetChart, Homeomorph.transOpenPartialHomeomorph_symm_apply,
    Homeomorph.symm_symm, Function.comp_apply, Homeomorph.smul_apply, baseCosetChart_symm_apply]
  rfl

/-- Whenever `g⁻¹ * x` lies in `(cosetSlicePartialDiffeomorph hK q hq).source`,
`QuotientGroup.mk x` belongs to `(translatedCosetChart hK q hq g).source` and
`translatedCosetChart hK q hq g (QuotientGroup.mk x)` equals the first coordinate of
`cosetSlicePartialDiffeomorph hK q hq (g⁻¹ * x)`. -/
theorem translatedCosetChart_quotientMk_of_inv_mul_mem_source {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) {g x : G}
    (hx : g⁻¹ * x ∈ (cosetSlicePartialDiffeomorph hK q hq).source) :
    (QuotientGroup.mk x : G ⧸ K) ∈ (translatedCosetChart hK q hq g).source ∧
      translatedCosetChart hK q hq g (QuotientGroup.mk x) =
        (cosetSlicePartialDiffeomorph hK q hq (g⁻¹ * x)).1 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨hsrc, hval⟩ := baseCosetChart_quotientMk_of_mem_source hK q hq hx
  refine ⟨?_, ?_⟩
  · simpa [translatedCosetChart, Homeomorph.smul_symm_apply] using hsrc
  · simpa [translatedCosetChart, Homeomorph.smul_symm_apply] using hval

/-- Canonical charted-space structure on the left coset space `G ⧸ K` of a finite-dimensional real
smooth Lie group `G` modulo a closed subgroup `K`, modeled on a linear complement `q` to
`(lieSubalgebraOfSubgroup K).toSubmodule`. Its atlas consists of all left translates of the
exponential slice chart around `QuotientGroup.mk 1 : G ⧸ K`, and its preferred chart at `y` uses
`Quotient.out y`. -/
@[instance_reducible]
noncomputable def homogeneousChartedSpace {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    ChartedSpace q (G ⧸ K) where
  atlas := range (translatedCosetChart hK q hq)
  chartAt y := translatedCosetChart hK q hq (Quotient.out y)
  mem_chart_source y := by
    have hout : (QuotientGroup.mk (Quotient.out y) : G ⧸ K) = y := Quotient.out_eq y
    simpa only [hout] using quotientMk_mem_translatedCosetChart_source hK q hq (Quotient.out y)
  chart_mem_atlas y := ⟨Quotient.out y, rfl⟩

/-! ### 3. Smooth transition maps and `IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K)` -/

private lemma contDiffOn_translatedCosetChart_transition {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g h : G) :
    ContDiffOn ℝ ∞
      ((translatedCosetChart hK q hq g).symm.trans (translatedCosetChart hK q hq h))
      ((translatedCosetChart hK q hq g).symm.trans (translatedCosetChart hK q hq h)).source := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let ψinv := cosetSlicePartialDiffeomorph hK q hq
  intro u hu
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hu
  have hu_h : h⁻¹ • (translatedCosetChart hK q hq g).symm u ∈ (baseCosetChart hK q hq).source := by
    simpa [translatedCosetChart, Homeomorph.smul_symm_apply] using hu.2
  rw [translatedCosetChart_symm_apply] at hu_h
  have hu_mk : (QuotientGroup.mk (h⁻¹ * (g * lieExp (I := I) (u : LeftInvariantDerivation I G))) :
      G ⧸ K) ∈ cosetExpMap K q '' cosetSliceW hK q hq := hu_h
  rw [image_cosetExpMap_eq hK q hq Subset.rfl] at hu_mk
  obtain ⟨x₀, hx₀Ω, hx₀eq⟩ := hu_mk
  have hk₀_mem : (h⁻¹ * (g * lieExp (I := I) (u : LeftInvariantDerivation I G)))⁻¹ * x₀ ∈ K :=
    QuotientGroup.eq.mp hx₀eq.symm
  let k₀ : G := (h⁻¹ * (g * lieExp (I := I) (u : LeftInvariantDerivation I G)))⁻¹ * x₀
  have hx₀_prod : h⁻¹ * (g * lieExp (I := I) (u : LeftInvariantDerivation I G)) * k₀ = x₀ :=
    mul_inv_cancel_left _ x₀
  let Φ : q → G := fun z ↦ h⁻¹ * (g * lieExp (I := I) (z : LeftInvariantDerivation I G)) * k₀
  have hΦ_smooth : ContMDiff 𝓘(ℝ, q) I ∞ Φ := by
    have hexp : ContMDiff 𝓘(ℝ, q) I ∞
        (fun z : q ↦ lieExp (I := I) (z : LeftInvariantDerivation I G)) :=
      (contMDiff_lieExp (I := I) (G := G)).comp q.subtypeL.contDiff.contMDiff
    exact (contMDiff_mul_left.comp (contMDiff_mul_left.comp hexp)).mul contMDiff_const
  have hΦu : Φ u = x₀ := hx₀_prod
  have hx₀_src : x₀ ∈ ψinv.source := by
    rwa [cosetSlicePartialDiffeomorph_source_eq]
  have hinv_at : ContMDiffAt I 𝓘(ℝ, q × (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) ∞
      ψinv (Φ u) := by
    rw [hΦu]
    exact ψinv.contMDiffOn_toFun.contMDiffAt (ψinv.open_source.mem_nhds hx₀_src)
  have hcomp_mdiff : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞
      (fun z : q ↦ (ψinv (Φ z)).1) u :=
    contDiff_fst.contMDiff.contMDiffAt.comp u (hinv_at.comp u hΦ_smooth.contMDiffAt)
  have hcomp_cdiff : ContDiffAt ℝ ∞ (fun z : q ↦ (ψinv (Φ z)).1) u :=
    contMDiffAt_iff_contDiffAt.mp hcomp_mdiff
  have hnhds : Φ ⁻¹' ψinv.source ∈ 𝓝 u :=
    hΦ_smooth.continuous.continuousAt.preimage_mem_nhds
      (ψinv.open_source.mem_nhds (hΦu.symm ▸ hx₀_src))
  refine (hcomp_cdiff.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hnhds] with z hz
  have hπΦ : (QuotientGroup.mk (Φ z) : G ⧸ K) =
      h⁻¹ • (translatedCosetChart hK q hq g).symm z := by
    rw [translatedCosetChart_symm_apply]
    exact QuotientGroup.mk_mul_of_mem _ hk₀_mem
  have hval := (baseCosetChart_quotientMk_of_mem_source hK q hq hz).2
  rw [hπΦ] at hval
  simpa [OpenPartialHomeomorph.coe_trans, translatedCosetChart, Homeomorph.smul_symm_apply]
    using hval

/-- Equipped with `homogeneousChartedSpace hK q hq`, the left coset space `G ⧸ K` is a smooth
(`C^∞`) manifold modeled on `𝓘(ℝ, q)`. -/
theorem isManifold_homogeneousSpace {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  refine isManifold_of_contDiffOn 𝓘(ℝ, q) ∞ (G ⧸ K) ?_
  rintro e₁ e₂ ⟨g, rfl⟩ ⟨h, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_def, id_eq, preimage_id_eq, range_id, inter_univ] using
      contDiffOn_translatedCosetChart_transition hK q hq g h

/-- Equipped with `homogeneousChartedSpace hK q hq`, the left coset space `G ⧸ K` is a
boundaryless manifold modeled on `𝓘(ℝ, q)`. -/
theorem boundarylessManifold_homogeneousSpace {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    BoundarylessManifold 𝓘(ℝ, q) (G ⧸ K) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  infer_instance

/-- Every left-translated coset chart `translatedCosetChart hK q hq g` belongs to the `C^∞`
maximal atlas of `(G ⧸ K, homogeneousChartedSpace hK q hq)`. -/
theorem translatedCosetChart_mem_maximalAtlas {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) (g : G) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    translatedCosetChart hK q hq g ∈ IsManifold.maximalAtlas 𝓘(ℝ, q) ∞ (G ⧸ K) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  exact IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, q)) (n := ∞) ⟨g, rfl⟩

/-- The base coset chart `baseCosetChart hK q hq` around `QuotientGroup.mk 1` belongs to the `C^∞`
maximal atlas of `(G ⧸ K, homogeneousChartedSpace hK q hq)`. -/
theorem baseCosetChart_mem_maximalAtlas {K : Subgroup G} (hK : IsClosed (K : Set G))
    (q : Submodule ℝ (LeftInvariantDerivation I G))
    (hq : IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule q) :
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    baseCosetChart hK q hq ∈ IsManifold.maximalAtlas 𝓘(ℝ, q) ∞ (G ⧸ K) := by
  dsimp only
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  have h1 := translatedCosetChart_mem_maximalAtlas hK q hq (1 : G)
  dsimp only at h1
  rwa [translatedCosetChart_one] at h1

end LieGroup

end
