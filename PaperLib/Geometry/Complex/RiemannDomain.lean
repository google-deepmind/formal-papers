module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Covering.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Topology.Covering.Proper

/-!
# Unbranched and Proper Riemann Domains and Pullback Models

An *unbranched Riemann domain* over an open subset $U$ of a complex normed space $E$ is a complex
manifold $\Delta$ modelled on $E$ with a holomorphic local biholomorphism $p : \Delta \to E$ of
range $U$. When every compact $K \subseteq U$ has compact preimage $p^{-1}(K)$, $(\Delta, p)$ is a
*proper Riemann domain* over $U$.

## Main declarations

* `Complex.IsRiemannDomain`, `Complex.IsProperRiemannDomain` (`_def`, `_iff`, projections), and
  `Complex.isProperRiemannDomain_subtype_val`.
* `Complex.IsRiemannDomain.exists_holomorphic_localInverse`, `.isLocalHomeomorph`,
  `.firstCountableTopology`, `.locallyPathConnectedSpace`, `.locallyConnectedSpace`.
* `Complex.IsProperRiemannDomain.isCoveringMapOn`, `.existsUnique_liftPath_icc`,
  `.existsUnique_liftPath_ico`, `.exists_subseq_tendsto_of_mem_preimage_compact`.
* `Complex.isPathConnected_compl_of_isClosed_isDiscrete`,
  `Complex.isClosed_isDiscrete_zeroSet_of_mdifferentiable`: discrete complements on 1D Riemann
  surfaces.
* `Complex.RootRiemannDomain`, `Complex.ExpRiemannDomain`, `Complex.SinRiemannDomain` with their
  `chartedSpace`, `isManifold`, (non-)proper Riemann domain theorems, holomorphic fiber-coordinate
  theorems, and nontrivial witnesses on $\mathbb{C}$.
-/

public section

open Filter IsManifold Set Topology
open scoped ContDiff Manifold

namespace Complex

/-! ### 1. Unbranched and proper Riemann domains -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Δ : Type*} [TopologicalSpace Δ] [ChartedSpace E Δ]

/-- An **unbranched Riemann domain** over an open subset `U` of a complex normed space `E` is a
complex manifold `Δ` modelled on `E` equipped with a holomorphic map `p : Δ → E` with range `U`
whose manifold differential `mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) p x` is bijective at every `x : Δ`. -/
@[expose] def IsRiemannDomain (p : Δ → E) (U : Set E) : Prop :=
  IsOpen U ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) p ∧
    (∀ x : Δ, Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) p x)) ∧ Set.range p = U

theorem isRiemannDomain_def (p : Δ → E) (U : Set E) :
    IsRiemannDomain p U = (IsOpen U ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) p ∧
      (∀ x : Δ, Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) p x)) ∧ Set.range p = U) := rfl

@[simp, grind =]
theorem isRiemannDomain_iff (p : Δ → E) (U : Set E) :
    IsRiemannDomain p U ↔ IsOpen U ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) p ∧
      (∀ x : Δ, Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) p x)) ∧ Set.range p = U := Iff.rfl

/-- A **proper Riemann domain** over `U` is an unbranched Riemann domain `(Δ, p)` over `U` such
that every compact subset `K ⊆ U` has compact preimage `p ⁻¹' K`. -/
@[expose] def IsProperRiemannDomain (p : Δ → E) (U : Set E) : Prop :=
  IsRiemannDomain p U ∧ ∀ K ⊆ U, IsCompact K → IsCompact (p ⁻¹' K)

theorem isProperRiemannDomain_def (p : Δ → E) (U : Set E) :
    IsProperRiemannDomain p U =
      (IsRiemannDomain p U ∧ ∀ K ⊆ U, IsCompact K → IsCompact (p ⁻¹' K)) := rfl

@[simp, grind =]
theorem isProperRiemannDomain_iff (p : Δ → E) (U : Set E) :
    IsProperRiemannDomain p U ↔
      IsRiemannDomain p U ∧ ∀ K ⊆ U, IsCompact K → IsCompact (p ⁻¹' K) := Iff.rfl

theorem IsRiemannDomain.isOpen {p : Δ → E} {U : Set E} (hp : IsRiemannDomain p U) :
    IsOpen U := hp.1

theorem IsRiemannDomain.mdifferentiable {p : Δ → E} {U : Set E} (hp : IsRiemannDomain p U) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) p := hp.2.1

theorem IsRiemannDomain.bijective_mfderiv {p : Δ → E} {U : Set E} (hp : IsRiemannDomain p U)
    (x : Δ) : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) p x) := hp.2.2.1 x

theorem IsRiemannDomain.range_eq {p : Δ → E} {U : Set E} (hp : IsRiemannDomain p U) :
    Set.range p = U := hp.2.2.2

theorem IsRiemannDomain.mem_target {p : Δ → E} {U : Set E} (hp : IsRiemannDomain p U) (x : Δ) :
    p x ∈ U := hp.range_eq ▸ Set.mem_range_self x

theorem IsProperRiemannDomain.isRiemannDomain {p : Δ → E} {U : Set E}
    (hp : IsProperRiemannDomain p U) : IsRiemannDomain p U := hp.1

theorem IsProperRiemannDomain.isCompact_preimage {p : Δ → E} {U : Set E}
    (hp : IsProperRiemannDomain p U) {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K) :
    IsCompact (p ⁻¹' K) := hp.2 K hKU hK

end Definitions

section LocalInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Δ : Type*} [TopologicalSpace Δ] [ChartedSpace E Δ] [IsManifold 𝓘(ℂ, E) 1 Δ]

/-- **Holomorphic local inverse theorem for unbranched Riemann domains.** Near any point `x` of an
unbranched Riemann domain `p : Δ → U` over a finite-dimensional complex normed space `E`, there
exist an open neighborhood `V ⊆ U` of `p x` and a holomorphic map `η : E → Δ` on `V` sending
`p x` to `x` and inverting `p` on `V` and `η '' V`, with `η '' V` open in `Δ`. -/
theorem IsRiemannDomain.exists_holomorphic_localInverse {p : Δ → E} {U : Set E}
    (hp : IsRiemannDomain p U) (x : Δ) :
    ∃ (V : Set E) (η : E → Δ), IsOpen V ∧ p x ∈ V ∧ V ⊆ U ∧
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) η V ∧ η (p x) = x ∧ (∀ z ∈ V, p (η z) = z) ∧
      IsOpen (η '' V) ∧ ∀ y ∈ η '' V, η (p y) = y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let c := chartAt E x
  have hcx : x ∈ c.source := mem_chart_source E x
  have hct : c x ∈ c.target := c.map_source hcx
  let f : E → E := p ∘ c.symm
  have hf_at : ContDiffAt ℂ 1 f (c x) :=
    (contMDiffOn_iff_contDiffOn.mp <| hp.mdifferentiable.contMDiff.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x))).contDiffAt
        (c.open_target.mem_nhds hct)
  let L : E →L[ℂ] E := (tangentSpaceCastModel 𝓘(ℂ, E) (p x)).toContinuousLinearMap.comp
    ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) p x).comp
      (tangentSpaceCastModel 𝓘(ℂ, E) x).symm.toContinuousLinearMap)
  have hL_bij : Function.Bijective L := (tangentSpaceCastModel 𝓘(ℂ, E) (p x)).bijective.comp
    ((hp.bijective_mfderiv x).comp (tangentSpaceCastModel 𝓘(ℂ, E) x).symm.bijective)
  let f' : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL_bij.1) (LinearMap.range_eq_top.mpr hL_bij.2)
  have hf'_has : HasFDerivAt f (f' : E →L[ℂ] E) (c x) := by
    have h1 : HasFDerivAt f L (c x) := by
      rw [← hasFDerivWithinAt_univ]
      simpa [f, L, writtenInExtChartAt, extChartAt, Function.comp_def, mfld_simps, c] using
        (hp.mdifferentiable x).hasMFDerivAt.2
    exact (ContinuousLinearEquiv.coe_ofBijective L _ _ : (f' : E →L[ℂ] E) = L) ▸ h1
  let φ : OpenPartialHomeomorph E E := hf_at.toOpenPartialHomeomorph f hf'_has one_ne_zero
  have hfx_eq : f (c x) = p x := by simp [f, c.left_inv hcx]
  have hφ_symm_px : φ.symm (p x) = c x := by
    rw [← hfx_eq]; exact hf_at.localInverse_apply_image hf'_has one_ne_zero
  have hφ_inv_cd : ContDiffAt ℂ 1 φ.symm (p x) := by
    simpa [hfx_eq, φ, ContDiffAt.localInverse, ContDiffAt.toOpenPartialHomeomorph,
      HasStrictFDerivAt.localInverse] using hf_at.to_localInverse hf'_has one_ne_zero
  obtain ⟨V₂, hV₂_sub, hV₂_open, hpx_V₂⟩ := mem_nhds_iff.mp (hφ_inv_cd.eventually (by simp))
  let V : Set E := (φ.target ∩ φ.symm ⁻¹' c.target) ∩ V₂
  have hV_open : IsOpen V :=
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target c.open_target).inter hV₂_open
  let η : E → Δ := c.symm ∘ φ.symm
  have hη_right : ∀ z ∈ V, p (η z) = z := fun z hz ↦ φ.right_inv hz.1.1
  have hη_mdiff : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) η V :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x)).mdifferentiableOn
      one_ne_zero).comp (DifferentiableOn.mdifferentiableOn fun z hz ↦
        ((hV₂_sub hz.2).differentiableAt one_ne_zero).differentiableWithinAt) (fun _ hz ↦ hz.1.2)
  have hφ_img_open : IsOpen (φ.symm '' V) := by
    rw [φ.symm_image_eq_source_inter_preimage (inter_subset_left.trans inter_subset_left)]
    exact φ.continuousOn.isOpen_inter_preimage φ.open_source hV_open
  have hη_img_open : IsOpen (η '' V) := by
    rw [show η '' V = c.symm '' (φ.symm '' V) by ext; simp [η],
      c.symm_image_eq_source_inter_preimage (by rintro _ ⟨_, hz, rfl⟩; exact hz.1.2)]
    exact c.continuousOn.isOpen_inter_preimage c.open_source hφ_img_open
  refine ⟨V, η, hV_open, ⟨⟨hfx_eq ▸ hf_at.image_mem_toOpenPartialHomeomorph_target hf'_has
    one_ne_zero, by simpa [hφ_symm_px] using hct⟩, hpx_V₂⟩,
    fun z hz ↦ by rw [← hη_right z hz]; exact hp.mem_target _, hη_mdiff,
    by simp [η, hφ_symm_px, c.left_inv hcx], hη_right, hη_img_open, ?_⟩
  rintro y ⟨z, hz, rfl⟩; rw [hη_right z hz]

/-- The projection of an unbranched Riemann domain over a finite-dimensional complex normed space
is a local homeomorphism. -/
theorem IsRiemannDomain.isLocalHomeomorph {p : Δ → E} {U : Set E}
    (hp : IsRiemannDomain p U) : IsLocalHomeomorph p := fun x ↦ by
  obtain ⟨V, η, hV_open, hpx_V, -, hη_mdiff, hη_px, hη_right, hη_img_open, hη_left⟩ :=
    hp.exists_holomorphic_localInverse x
  exact ⟨{
    toFun := p, invFun := η, source := η '' V, target := V
    map_source' := by rintro y ⟨z, hz, rfl⟩; rwa [hη_right z hz]
    map_target' := fun z hz ↦ ⟨z, hz, rfl⟩
    left_inv' := hη_left, right_inv' := hη_right
    open_source := hη_img_open, open_target := hV_open
    continuousOn_toFun := hp.mdifferentiable.continuous.continuousOn
    continuousOn_invFun := hη_mdiff.continuousOn }, ⟨p x, hpx_V, hη_px⟩, rfl⟩

/-- Every unbranched Riemann domain over a finite-dimensional complex normed space is
first-countable. -/
theorem IsRiemannDomain.firstCountableTopology {p : Δ → E} {U : Set E}
    (hp : IsRiemannDomain p U) : FirstCountableTopology Δ := ⟨fun x ↦ by
  obtain ⟨e, hx, -⟩ := hp.isLocalHomeomorph x
  rw [← e.symm_map_nhds_eq hx]
  exact inferInstance⟩

/-- Every unbranched Riemann domain over a finite-dimensional complex normed space is locally
path-connected. -/
theorem IsRiemannDomain.locallyPathConnectedSpace {p : Δ → E} {U : Set E}
    (hp : IsRiemannDomain p U) : LocallyPathConnectedSpace Δ :=
  ⟨fun x ↦ ⟨fun s ↦ ⟨fun hs ↦ by
    obtain ⟨e, hx, -⟩ := hp.isLocalHomeomorph x
    let t := s ∩ e.source
    have ht : t ∈ 𝓝 x := Filter.inter_mem hs (e.open_source.mem_nhds hx)
    refine ⟨e.symm '' pathComponentIn (e '' t) (e x), ⟨?_, ?_⟩,
      (?_ : _ ⊆ t).trans inter_subset_left⟩
    · nth_rewrite 1 [← e.left_inv hx]
      exact e.symm.image_mem_nhds (by simp [e.map_source hx])
        (pathComponentIn_mem_nhds <| e.image_mem_nhds hx ht)
    · exact (isPathConnected_pathComponentIn <| mem_image_of_mem e (mem_of_mem_nhds ht)).image'
        (e.continuousOn_symm.mono (pathComponentIn_subset.trans
          ((image_mono inter_subset_right).trans e.image_source_subset)))
    · exact (image_mono pathComponentIn_subset).trans
        (PartialEquiv.symm_image_image_of_subset_source _ inter_subset_right).subset,
    fun ⟨_, hu⟩ ↦ Filter.mem_of_superset hu.1.1 hu.2⟩⟩⟩

/-- Every unbranched Riemann domain over a finite-dimensional complex normed space is locally
connected. -/
theorem IsRiemannDomain.locallyConnectedSpace {p : Δ → E} {U : Set E}
    (hp : IsRiemannDomain p U) : LocallyConnectedSpace Δ := by
  let _ : LocallyPathConnectedSpace Δ := hp.locallyPathConnectedSpace
  exact inferInstance

/-- **Sequential compactness of compact preimages in a proper Riemann domain.** Any sequence in a
proper Riemann domain whose projection remains inside a compact subset `K ⊆ U` has a subsequence
converging to a point of `p ⁻¹' K`. -/
theorem IsProperRiemannDomain.exists_subseq_tendsto_of_mem_preimage_compact
    {p : Δ → E} {U : Set E} (hp : IsProperRiemannDomain p U) {K : Set E}
    (hKU : K ⊆ U) (hK : IsCompact K) {x : ℕ → Δ} (hx : ∀ k, p (x k) ∈ K) :
    ∃ ϑ ∈ p ⁻¹' K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 ϑ) := by
  have : FirstCountableTopology Δ := hp.isRiemannDomain.firstCountableTopology
  exact (hp.isCompact_preimage hKU hK).isSeqCompact hx

end LocalInverse

section ProperCovering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Δ : Type*} [TopologicalSpace Δ] [T2Space Δ] [ChartedSpace E Δ] [IsManifold 𝓘(ℂ, E) 1 Δ]

/-- **Proper Riemann domains are covering maps.** A proper unbranched Riemann domain `p : Δ → U`
over an open subset `U` of a finite-dimensional complex normed space `E` is a covering map over
`U`. -/
theorem IsProperRiemannDomain.isCoveringMapOn {p : Δ → E} {U : Set E}
    (hp : IsProperRiemannDomain p U) : IsCoveringMapOn p U := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  exact IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage
    hp.isRiemannDomain.isOpen hp.isRiemannDomain.isLocalHomeomorph.isLocalHomeomorphOn hp.2

/-- **Unique path lifting on `[0, 1]` for proper Riemann domains.** Any continuous path
`γ : [0, 1] → E` taking values in `U` with a given lift `x₀` of `γ(0)` lifts uniquely to a
continuous path `Γ : [0, 1] → Δ` starting at `x₀`. -/
theorem IsProperRiemannDomain.existsUnique_liftPath_icc {p : Δ → E} {U : Set E}
    (hp : IsProperRiemannDomain p U) {γ : Set.Icc (0 : ℝ) 1 → E}
    (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ U) {x₀ : Δ}
    (hx₀ : p x₀ = γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) :
    ∃! Γ : Set.Icc (0 : ℝ) 1 → Δ,
      Continuous Γ ∧ p ∘ Γ = γ ∧ Γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₀ := by
  have hcov : IsCoveringMap (U.restrictPreimage p) :=
    hp.isCoveringMapOn.isCoveringMap_restrictPreimage
  let γU : C(unitInterval, U) := ⟨fun t ↦ ⟨γ t, hγU t⟩, hγ.subtype_mk hγU⟩
  let e₀ : p ⁻¹' U := ⟨x₀, hp.isRiemannDomain.mem_target x₀⟩
  have hγ₀ : γU 0 = U.restrictPreimage p e₀ := Subtype.ext hx₀.symm
  let ΓU := hcov.liftPath γU e₀ hγ₀
  refine ⟨fun t ↦ (ΓU t).val, ⟨continuous_subtypeVal.comp ΓU.continuous,
    funext fun t ↦ congrArg Subtype.val (congr_fun (hcov.liftPath_lifts γU e₀ hγ₀) t),
    congrArg Subtype.val (hcov.liftPath_zero γU e₀ hγ₀)⟩, ?_⟩
  rintro Γ' ⟨hΓ'_cont, hΓ'_lifts, hΓ'_zero⟩
  have hΓ'U : (fun t ↦ (⟨Γ' t, hp.isRiemannDomain.mem_target (Γ' t)⟩ : p ⁻¹' U)) = ΓU :=
    (hcov.eq_liftPath_iff hγ₀).mpr ⟨hΓ'_cont.subtype_mk _,
      funext fun t ↦ Subtype.ext (congr_fun hΓ'_lifts t), Subtype.ext hΓ'_zero⟩
  exact funext fun t ↦ congrArg Subtype.val (congr_fun hΓ'U t)

/-- Rescaled path lifting on `[0, b]` for `0 < b`, derived from lifting on `[0, 1]`. -/
private theorem IsProperRiemannDomain.existsUnique_liftPath_icc_right {p : Δ → E} {U : Set E}
    (hp : IsProperRiemannDomain p U) {b : ℝ} (hb : 0 < b) {γ : Set.Icc (0 : ℝ) b → E}
    (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ U) {x₀ : Δ}
    (hx₀ : p x₀ = γ ⟨0, Set.left_mem_Icc.mpr hb.le⟩) :
    ∃! Γ : Set.Icc (0 : ℝ) b → Δ,
      Continuous Γ ∧ p ∘ Γ = γ ∧ Γ ⟨0, Set.left_mem_Icc.mpr hb.le⟩ = x₀ := by
  let fwd : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) b :=
    fun s ↦ ⟨b * s.val, ⟨mul_nonneg hb.le s.property.1, by nlinarith [s.property.2]⟩⟩
  let bwd : Set.Icc (0 : ℝ) b → Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨t.val / b, ⟨div_nonneg t.property.1 hb.le, (div_le_one hb).mpr t.property.2⟩⟩
  have hfwd_c : Continuous fwd := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  have hbwd_c : Continuous bwd := (continuous_subtypeVal.div_const b).subtype_mk _
  have hfwd_bwd : ∀ t, fwd (bwd t) = t := fun t ↦ Subtype.ext (mul_div_cancel₀ t.val hb.ne')
  have hfwd0 : fwd ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = ⟨0, Set.left_mem_Icc.mpr hb.le⟩ :=
    Subtype.ext (mul_zero b)
  obtain ⟨Γ₁, ⟨hΓ₁_c, hΓ₁_l, hΓ₁_0⟩, hΓ₁_u⟩ := hp.existsUnique_liftPath_icc (hγ.comp hfwd_c)
    (fun s ↦ hγU (fwd s))
    (by change p x₀ = γ (fwd ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩); rw [hfwd0]; exact hx₀)
  refine ⟨Γ₁ ∘ bwd, ⟨hΓ₁_c.comp hbwd_c,
    funext fun t ↦ by simpa [Function.comp_apply, hfwd_bwd t] using congr_fun hΓ₁_l (bwd t),
    by simpa [Function.comp_apply, show bwd ⟨0, Set.left_mem_Icc.mpr hb.le⟩ =
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ from Subtype.ext (zero_div b)] using hΓ₁_0⟩, ?_⟩
  rintro Γ' ⟨hΓ'_c, hΓ'_l, hΓ'_0⟩
  have hcomp := hΓ₁_u (Γ' ∘ fwd) ⟨hΓ'_c.comp hfwd_c, funext fun s ↦ congr_fun hΓ'_l (fwd s), by
    change Γ' (fwd ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) = x₀; rw [hfwd0]; exact hΓ'_0⟩
  exact funext fun t ↦ by simpa [Function.comp_apply, hfwd_bwd t] using congr_fun hcomp (bwd t)

/-- **Unique path lifting on `[0, 1)` for proper Riemann domains.** Any continuous half-open arc
`γ : [0, 1) → E` taking values in `U` with a given lift `x₀` of `γ(0)` lifts uniquely to a
continuous arc `Γ : [0, 1) → Δ` starting at `x₀`. -/
theorem IsProperRiemannDomain.existsUnique_liftPath_ico {p : Δ → E} {U : Set E}
    (hp : IsProperRiemannDomain p U) {γ : Set.Ico (0 : ℝ) 1 → E}
    (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ U) {x₀ : Δ}
    (hx₀ : p x₀ = γ ⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩) :
    ∃! Γ : Set.Ico (0 : ℝ) 1 → Δ,
      Continuous Γ ∧ p ∘ Γ = γ ∧ Γ ⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩ = x₀ := by
  have hex : ∀ (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1),
      ∃! Γb : Set.Icc (0 : ℝ) b → Δ, Continuous Γb ∧
        (∀ s : Set.Icc (0 : ℝ) b, p (Γb s) =
          γ ⟨s.val, ⟨s.property.1, lt_of_le_of_lt s.property.2 hb1⟩⟩) ∧
        Γb ⟨0, Set.left_mem_Icc.mpr hb0.le⟩ = x₀ := fun b hb0 hb1 ↦ by
    let incl : Set.Icc (0 : ℝ) b → Set.Ico (0 : ℝ) 1 :=
      fun s ↦ ⟨s.val, ⟨s.property.1, lt_of_le_of_lt s.property.2 hb1⟩⟩
    obtain ⟨Γb, ⟨h1, h2, h3⟩, hu⟩ := hp.existsUnique_liftPath_icc_right hb0
      (hγ.comp (continuous_subtypeVal.subtype_mk _)) (fun s ↦ hγU (incl s)) hx₀
    exact ⟨Γb, ⟨h1, fun s ↦ congr_fun h2 s, h3⟩, fun Γ' ⟨hc, hl, hz⟩ ↦ hu Γ' ⟨hc, funext hl, hz⟩⟩
  let liftOn (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) := (hex b hb0 hb1).choose
  have hspec (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) := (hex b hb0 hb1).choose_spec.1
  have huniq (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) := (hex b hb0 hb1).choose_spec.2
  have hagree : ∀ (b₁ b₂ : ℝ) (hb₁0 : 0 < b₁) (hb₁1 : b₁ < 1) (hb₂0 : 0 < b₂) (hb₂1 : b₂ < 1)
      (hle : b₁ ≤ b₂) (s : Set.Icc (0 : ℝ) b₁),
      liftOn b₂ hb₂0 hb₂1 ⟨s.val, ⟨s.property.1, s.property.2.trans hle⟩⟩ = liftOn b₁ hb₁0 hb₁1 s :=
    fun b₁ b₂ hb₁0 hb₁1 hb₂0 hb₂1 hle s ↦ congr_fun (huniq b₁ hb₁0 hb₁1
      (fun u ↦ liftOn b₂ hb₂0 hb₂1 ⟨u.val, ⟨u.property.1, u.property.2.trans hle⟩⟩)
      ⟨(hspec b₂ hb₂0 hb₂1).1.comp (continuous_subtypeVal.subtype_mk _),
        fun u ↦ (hspec b₂ hb₂0 hb₂1).2.1 ⟨u.val, ⟨u.property.1, u.property.2.trans hle⟩⟩,
        (hspec b₂ hb₂0 hb₂1).2.2⟩) s
  let mid (t : Set.Ico (0 : ℝ) 1) : ℝ := (t.val + 1) / 2
  have hmid0 (t : Set.Ico (0 : ℝ) 1) : 0 < mid t := by dsimp [mid]; linarith [t.property.1]
  have hmid1 (t : Set.Ico (0 : ℝ) 1) : mid t < 1 := by dsimp [mid]; linarith [t.property.2]
  have hle_mid (t : Set.Ico (0 : ℝ) 1) : t.val ≤ mid t := by dsimp [mid]; linarith [t.property.2]
  let Γ : Set.Ico (0 : ℝ) 1 → Δ :=
    fun t ↦ liftOn (mid t) (hmid0 t) (hmid1 t) ⟨t.val, ⟨t.property.1, hle_mid t⟩⟩
  have hΓ_eq : ∀ (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (t : Set.Ico (0 : ℝ) 1) (htb : t.val ≤ b),
      Γ t = liftOn b hb0 hb1 ⟨t.val, ⟨t.property.1, htb⟩⟩ := fun b hb0 hb1 t htb ↦
    (hagree (mid t) (max b (mid t)) (hmid0 t) (hmid1 t) (lt_of_lt_of_le hb0 (le_max_left _ _))
      (max_lt hb1 (hmid1 t)) (le_max_right _ _) ⟨t.val, ⟨t.property.1, hle_mid t⟩⟩).symm.trans
      (hagree b (max b (mid t)) hb0 hb1 (lt_of_lt_of_le hb0 (le_max_left _ _))
        (max_lt hb1 (hmid1 t)) (le_max_left _ _) ⟨t.val, ⟨t.property.1, htb⟩⟩)
  have hΓ_cont : Continuous Γ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    let b := mid t₀
    have hW : {t : Set.Ico (0 : ℝ) 1 | t.val < b} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds
        (by dsimp [b, mid]; linarith [t₀.property.2])
    let clamp : Set.Ico (0 : ℝ) 1 → Set.Icc (0 : ℝ) b :=
      fun t ↦ ⟨min t.val b, ⟨le_min t.property.1 (hmid0 t₀).le, min_le_right _ _⟩⟩
    have hloc : ContinuousAt (liftOn b (hmid0 t₀) (hmid1 t₀) ∘ clamp) t₀ :=
      ((hspec b (hmid0 t₀) (hmid1 t₀)).1.comp
        ((continuous_subtypeVal.min continuous_const).subtype_mk _)).continuousAt
    refine hloc.congr (Filter.eventuallyEq_of_mem hW fun t ht ↦ ?_)
    rw [hΓ_eq b (hmid0 t₀) (hmid1 t₀) t (le_of_lt ht)]
    exact congrArg (liftOn b (hmid0 t₀) (hmid1 t₀)) (Subtype.ext (min_eq_left (le_of_lt ht)))
  refine ⟨Γ, ⟨hΓ_cont, funext fun t ↦ (hspec (mid t) (hmid0 t) (hmid1 t)).2.1 _,
    (hspec (mid ⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩) (hmid0 _) (hmid1 _)).2.2⟩, ?_⟩
  rintro Γ' ⟨hΓ'_c, hΓ'_l, hΓ'_0⟩
  refine funext fun t ↦ congr_fun (huniq (mid t) (hmid0 t) (hmid1 t)
    (fun s ↦ Γ' ⟨s.val, ⟨s.property.1, lt_of_le_of_lt s.property.2 (hmid1 t)⟩⟩)
    ⟨hΓ'_c.comp (continuous_subtypeVal.subtype_mk _),
      fun s ↦ congr_fun hΓ'_l _, hΓ'_0⟩) ⟨t.val, ⟨t.property.1, hle_mid t⟩⟩

end ProperCovering

section OpenSubset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Helper constructing `MDifferentiableAt` and bijective `mfderiv` whenever a map `p : Δ → E` has
chart representative locally equal to `id`. -/
private theorem hasMFDerivAt_id_of_writtenInExtChartAt {Δ : Type*} [TopologicalSpace Δ]
    [ChartedSpace E Δ] {p : Δ → E} {x : Δ} (hcont : ContinuousAt p x)
    (hev : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x p =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)] id) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) p x ∧
      Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) p x) := by
  let L : TangentSpace 𝓘(ℂ, E) x →L[ℂ] TangentSpace 𝓘(ℂ, E) (p x) :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (p x)).symm.toContinuousLinearMap.comp
      (tangentSpaceCastModel 𝓘(ℂ, E) x).toContinuousLinearMap
  have hcomp : ((tangentSpaceCastModel 𝓘(ℂ, E) (p x)).toContinuousLinearMap.comp
      (L.comp (tangentSpaceCastModel 𝓘(ℂ, E) x).symm.toContinuousLinearMap)) =
      ContinuousLinearMap.id ℂ E := by ext v; simp [L]
  have hmd : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) p x L :=
    ⟨hcont, by rw [hcomp]; exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt⟩
  refine ⟨hmd.mdifferentiableAt, ?_⟩
  rw [hmd.mfderiv]
  exact (tangentSpaceCastModel 𝓘(ℂ, E) (p x)).symm.bijective.comp
    (tangentSpaceCastModel 𝓘(ℂ, E) x).bijective

/-- Any open subset `U` of a complex normed space `E`, endowed with its canonical open-submanifold
structure, forms a proper Riemann domain over `U` via the subtype inclusion. -/
theorem isProperRiemannDomain_subtype_val (U : TopologicalSpace.Opens E) :
    IsProperRiemannDomain (Subtype.val : U → E) (U : Set E) := by
  have hdiff : ∀ x : U, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → E) x ∧
      Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → E) x) := fun x ↦ by
    refine hasMFDerivAt_id_of_writtenInExtChartAt continuous_subtypeVal.continuousAt ?_
    filter_upwards [TopologicalSpace.Opens.chartAt_subtypeVal_symm_eventuallyEq (H := E) U
      (x := x)] with z hz
    simpa [writtenInExtChartAt, extChartAt, Function.comp_def, mfld_simps] using hz.symm
  refine ⟨⟨U.isOpen, fun x ↦ (hdiff x).1, fun x ↦ (hdiff x).2, Subtype.range_coe⟩,
    fun K hKU hK ↦ ?_⟩
  rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe,
    Set.inter_eq_left.mpr hKU]
  exact hK

end OpenSubset

/-! ### 2. Connected 1D Riemann surfaces: discrete complements and zero sets -/

section RiemannSurfaceDiscrete

/-- A punctured open disc `Metric.ball z r \ {z}` of positive radius in `ℂ` is nonempty and
connected. -/
private theorem isConnected_ball_diff_singleton {z : ℂ} {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball z r \ {z}) := by
  let g : ℝ × ℝ → ℂ := fun p ↦ z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hg_cont : Continuous g :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const)))
  have hg_img : g '' (Set.Ioo 0 r ×ˢ Set.univ) = Metric.ball z r \ {z} := by
    ext w
    refine ⟨fun ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρr⟩, _⟩, h⟩ ↦ h ▸ ⟨?_, fun hw ↦
        hρ0.ne' (by simpa [g, Complex.exp_ne_zero] using sub_eq_zero.mpr hw)⟩,
      fun ⟨hw_ball, hw_ne⟩ ↦ ⟨(‖w - z‖, Complex.arg (w - z)),
        ⟨⟨norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne),
          by rwa [Metric.mem_ball, dist_eq_norm] at hw_ball⟩, trivial⟩,
        by dsimp [g]; rw [Complex.norm_mul_exp_arg_mul_I (w - z), add_sub_cancel]⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρr
  rw [← hg_img]
  exact ((isConnected_Ioo hr).prod isConnected_univ).image g hg_cont.continuousOn

/-- Every point of a 1D complex manifold admits arbitrarily small open chart neighborhoods whose
punctured sets are nonempty and connected. -/
private theorem exists_punctured_connected_nhds {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
    {x : R} {W : Set R} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ B : Set R, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ IsConnected (B \ {x}) := by
  let c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp
    (c.continuousOn_symm.isOpen_inter_preimage c.open_target hW) (c x)
    ⟨c.map_source hcx, by simpa [c.left_inv hcx] using hxW⟩
  have hball_tgt : Metric.ball (c x) r ⊆ c.target := hball_sub.trans inter_subset_left
  have hB_open : IsOpen (c.symm '' Metric.ball (c x) r) := by
    rw [c.symm_image_eq_source_inter_preimage hball_tgt]
    exact c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hB_diff : c.symm '' Metric.ball (c x) r \ {x} = c.symm '' (Metric.ball (c x) r \ {c x}) := by
    ext y
    refine ⟨fun ⟨⟨z, hz, hy⟩, hyx⟩ ↦ ⟨z, ⟨hz, fun hzx ↦ hyx ?_⟩, hy⟩,
      fun ⟨z, ⟨hz, hzx⟩, hy⟩ ↦ ⟨⟨z, hz, hy⟩, fun h ↦ hzx ?_⟩⟩
    · rw [Set.mem_singleton_iff] at hzx ⊢; rw [← hy, hzx, c.left_inv hcx]
    · rw [Set.mem_singleton_iff] at h ⊢; have h1 := congrArg c (hy.trans h)
      rwa [c.right_inv (hball_tgt hz)] at h1
  refine ⟨c.symm '' Metric.ball (c x) r, hB_open, ⟨c x, Metric.mem_ball_self hr, c.left_inv hcx⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact (hball_sub hz).2, hB_diff ▸
      (isConnected_ball_diff_singleton hr).image c.symm
        (c.continuousOn_symm.mono (Set.sdiff_subset.trans hball_tgt))⟩

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [ConnectedSpace R]

/-- **Puncturing a connected Riemann surface along a closed discrete set preserves
path-connectedness.** If `D` is a closed discrete subset of a connected 1D complex manifold `R`,
then `Dᶜ` is path-connected. -/
theorem isPathConnected_compl_of_isClosed_isDiscrete {D : Set R}
    (hD_closed : IsClosed D) (hD_disc : IsDiscrete D) : IsPathConnected Dᶜ := by
  have hDc_open : IsOpen Dᶜ := hD_closed.isOpen_compl
  have hDc_ne : Dᶜ.Nonempty := by
    obtain ⟨x⟩ := ‹ConnectedSpace R›.toNonempty
    by_cases hx : x ∈ D
    · obtain ⟨W, hW_open, hWD⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hD_disc x hx
      obtain ⟨B, -, -, hBW, hB_conn⟩ := exists_punctured_connected_nhds hW_open
        (hWD.symm ▸ Set.mem_singleton x : x ∈ W ∩ D).1
      obtain ⟨y, hyB, hyx⟩ := hB_conn.nonempty
      exact ⟨y, fun hyD ↦ hyx (by have h : y ∈ W ∩ D := ⟨hBW hyB, hyD⟩; rwa [hWD] at h)⟩
    · exact ⟨x, hx⟩
  have hDc_preconn : IsPreconnected Dᶜ := fun u v hu hv hsub hDu hDv ↦ by
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    let ext (w : Set R) : Set R :=
      (w ∩ Dᶜ) ∪ {x ∈ D | ∃ B, IsOpen B ∧ x ∈ B ∧ B \ {x} ⊆ w ∩ Dᶜ}
    have open_ext : ∀ (w : Set R), IsOpen w → IsOpen (ext w) := fun w hw ↦
      isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
        rcases hx with hx | ⟨hxD, B, hB_open, hxB, hB_sub⟩
        · exact ⟨w ∩ Dᶜ, subset_union_left, hw.inter hDc_open, hx⟩
        · exact ⟨B, fun y hy ↦ by
            by_cases hyx : y = x
            · exact Or.inr (hyx ▸ ⟨hxD, B, hB_open, hxB, hB_sub⟩)
            · exact Or.inl (hB_sub ⟨hy, hyx⟩), hB_open, hxB⟩
    have huniv : Set.univ ⊆ ext u ∪ ext v := fun x _ ↦ by
      by_cases hx : x ∈ D
      · obtain ⟨W, hW_open, hWD⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hD_disc x hx
        obtain ⟨B, hB_open, hxB, hBW, hB_conn⟩ := exists_punctured_connected_nhds hW_open
          (hWD.symm ▸ Set.mem_singleton x : x ∈ W ∩ D).1
        have hB_Dc : B \ {x} ⊆ Dᶜ := fun y ⟨hyB, hyx⟩ hyD ↦
          hyx (by have h : y ∈ W ∩ D := ⟨hBW hyB, hyD⟩; rwa [hWD] at h)
        have hB_uv : B \ {x} ⊆ u ∪ v := hB_Dc.trans hsub
        have hB_disj : ((B \ {x}) ∩ (u ∩ v)) = ∅ :=
          Set.subset_empty_iff.mp ((Set.inter_subset_inter_left _ hB_Dc).trans hdisj.subset)
        by_cases hBu : ((B \ {x}) ∩ u).Nonempty
        · by_cases hBv : ((B \ {x}) ∩ v).Nonempty
          · obtain ⟨y, hy⟩ := hB_conn.isPreconnected u v hu hv hB_uv hBu hBv
            exact absurd (hB_disj ▸ hy) (Set.notMem_empty y)
          · exact Or.inl (Or.inr ⟨hx, B, hB_open, hxB, fun y hy ↦
              ⟨(hB_uv hy).resolve_right (fun hyv ↦ hBv ⟨y, hy, hyv⟩), hB_Dc hy⟩⟩)
        · exact Or.inr (Or.inr ⟨hx, B, hB_open, hxB, fun y hy ↦
            ⟨(hB_uv hy).resolve_left (fun hyu ↦ hBu ⟨y, hy, hyu⟩), hB_Dc hy⟩⟩)
      · exact (hsub hx).elim (fun hxu ↦ Or.inl (Or.inl ⟨hxu, hx⟩))
          (fun hxv ↦ Or.inr (Or.inl ⟨hxv, hx⟩))
    obtain ⟨x, -, hxu', hxv'⟩ := isPreconnected_univ (ext u) (ext v) (open_ext u hu) (open_ext v hv)
      huniv (let ⟨x, h1, h2⟩ := hDu; ⟨x, trivial, Or.inl ⟨h2, h1⟩⟩)
      (let ⟨x, h1, h2⟩ := hDv; ⟨x, trivial, Or.inl ⟨h2, h1⟩⟩)
    rcases hxu' with ⟨hxu, hxDc⟩ | ⟨hxD, B₁, hB₁_open, hxB₁, hB₁_sub⟩
    · rcases hxv' with ⟨hxv, -⟩ | ⟨hxD, -⟩
      · exact Set.notMem_empty x (hdisj ▸ ⟨hxDc, hxu, hxv⟩)
      · exact hxDc hxD
    · rcases hxv' with ⟨-, hxDc⟩ | ⟨-, B₂, hB₂_open, hxB₂, hB₂_sub⟩
      · exact hxDc hxD
      · obtain ⟨B, -, -, hB_sub, hB_conn⟩ :=
          exists_punctured_connected_nhds (hB₁_open.inter hB₂_open) ⟨hxB₁, hxB₂⟩
        obtain ⟨y, hyB, hyx⟩ := hB_conn.nonempty
        have hy₁ := hB₁_sub ⟨(hB_sub hyB).1, hyx⟩
        have hy₂ := hB₂_sub ⟨(hB_sub hyB).2, hyx⟩
        exact Set.notMem_empty y (hdisj ▸ ⟨hy₁.2, hy₁.1, hy₂.1⟩)
  let _ : LocallyPathConnectedSpace R := ChartedSpace.locallyPathConnectedSpace ℂ R
  let _ : LocallyPathConnectedSpace ↥Dᶜ := hDc_open.locallyPathConnectedSpace
  let _ : ConnectedSpace ↥Dᶜ := isConnected_iff_connectedSpace.mp ⟨hDc_ne, hDc_preconn⟩
  exact isPathConnected_iff_pathConnectedSpace.mpr PathConnectedSpace.of_locallyPathConnectedSpace

/-- **Zero sets of non-identically-zero holomorphic functions on connected Riemann surfaces.** If
`g : R → ℂ` is holomorphic on a connected 1D complex manifold `R` and does not vanish identically,
then `{x | g x = 0}` is closed and discrete and its complement `{x | g x ≠ 0}` is path-connected. -/
theorem isClosed_isDiscrete_zeroSet_of_mdifferentiable [IsManifold 𝓘(ℂ) 1 R] {g : R → ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (h₀ : ∃ x₀ : R, g x₀ ≠ 0) :
    IsClosed {x : R | g x = 0} ∧ IsDiscrete {x : R | g x = 0} ∧
      IsPathConnected {x : R | g x ≠ 0} := by
  have hclosed : IsClosed {x : R | g x = 0} := isClosed_singleton.preimage hg.continuous
  have hdisc : IsDiscrete {x : R | g x = 0} := isDiscrete_iff_nhdsNE.mpr fun x hx ↦ by
    obtain ⟨x₀, hx₀⟩ := h₀
    have hne : g x ≠ g x₀ := by rw [show g x = 0 from hx]; exact hx₀.symm
    have hnot_const : ¬ EventuallyConst g (𝓝 x) :=
      TauCeti.RiemannSurface.not_eventuallyConst_of_ne hg hne x
    let c := chartAt ℂ x
    have hcx : x ∈ c.source := mem_chart_source ℂ x
    have hFa : AnalyticAt ℂ (g ∘ c.symm) (c x) :=
      TauCeti.analyticAt_comp_chartAt_symm (Filter.Eventually.of_forall hg)
    rcases hFa.eventually_eq_zero_or_eventually_ne_zero with hzero | hnz
    · refine absurd (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨0, ?_⟩) hnot_const
      filter_upwards [(c.continuousAt hcx).eventually hzero,
        c.open_source.mem_nhds hcx] with y hy hyc
      simpa [Function.comp_apply, c.left_inv hyc] using hy
    · have htend : Filter.Tendsto c (𝓝[≠] x) (𝓝[≠] (c x)) := tendsto_nhdsWithin_iff.mpr
        ⟨(c.continuousAt hcx).tendsto.mono_left nhdsWithin_le_nhds, by
          filter_upwards [nhdsWithin_le_nhds (c.open_source.mem_nhds hcx),
            self_mem_nhdsWithin] with y hyc hyx hcy
          exact hyx (c.injOn hyc hcx hcy)⟩
      rw [Filter.inf_principal_eq_bot]
      filter_upwards [htend.eventually hnz,
        nhdsWithin_le_nhds (c.open_source.mem_nhds hcx)] with y hy hyc
      simpa [Function.comp_apply, c.left_inv hyc] using hy
  exact ⟨hclosed, hdisc,
    by simpa [Set.compl_def] using isPathConnected_compl_of_isClosed_isDiscrete hclosed hdisc⟩

end RiemannSurfaceDiscrete

/-! ### 3. Holomorphic pullback Riemann domains -/

section PullbackHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private structure LocalHolInv1D (q : ℂ → ℂ) (W : Set ℂ) (w₀ : ℂ) where
  S₀ : Set ℂ
  T₀ : Set ℂ
  inv : ℂ → ℂ
  open_S₀ : IsOpen S₀
  open_T₀ : IsOpen T₀
  mem_S₀ : w₀ ∈ S₀
  sub_W : ∀ w ∈ S₀, w ∈ W
  mem_T₀ : q w₀ ∈ T₀
  fwd : ∀ w ∈ S₀, q w ∈ T₀ ∧ inv (q w) = w
  bwd : ∀ z ∈ T₀, inv z ∈ S₀ ∧ q (inv z) = z
  diff_inv : DifferentiableOn ℂ inv T₀

private noncomputable def localHolInv1D {q : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hq : DifferentiableOn ℂ q W) (hq' : ∀ w ∈ W, deriv q w ≠ 0) {w₀ : ℂ} (hw₀ : w₀ ∈ W) :
    LocalHolInv1D q W w₀ := by
  have hqa : AnalyticAt ℂ q w₀ := hq.analyticAt (hW.mem_nhds hw₀)
  have hne : deriv q w₀ ≠ 0 := hq' w₀ hw₀
  have hstrict := hqa.hasStrictDerivAt.hasStrictFDerivAt_equiv hne
  let φ : OpenPartialHomeomorph ℂ ℂ := hstrict.toOpenPartialHomeomorph q
  have hφ_src : w₀ ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hT₁ := mem_nhds_iff.mp (hqa.analyticAt_localInverse hne).eventually_analyticAt
  let T₁ := hT₁.choose
  have hT₁_sub : T₁ ⊆ {z | AnalyticAt ℂ φ.symm z} := hT₁.choose_spec.1
  have hT₁_open : IsOpen T₁ := hT₁.choose_spec.2.1
  let T₀ : Set ℂ := T₁ ∩ (φ.target ∩ φ.symm ⁻¹' (φ.source ∩ W))
  have hT₀_open : IsOpen T₀ := hT₁_open.inter
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (φ.open_source.inter hW))
  have hqw₀_T₀ : q w₀ ∈ T₀ :=
    ⟨hT₁.choose_spec.2.2, hstrict.image_mem_toOpenPartialHomeomorph_target,
      by change φ.symm (φ w₀) ∈ φ.source ∩ W; rw [φ.left_inv hφ_src]; exact ⟨hφ_src, hw₀⟩⟩
  exact {
    S₀ := φ.source ∩ q ⁻¹' T₀, T₀, inv := φ.symm
    open_S₀ := φ.continuousOn.isOpen_inter_preimage φ.open_source hT₀_open
    open_T₀ := hT₀_open, mem_S₀ := ⟨hφ_src, hqw₀_T₀⟩
    sub_W := fun w ⟨hw_src, hw_T₀⟩ ↦ by
      have hm : φ.symm (φ w) ∈ φ.source ∩ W := hw_T₀.2.2
      rw [φ.left_inv hw_src] at hm; exact hm.2
    mem_T₀ := hqw₀_T₀, fwd := fun w hw ↦ ⟨hw.2, φ.left_inv hw.1⟩
    bwd := fun z hz ↦ ⟨⟨hz.2.2.1, by
      change q (φ.symm z) ∈ T₀; rwa [show q (φ.symm z) = z from φ.right_inv hz.2.1]⟩,
      φ.right_inv hz.2.1⟩
    diff_inv := fun z hz ↦ (hT₁_sub hz.1).differentiableAt.differentiableWithinAt }

section PullbackCore

variable {h : E → ℂ} {q : ℂ → ℂ} {W : Set ℂ} {P : E × ℂ → Prop}
  (hh : Differentiable ℂ h) (hP : ∀ p : E × ℂ, P p ↔ h p.1 = q p.2 ∧ p.2 ∈ W)
  (hW : IsOpen W) (hq : DifferentiableOn ℂ q W) (hq' : ∀ w ∈ W, deriv q w ≠ 0)

private noncomputable def pullbackChart (p₀ : {p : E × ℂ // P p}) :
    OpenPartialHomeomorph {p : E × ℂ // P p} E := by
  classical
  let d := localHolInv1D hW hq hq' ((hP p₀.val).mp p₀.property).2
  refine {
    toFun := fun p ↦ p.val.1
    invFun := fun x ↦ if hx : h x ∈ d.T₀ then
      ⟨(x, d.inv (h x)), (hP _).mpr ⟨(d.bwd (h x) hx).2.symm, d.sub_W _ (d.bwd (h x) hx).1⟩⟩
      else p₀
    source := {p | h p.val.1 ∈ d.T₀ ∧ p.val.2 ∈ d.S₀}, target := h ⁻¹' d.T₀
    map_source' := fun _ hp ↦ hp.1
    map_target' := fun x hx ↦ by
      have hx' : h x ∈ d.T₀ := hx
      change h (if hx : h x ∈ d.T₀ then _ else p₀).val.1 ∈ d.T₀ ∧
        (if hx : h x ∈ d.T₀ then _ else p₀).val.2 ∈ d.S₀
      simp only [dite_eq_left hx']; exact ⟨hx', (d.bwd (h x) hx').1⟩
    left_inv' := fun p hp ↦ by
      have h1 : h p.val.1 ∈ d.T₀ := hp.1
      change (if hx : h p.val.1 ∈ d.T₀ then _ else p₀) = p; simp only [dite_eq_left h1]
      exact Subtype.ext (Prod.ext rfl (by
        change d.inv (h p.val.1) =
          p.val.2; rw [((hP p.val).mp p.property).1]; exact (d.fwd p.val.2 hp.2).2))
    right_inv' := fun x hx ↦ by
      have hx' : h x ∈ d.T₀ := hx; change (if hx : h x ∈ d.T₀ then _ else p₀).val.1 = x; simp [hx']
    open_source :=
      ((d.open_T₀.preimage hh.continuous).prod d.open_S₀).preimage continuous_subtypeVal
    open_target := d.open_T₀.preimage hh.continuous
    continuousOn_toFun := (continuous_fst.comp continuous_subtypeVal).continuousOn
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk ?_ _
      have heq : (fun x : h ⁻¹' d.T₀ ↦ (if hx : h x.val ∈ d.T₀ then
          (⟨(x.val, d.inv (h x.val)),
            (hP _).mpr ⟨(d.bwd (h x.val) hx).2.symm, d.sub_W _ (d.bwd (h x.val) hx).1⟩⟩ :
            {p : E × ℂ // P p}) else p₀).val) = fun x : h ⁻¹' d.T₀ ↦ (x.val, d.inv (h x.val)) :=
        funext fun x ↦ by have hx : h x.val ∈ d.T₀ := x.property; rw [dite_eq_left hx]
      exact heq ▸ continuous_subtypeVal.prodMk
        (d.diff_inv.continuousOn.comp_continuous (hh.continuous.comp continuous_subtypeVal)
          fun x ↦ x.property) }

@[instance_reducible]
private noncomputable def pullbackChartedSpace : ChartedSpace E {p : E × ℂ // P p} where
  atlas := Set.range (pullbackChart hh hP hW hq hq')
  chartAt := pullbackChart hh hP hW hq hq'
  mem_chart_source p₀ := by
    have hp₀ := (hP p₀.val).mp p₀.property
    let d := localHolInv1D hW hq hq' hp₀.2
    exact ⟨by change h p₀.val.1 ∈ d.T₀; rw [hp₀.1]; exact d.mem_T₀, d.mem_S₀⟩
  chart_mem_atlas := Set.mem_range_self

private theorem pullbackIsManifold :
    let _ : ChartedSpace E {p : E × ℂ // P p} := pullbackChartedSpace hh hP hW hq hq'
    IsManifold 𝓘(ℂ, E) 1 {p : E × ℂ // P p} := by
  dsimp only; let _ : ChartedSpace E {p : E × ℂ // P p} := pullbackChartedSpace hh hP hW hq hq'
  have hgrp : HasGroupoid {p : E × ℂ // P p} (contDiffGroupoid 1 𝓘(ℂ, E)) := ⟨by
    rintro e₁ e₂ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.range_id, Set.preimage_id_eq, Set.inter_univ]
    exact ⟨contDiffOn_id.congr fun x hx ↦ (pullbackChart hh hP hW hq hq' p₁).right_inv hx.1,
      contDiffOn_id.congr fun x hx ↦ (pullbackChart hh hP hW hq hq' p₂).right_inv hx.1⟩⟩
  exact ⟨⟩

private theorem pullbackIsRiemannDomain {U : Set E} (hU_open : IsOpen U)
    (hU_eq : ∀ x : E, x ∈ U ↔ ∃ w ∈ W, h x = q w) :
    let _ : ChartedSpace E {p : E × ℂ // P p} := pullbackChartedSpace hh hP hW hq hq'
    IsRiemannDomain (fun p : {p : E × ℂ // P p} ↦ p.val.1) U := by
  dsimp only; let _ : ChartedSpace E {p : E × ℂ // P p} := pullbackChartedSpace hh hP hW hq hq'
  have hdiff : ∀ p₀ : {p : E × ℂ // P p},
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (fun p : {p : E × ℂ // P p} ↦ p.val.1) p₀ ∧
      Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun p : {p : E × ℂ // P p} ↦ p.val.1) p₀) :=
    fun p₀ ↦ hasMFDerivAt_id_of_writtenInExtChartAt
      (continuous_fst.comp continuous_subtypeVal).continuousAt <| by
      filter_upwards [(chartAt E p₀).open_target.mem_nhds
        ((chartAt E p₀).map_source (mem_chart_source E p₀))] with x hx
      exact (chartAt E p₀).right_inv hx
  refine ⟨hU_open, fun p₀ ↦ (hdiff p₀).1, fun p₀ ↦ (hdiff p₀).2, ?_⟩
  ext x; rw [hU_eq x]
  exact ⟨fun ⟨⟨⟨_, w⟩, hxw⟩, hx⟩ ↦ by cases hx; exact ⟨w, ((hP _).mp hxw).2, ((hP _).mp hxw).1⟩,
    fun ⟨w, hwW, hxw⟩ ↦ ⟨⟨(x, w), (hP _).mpr ⟨hxw, hwW⟩⟩, rfl⟩⟩

private theorem pullbackMDifferentiableSnd :
    let _ : ChartedSpace E {p : E × ℂ // P p} := pullbackChartedSpace hh hP hW hq hq'
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun p : {p : E × ℂ // P p} ↦ p.val.2) := by
  dsimp only; let _ : ChartedSpace E {p : E × ℂ // P p} := pullbackChartedSpace hh hP hW hq hq'
  intro p₀; rw [mdifferentiableAt_iff]
  refine ⟨(continuous_snd.comp continuous_subtypeVal).continuousAt, ?_⟩
  have hp₀ := (hP p₀.val).mp p₀.property
  let d := localHolInv1D hW hq hq' hp₀.2
  have hhp₀ : h p₀.val.1 ∈ d.T₀ := by rw [hp₀.1]; exact d.mem_T₀
  have hdiff_at : DifferentiableAt ℂ (d.inv ∘ h) p₀.val.1 :=
    (d.diff_inv.differentiableAt (d.open_T₀.mem_nhds hhp₀)).comp p₀.val.1 (hh p₀.val.1)
  have hev : (fun x ↦ ((pullbackChart hh hP hW hq hq' p₀).symm x).val.2) =ᶠ[𝓝 p₀.val.1]
      (d.inv ∘ h) := by
    filter_upwards [(d.open_T₀.preimage hh.continuous).mem_nhds hhp₀] with x hx
    classical
    have hx' : h x ∈ d.T₀ := hx
    change (if hx' : h x ∈ d.T₀ then
      (⟨(x, d.inv (h x)), (hP _).mpr ⟨(d.bwd (h x) hx').2.symm, d.sub_W _ (d.bwd (h x) hx').1⟩⟩ :
        {p : E × ℂ // P p}) else p₀).val.2 = d.inv (h x)
    rw [dite_eq_left hx']
  exact (hdiff_at.congr_of_eventuallyEq hev).differentiableWithinAt

end PullbackCore

private theorem not_isCompact_fiber_of_unbounded_seq {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} (hf : Continuous f) {F : Set X} (hF : IsCompact F)
    (seq : ℕ → X) (hmem : ∀ n, seq n ∈ F) {w₀ : ℂ} {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ n : ℕ, (n : ℝ) * c ≤ ‖f (seq n) - w₀‖) : False := by
  obtain ⟨C, hC⟩ := (hF.image hf).isBounded.subset_closedBall w₀
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  have h1 : ‖f (seq N) - w₀‖ ≤ C := by
    have hm : f (seq N) ∈ Metric.closedBall w₀ C := hC ⟨seq N, hmem N, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at hm
  linarith [hnorm N, (div_lt_iff₀ hc).mp hN]

private theorem deriv_pow_ne_zero {d : ℕ} (hd : 0 < d) {w : ℂ} (hw : w ≠ 0) :
    deriv (fun z : ℂ ↦ z ^ d) w ≠ 0 :=
  (hasDerivAt_pow d w).deriv ▸ mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hw)

private theorem cos_ne_zero_of_sin_eq {z w : ℂ} (hz1 : z ≠ 1) (hzm1 : z ≠ -1)
    (hw : Complex.sin w = z) : Complex.cos w ≠ 0 := fun hcos ↦
  (sq_eq_one_iff.mp (by
    have := Complex.sin_sq_add_cos_sq w
    rw [hw, hcos, zero_pow two_ne_zero, add_zero] at this; exact this)).elim hz1 hzm1

end PullbackHelper

/-! ### 4. Concrete pullback Riemann domains: roots, logarithms, and arcsine -/

section ConcreteModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! #### 4a. Root Riemann domain -/

/-- The `d`-th root Riemann domain of `h : E → ℂ`: pairs `(x, w)` with `h x = w ^ d` and `w ≠ 0`. -/
@[expose] def RootRiemannDomain {E : Type*} (h : E → ℂ) (d : ℕ) : Type _ :=
  {q : E × ℂ // h q.1 = q.2 ^ d ∧ q.2 ≠ 0}

instance instTopologicalSpaceRootRiemannDomain {h : E → ℂ} {d : ℕ} :
    TopologicalSpace (RootRiemannDomain h d) :=
  inferInstanceAs (TopologicalSpace {q : E × ℂ // h q.1 = q.2 ^ d ∧ q.2 ≠ 0})

instance instT2SpaceRootRiemannDomain {h : E → ℂ} {d : ℕ} : T2Space (RootRiemannDomain h d) :=
  inferInstanceAs (T2Space {q : E × ℂ // h q.1 = q.2 ^ d ∧ q.2 ≠ 0})

/-- The base projection `RootRiemannDomain h d → E`. -/
@[expose] def RootRiemannDomain.proj {E : Type*} {h : E → ℂ} {d : ℕ}
    (q : RootRiemannDomain h d) : E := q.val.1

/-- The `d`-th root coordinate `RootRiemannDomain h d → ℂ`. -/
@[expose] def RootRiemannDomain.rootVal {E : Type*} {h : E → ℂ} {d : ℕ}
    (q : RootRiemannDomain h d) : ℂ := q.val.2

theorem RootRiemannDomain.proj_def {E : Type*} {h : E → ℂ} {d : ℕ}
    (q : RootRiemannDomain h d) : q.proj = q.val.1 := rfl

theorem RootRiemannDomain.rootVal_def {E : Type*} {h : E → ℂ} {d : ℕ}
    (q : RootRiemannDomain h d) : q.rootVal = q.val.2 := rfl

@[simp, grind =]
theorem RootRiemannDomain.rootVal_pow {E : Type*} {h : E → ℂ} {d : ℕ}
    (q : RootRiemannDomain h d) : q.rootVal ^ d = h q.proj := q.property.1.symm

@[simp]
theorem RootRiemannDomain.rootVal_ne_zero {E : Type*} {h : E → ℂ} {d : ℕ}
    (q : RootRiemannDomain h d) : q.rootVal ≠ 0 := q.property.2

/-- Canonical `ChartedSpace E` on `RootRiemannDomain h d` for holomorphic `h` and `0 < d`. -/
@[instance_reducible]
noncomputable def RootRiemannDomain.chartedSpace {h : E → ℂ} {d : ℕ}
    (hh : Differentiable ℂ h) (hd : 0 < d) : ChartedSpace E (RootRiemannDomain h d) :=
  pullbackChartedSpace hh (fun _ ↦ Iff.rfl) isOpen_ne (differentiable_pow d).differentiableOn
    (fun _ hw ↦ deriv_pow_ne_zero hd hw)

/-- `RootRiemannDomain h d` is a complex `C^1` manifold for holomorphic `h` and `0 < d`. -/
theorem RootRiemannDomain.isManifold {h : E → ℂ} {d : ℕ}
    (hh : Differentiable ℂ h) (hd : 0 < d) :
    let _ : ChartedSpace E (RootRiemannDomain h d) := RootRiemannDomain.chartedSpace hh hd
    IsManifold 𝓘(ℂ, E) 1 (RootRiemannDomain h d) :=
  pullbackIsManifold hh (fun _ ↦ Iff.rfl) isOpen_ne (differentiable_pow d).differentiableOn
    (fun _ hw ↦ deriv_pow_ne_zero hd hw)

/-- **The `d`-th root Riemann domain of a holomorphic function is a proper Riemann domain over
`{x | h x ≠ 0}`.** -/
theorem isProperRiemannDomain_rootRiemannDomain {h : E → ℂ} {d : ℕ}
    (hh : Differentiable ℂ h) (hd : 0 < d) :
    let _ : ChartedSpace E (RootRiemannDomain h d) := RootRiemannDomain.chartedSpace hh hd
    IsProperRiemannDomain (RootRiemannDomain.proj (h := h) (d := d)) {x : E | h x ≠ 0} := by
  dsimp only; let _ : ChartedSpace E (RootRiemannDomain h d) := RootRiemannDomain.chartedSpace hh hd
  have hdom : IsRiemannDomain (RootRiemannDomain.proj (h := h) (d := d)) {x : E | h x ≠ 0} :=
    pullbackIsRiemannDomain hh (fun _ ↦ Iff.rfl) isOpen_ne (differentiable_pow d).differentiableOn
      (fun _ hw ↦ deriv_pow_ne_zero hd hw) (isOpen_ne.preimage hh.continuous)
      (fun x ↦ ⟨fun hx ↦ ⟨Complex.exp (Complex.log (h x) / (d : ℂ)), Complex.exp_ne_zero _, by
        rw [← exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'),
          Complex.exp_log hx]⟩,
        fun ⟨w, hw, hxw⟩ ↦ by change h x ≠ 0; rw [hxw]; exact pow_ne_zero d hw⟩)
  refine ⟨hdom, fun K hKU hK ↦
    (Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (Subtype.val : RootRiemannDomain h d → E × ℂ)).isCompact_iff.mpr ?_⟩
  have himg : (Subtype.val : RootRiemannDomain h d → E × ℂ) ''
      (RootRiemannDomain.proj (h := h) (d := d) ⁻¹' K) =
      {q : E × ℂ | q.1 ∈ K ∧ h q.1 = q.2 ^ d} := by
    ext ⟨x, w⟩
    exact ⟨fun ⟨⟨⟨_, _⟩, ⟨heq, _⟩⟩, hxK, hval⟩ ↦ by cases hval; exact ⟨hxK, heq⟩,
      fun ⟨hxK, heq⟩ ↦ ⟨⟨(x, w), ⟨heq, fun hw0 ↦
        hKU hxK (by rw [hw0, zero_pow hd.ne'] at heq; exact heq)⟩⟩, hxK, rfl⟩⟩
  obtain ⟨M, hM⟩ := (hK.image hh.continuous).isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max 1 M
  have hR1 : 1 ≤ R := le_max_left 1 M
  have hclosed : IsClosed {q : E × ℂ | q.1 ∈ K ∧ h q.1 = q.2 ^ d} :=
    (hK.isClosed.preimage continuous_fst).inter
      (isClosed_eq (hh.continuous.comp continuous_fst) (continuous_snd.pow d))
  have hsub : {q : E × ℂ | q.1 ∈ K ∧ h q.1 = q.2 ^ d} ⊆ K ×ˢ Metric.closedBall (0 : ℂ) R := by
    rintro ⟨x, w⟩ ⟨hxK, heq⟩
    refine ⟨hxK, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_hx : ‖h x‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨x, hxK, rfl⟩
    have hpow_le : ‖w‖ ^ d ≤ R ^ d := calc
      ‖w‖ ^ d = ‖w ^ d‖ := (norm_pow w d).symm
      _ = ‖h x‖ := by rw [← heq]
      _ ≤ M := hnorm_hx
      _ ≤ R := le_max_right 1 M
      _ ≤ R ^ d := le_self_pow₀ hR1 hd.ne'
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (le_trans zero_le_one hR1) hd.ne']
  exact himg.symm ▸ (hK.prod (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset hclosed hsub

/-- The root coordinate `RootRiemannDomain.rootVal` is holomorphic on `RootRiemannDomain h d`. -/
theorem mdifferentiable_rootRiemannDomain_rootVal {h : E → ℂ} {d : ℕ}
    (hh : Differentiable ℂ h) (hd : 0 < d) :
    let _ : ChartedSpace E (RootRiemannDomain h d) := RootRiemannDomain.chartedSpace hh hd
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (RootRiemannDomain.rootVal (h := h) (d := d)) :=
  pullbackMDifferentiableSnd hh (fun _ ↦ Iff.rfl) isOpen_ne (differentiable_pow d).differentiableOn
    (fun _ hw ↦ deriv_pow_ne_zero hd hw)

/-! #### 4b. Exponential (logarithm) Riemann domain -/

/-- The logarithm Riemann domain of `h : E → ℂ`: pairs `(x, w)` with `h x = Complex.exp w`. -/
@[expose] def ExpRiemannDomain {E : Type*} (h : E → ℂ) : Type _ :=
  {q : E × ℂ // h q.1 = Complex.exp q.2}

instance instTopologicalSpaceExpRiemannDomain {h : E → ℂ} :
    TopologicalSpace (ExpRiemannDomain h) :=
  inferInstanceAs (TopologicalSpace {q : E × ℂ // h q.1 = Complex.exp q.2})

instance instT2SpaceExpRiemannDomain {h : E → ℂ} : T2Space (ExpRiemannDomain h) :=
  inferInstanceAs (T2Space {q : E × ℂ // h q.1 = Complex.exp q.2})

/-- The base projection `ExpRiemannDomain h → E`. -/
@[expose] def ExpRiemannDomain.proj {E : Type*} {h : E → ℂ} (q : ExpRiemannDomain h) : E := q.val.1

/-- The logarithm coordinate `ExpRiemannDomain h → ℂ`. -/
@[expose] def ExpRiemannDomain.logVal {E : Type*} {h : E → ℂ} (q : ExpRiemannDomain h) : ℂ :=
  q.val.2

theorem ExpRiemannDomain.proj_def {E : Type*} {h : E → ℂ} (q : ExpRiemannDomain h) :
    q.proj = q.val.1 := rfl

theorem ExpRiemannDomain.logVal_def {E : Type*} {h : E → ℂ} (q : ExpRiemannDomain h) :
    q.logVal = q.val.2 := rfl

@[simp, grind =]
theorem ExpRiemannDomain.exp_logVal {E : Type*} {h : E → ℂ} (q : ExpRiemannDomain h) :
    Complex.exp q.logVal = h q.proj := q.property.symm

/-- Canonical `ChartedSpace E` on `ExpRiemannDomain h` for holomorphic `h`. -/
@[instance_reducible]
noncomputable def ExpRiemannDomain.chartedSpace {h : E → ℂ} (hh : Differentiable ℂ h) :
    ChartedSpace E (ExpRiemannDomain h) :=
  pullbackChartedSpace hh (W := Set.univ) (fun _ ↦ by simp) isOpen_univ
    Complex.differentiable_exp.differentiableOn (fun w _ ↦ by simp [Complex.exp_ne_zero])

/-- `ExpRiemannDomain h` is a complex `C^1` manifold for holomorphic `h`. -/
theorem ExpRiemannDomain.isManifold {h : E → ℂ} (hh : Differentiable ℂ h) :
    let _ : ChartedSpace E (ExpRiemannDomain h) := ExpRiemannDomain.chartedSpace hh
    IsManifold 𝓘(ℂ, E) 1 (ExpRiemannDomain h) :=
  pullbackIsManifold hh (W := Set.univ) (fun _ ↦ by simp) isOpen_univ
    Complex.differentiable_exp.differentiableOn (fun w _ ↦ by simp [Complex.exp_ne_zero])

/-- **The logarithm Riemann domain of a holomorphic function is an unbranched Riemann domain over
`{x | h x ≠ 0}`.** -/
theorem isRiemannDomain_expRiemannDomain {h : E → ℂ} (hh : Differentiable ℂ h) :
    let _ : ChartedSpace E (ExpRiemannDomain h) := ExpRiemannDomain.chartedSpace hh
    IsRiemannDomain (ExpRiemannDomain.proj (h := h)) {x : E | h x ≠ 0} :=
  pullbackIsRiemannDomain hh (W := Set.univ) (fun _ ↦ by simp) isOpen_univ
    Complex.differentiable_exp.differentiableOn (fun w _ ↦ by simp [Complex.exp_ne_zero])
    (isOpen_ne.preimage hh.continuous)
    (fun x ↦ ⟨fun hx ↦ ⟨Complex.log (h x), trivial, (Complex.exp_log hx).symm⟩,
      fun ⟨w, _, hxw⟩ ↦ by change h x ≠ 0; rw [hxw]; exact Complex.exp_ne_zero w⟩)

/-- **Non-properness of `ExpRiemannDomain h`.** Whenever `h` does not vanish identically, the fiber
over any `x₀` with `h x₀ ≠ 0` is unbounded, so `ExpRiemannDomain h` is not proper. -/
theorem not_isProperRiemannDomain_expRiemannDomain {h : E → ℂ} (hh : Differentiable ℂ h)
    (hx₀ : ∃ x₀ : E, h x₀ ≠ 0) :
    let _ : ChartedSpace E (ExpRiemannDomain h) := ExpRiemannDomain.chartedSpace hh
    ¬ IsProperRiemannDomain (ExpRiemannDomain.proj (h := h)) {x : E | h x ≠ 0} := by
  dsimp only; let _ : ChartedSpace E (ExpRiemannDomain h) := ExpRiemannDomain.chartedSpace hh
  intro hprop; obtain ⟨x₀, hx₀⟩ := hx₀; let w₀ : ℂ := Complex.log (h x₀)
  let seq : ℕ → ExpRiemannDomain h := fun n ↦
    ⟨(x₀, w₀ + (n : ℂ) * (2 * Real.pi * Complex.I)), by
      rw [Complex.exp_add, Complex.exp_log hx₀, exp_natCast_mul,
        Complex.exp_two_pi_mul_I, one_pow, mul_one]⟩
  exact not_isCompact_fiber_of_unbounded_seq
    (continuous_snd.comp continuous_subtypeVal : Continuous (ExpRiemannDomain.logVal (h := h)))
    (hprop.isCompact_preimage (Set.singleton_subset_iff.mpr hx₀) isCompact_singleton)
    seq (fun _ ↦ rfl) (w₀ := w₀) (c := 2 * Real.pi) (by positivity) fun n ↦ by
      change (n : ℝ) * (2 * Real.pi) ≤ ‖(w₀ + (n : ℂ) * (2 * Real.pi * Complex.I)) - w₀‖
      rw [add_sub_cancel_left, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]

/-- The logarithm coordinate `ExpRiemannDomain.logVal` is holomorphic on `ExpRiemannDomain h`. -/
theorem mdifferentiable_expRiemannDomain_logVal {h : E → ℂ} (hh : Differentiable ℂ h) :
    let _ : ChartedSpace E (ExpRiemannDomain h) := ExpRiemannDomain.chartedSpace hh
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (ExpRiemannDomain.logVal (h := h)) :=
  pullbackMDifferentiableSnd hh (W := Set.univ) (fun _ ↦ by simp) isOpen_univ
    Complex.differentiable_exp.differentiableOn (fun w _ ↦ by simp [Complex.exp_ne_zero])

/-! #### 4c. Sine (arcsine) Riemann domain -/

/-- The arcsine Riemann domain of `h : E → ℂ`: pairs `(x, w)` with `h x = sin w`, `cos w ≠ 0`. -/
@[expose] def SinRiemannDomain {E : Type*} (h : E → ℂ) : Type _ :=
  {q : E × ℂ // h q.1 = Complex.sin q.2 ∧ Complex.cos q.2 ≠ 0}

instance instTopologicalSpaceSinRiemannDomain {h : E → ℂ} :
    TopologicalSpace (SinRiemannDomain h) :=
  inferInstanceAs (TopologicalSpace {q : E × ℂ // h q.1 = Complex.sin q.2 ∧ Complex.cos q.2 ≠ 0})

instance instT2SpaceSinRiemannDomain {h : E → ℂ} : T2Space (SinRiemannDomain h) :=
  inferInstanceAs (T2Space {q : E × ℂ // h q.1 = Complex.sin q.2 ∧ Complex.cos q.2 ≠ 0})

/-- The base projection `SinRiemannDomain h → E`. -/
@[expose] def SinRiemannDomain.proj {E : Type*} {h : E → ℂ} (q : SinRiemannDomain h) : E := q.val.1

/-- The angle coordinate `SinRiemannDomain h → ℂ`. -/
@[expose] def SinRiemannDomain.angleVal {E : Type*} {h : E → ℂ} (q : SinRiemannDomain h) : ℂ :=
  q.val.2

theorem SinRiemannDomain.proj_def {E : Type*} {h : E → ℂ} (q : SinRiemannDomain h) :
    q.proj = q.val.1 := rfl

theorem SinRiemannDomain.angleVal_def {E : Type*} {h : E → ℂ} (q : SinRiemannDomain h) :
    q.angleVal = q.val.2 := rfl

@[simp, grind =]
theorem SinRiemannDomain.sin_angleVal {E : Type*} {h : E → ℂ} (q : SinRiemannDomain h) :
    Complex.sin q.angleVal = h q.proj := q.property.1.symm

@[simp]
theorem SinRiemannDomain.cos_angleVal_ne_zero {E : Type*} {h : E → ℂ} (q : SinRiemannDomain h) :
    Complex.cos q.angleVal ≠ 0 := q.property.2

/-- Canonical `ChartedSpace E` on `SinRiemannDomain h` for holomorphic `h`. -/
@[instance_reducible]
noncomputable def SinRiemannDomain.chartedSpace {h : E → ℂ} (hh : Differentiable ℂ h) :
    ChartedSpace E (SinRiemannDomain h) :=
  pullbackChartedSpace hh (fun _ ↦ Iff.rfl) (isOpen_ne.preimage Complex.continuous_cos)
    Complex.differentiable_sin.differentiableOn (fun _ hw ↦ Complex.deriv_sin ▸ hw)

/-- `SinRiemannDomain h` is a complex `C^1` manifold for holomorphic `h`. -/
theorem SinRiemannDomain.isManifold {h : E → ℂ} (hh : Differentiable ℂ h) :
    let _ : ChartedSpace E (SinRiemannDomain h) := SinRiemannDomain.chartedSpace hh
    IsManifold 𝓘(ℂ, E) 1 (SinRiemannDomain h) :=
  pullbackIsManifold hh (fun _ ↦ Iff.rfl) (isOpen_ne.preimage Complex.continuous_cos)
    Complex.differentiable_sin.differentiableOn (fun _ hw ↦ Complex.deriv_sin ▸ hw)

/-- **The arcsine Riemann domain of a holomorphic function is an unbranched Riemann domain over
`{x | h x ≠ 1 ∧ h x ≠ -1}`.** -/
theorem isRiemannDomain_sinRiemannDomain {h : E → ℂ} (hh : Differentiable ℂ h) :
    let _ : ChartedSpace E (SinRiemannDomain h) := SinRiemannDomain.chartedSpace hh
    IsRiemannDomain (SinRiemannDomain.proj (h := h)) {x : E | h x ≠ 1 ∧ h x ≠ -1} :=
  pullbackIsRiemannDomain hh (fun _ ↦ Iff.rfl) (isOpen_ne.preimage Complex.continuous_cos)
    Complex.differentiable_sin.differentiableOn (fun _ hw ↦ Complex.deriv_sin ▸ hw)
    ((isClosed_singleton.isOpen_compl.preimage hh.continuous).inter
      (isClosed_singleton.isOpen_compl.preimage hh.continuous))
    (fun x ↦ ⟨fun ⟨hx1, hxm1⟩ ↦ by
      obtain ⟨w, hw⟩ := Complex.sin_surjective (h x)
      exact ⟨w, cos_ne_zero_of_sin_eq hx1 hxm1 hw, hw.symm⟩,
      fun ⟨w, hcos, hxw⟩ ↦ by
        have hsq_ne : Complex.sin w ^ 2 ≠ 1 := fun h1 ↦ by
          have := Complex.sin_sq_add_cos_sq w; rw [h1] at this
          exact hcos (eq_zero_of_pow_eq_zero (by linear_combination this : Complex.cos w ^ 2 = 0))
        change h x ≠ 1 ∧ h x ≠ -1; rw [hxw]
        exact ⟨fun h1 ↦ hsq_ne (by simp [h1]), fun hm1 ↦ hsq_ne (by simp [hm1])⟩⟩)

/-- **Non-properness of `SinRiemannDomain h`.** Whenever `h` takes a value different from `1` and
`-1`, its fiber is an unbounded `2π`-periodic lattice, so `SinRiemannDomain h` is not proper. -/
theorem not_isProperRiemannDomain_sinRiemannDomain {h : E → ℂ} (hh : Differentiable ℂ h)
    (hx₀ : ∃ x₀ : E, h x₀ ≠ 1 ∧ h x₀ ≠ -1) :
    let _ : ChartedSpace E (SinRiemannDomain h) := SinRiemannDomain.chartedSpace hh
    ¬ IsProperRiemannDomain (SinRiemannDomain.proj (h := h)) {x : E | h x ≠ 1 ∧ h x ≠ -1} := by
  dsimp only; let _ : ChartedSpace E (SinRiemannDomain h) := SinRiemannDomain.chartedSpace hh
  intro hprop; obtain ⟨x₀, hx₁, hxm₁⟩ := hx₀; obtain ⟨w₀, hw₀⟩ := Complex.sin_surjective (h x₀)
  let seq : ℕ → SinRiemannDomain h := fun n ↦
    ⟨(x₀, w₀ + (n : ℂ) * (2 * Real.pi)),
      ⟨by rw [Complex.sin_add_nat_mul_two_pi, hw₀],
        by rw [Complex.cos_add_nat_mul_two_pi]; exact cos_ne_zero_of_sin_eq hx₁ hxm₁ hw₀⟩⟩
  exact not_isCompact_fiber_of_unbounded_seq
    (continuous_snd.comp continuous_subtypeVal : Continuous (SinRiemannDomain.angleVal (h := h)))
    (hprop.isCompact_preimage (Set.singleton_subset_iff.mpr ⟨hx₁, hxm₁⟩) isCompact_singleton)
    seq (fun _ ↦ rfl) (w₀ := w₀) (c := 2 * Real.pi) (by positivity) fun n ↦ by
      change (n : ℝ) * (2 * Real.pi) ≤ ‖(w₀ + (n : ℂ) * (2 * Real.pi)) - w₀‖
      rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-- The angle coordinate `SinRiemannDomain.angleVal` is holomorphic on `SinRiemannDomain h`. -/
theorem mdifferentiable_sinRiemannDomain_angleVal {h : E → ℂ} (hh : Differentiable ℂ h) :
    let _ : ChartedSpace E (SinRiemannDomain h) := SinRiemannDomain.chartedSpace hh
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (SinRiemannDomain.angleVal (h := h)) :=
  pullbackMDifferentiableSnd hh (fun _ ↦ Iff.rfl) (isOpen_ne.preimage Complex.continuous_cos)
    Complex.differentiable_sin.differentiableOn (fun _ hw ↦ Complex.deriv_sin ▸ hw)

end ConcreteModels

/-! ### 5. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness: `RootRiemannDomain id 2` is a proper Riemann domain over `ℂ \ {0}`. -/
theorem isProperRiemannDomain_rootRiemannDomain_id_two :
    let _ : ChartedSpace ℂ (RootRiemannDomain (id : ℂ → ℂ) 2) :=
      RootRiemannDomain.chartedSpace differentiable_id (by norm_num)
    IsProperRiemannDomain (RootRiemannDomain.proj (h := (id : ℂ → ℂ)) (d := 2))
      {z : ℂ | z ≠ 0} :=
  isProperRiemannDomain_rootRiemannDomain differentiable_id (by norm_num)

/-- Positive witness: `ExpRiemannDomain id` is an unbranched Riemann domain over `ℂ \ {0}`. -/
theorem isRiemannDomain_expRiemannDomain_id :
    let _ : ChartedSpace ℂ (ExpRiemannDomain (id : ℂ → ℂ)) :=
      ExpRiemannDomain.chartedSpace differentiable_id
    IsRiemannDomain (ExpRiemannDomain.proj (h := (id : ℂ → ℂ))) {z : ℂ | z ≠ 0} :=
  isRiemannDomain_expRiemannDomain differentiable_id

/-- Negative witness: `ExpRiemannDomain id` is not a proper Riemann domain over `ℂ \ {0}`. -/
theorem not_isProperRiemannDomain_expRiemannDomain_id :
    let _ : ChartedSpace ℂ (ExpRiemannDomain (id : ℂ → ℂ)) :=
      ExpRiemannDomain.chartedSpace differentiable_id
    ¬ IsProperRiemannDomain (ExpRiemannDomain.proj (h := (id : ℂ → ℂ))) {z : ℂ | z ≠ 0} :=
  not_isProperRiemannDomain_expRiemannDomain differentiable_id ⟨1, one_ne_zero⟩

/-- Negative witness: the constant zero map `ℂ → ℂ` is not a Riemann domain over `Set.univ`. -/
theorem not_isRiemannDomain_const_zero :
    ¬ IsRiemannDomain (fun _ : ℂ ↦ (0 : ℂ)) (Set.univ : Set ℂ) := by
  intro h
  obtain ⟨_, h01⟩ := show (1 : ℂ) ∈ Set.range (fun _ : ℂ ↦ (0 : ℂ)) from h.range_eq.symm ▸ trivial
  exact zero_ne_one h01

end Witnesses

end Complex
