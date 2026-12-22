module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev Extension, Embeddings, Facet Trace Operators, and Zero-Trace Characterization

This module transports global $W^{1,p}$ extension, smooth-up-to-boundary density,
Rellich--Kondrachov compactness, Sobolev $L^{p^*}$ embeddings ($1 \le p < n$), and Morrey
$C^{0, 1 - n/p}$ embeddings ($n < p < \infty$) to bounded open convex polyhedra in arbitrary
nontrivial finite-dimensional real Hilbert spaces $F$, constructs the canonical polyhedral frontier
trace $T_{\partial\Omega} \colon W^{1,p}(\Omega) \to L^p(\partial\Omega, \mathcal{H}^{n-1})$ and
$i$-th facet trace operators $T_i \colon W^{1,p}(\Omega) \to L^p(\Gamma_i, \mathcal{H}^{n-1})$
($1 \le p < \infty$), proves classical boundary consistency, uniqueness, and Sobolev facet
integration by parts, and characterizes $W^{1,p}_0(\Omega)$ as the joint kernel
$\bigcap_{i \in I} \ker T_i$ of all facet traces.

## Main declarations

* `TauCeti.openPolyhedronOpens`: `openPolyhedron ν c` bundled as `TopologicalSpace.Opens F` for
  finite presentations.
* `TauCeti.W1p.exists_extensionL_openPolyhedron`,
  `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron`,
  `TauCeti.W1p.isCompactOperator_valueL_openPolyhedron`,
  `TauCeti.W1p.exists_sobolevEmbeddingL_openPolyhedron`,
  `TauCeti.W1p.exists_isCompactOperator_openPolyhedron`,
  `TauCeti.W1p.exists_morreyEmbeddingL_openPolyhedron`: global Sobolev extension, smooth-up-to-
  boundary density, Rellich--Kondrachov compactness, critical/subcritical Sobolev embeddings, and
  supercritical Morrey Hölder embeddings on bounded open convex polyhedra.
* `TauCeti.W1p.polyhedronFrontierTrace`, `TauCeti.W1p.polyhedronFrontierTrace_zero`,
  `TauCeti.W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn`,
  `TauCeti.W1p.eq_polyhedronFrontierTrace`,
  `TauCeti.W1p.polyhedronFacetTrace`, `TauCeti.W1p.polyhedronFacetTrace_def`,
  `TauCeti.W1p.polyhedronFacetTrace_apply`, `TauCeti.W1p.polyhedronFacetTrace_zero`,
  `TauCeti.W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace`,
  `TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn`,
  `TauCeti.W1p.eq_polyhedronFacetTrace`: frontier and facet trace operators on bounded open convex
  polyhedra, continuous-on-closure boundary consistency, and uniqueness.
* `TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient`: first-order
  Sobolev facet integration by parts in $W^{1,p}(\Omega)$ against facet traces.
* `TauCeti.W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero`,
  `TauCeti.W1p.iInf_ker_polyhedronFacetTrace`: characterization of $W^{1,p}_0(\Omega)$ via
  simultaneous vanishing of all facet traces.
* `TauCeti.W1p.polyhedronFacetTrace_const_one_unitCube`,
  `TauCeti.W1p.exists_polyhedronFacetTrace_ne_zero_and_notMem_w1p0Submodule_unitCube`: concrete
  unit-cube non-vacuity witnesses.

## References

* Sundar Ganesh, Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk
  using the multi-level Monte Carlo method*, arXiv:2210.03485 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TestFunction
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

section OpenPolyhedronOpens

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Finite ι]

/-- `TauCeti.openPolyhedron ν c` bundled as an element of `TopologicalSpace.Opens F`. -/
abbrev openPolyhedronOpens (ν : ι → F) (c : ι → ℝ) : Opens F :=
  ⟨openPolyhedron ν c, isOpen_openPolyhedron ν c⟩

/-- Coercion of `TauCeti.openPolyhedronOpens` to `Set F`. -/
@[grind =]
theorem coe_openPolyhedronOpens (ν : ι → F) (c : ι → ℝ) :
    (openPolyhedronOpens ν c : Set F) = openPolyhedron ν c :=
  rfl

/-- Membership in `TauCeti.openPolyhedronOpens`. -/
@[grind =]
theorem mem_openPolyhedronOpens_iff {ν : ι → F} {c : ι → ℝ} {x : F} :
    x ∈ openPolyhedronOpens ν c ↔ ∀ i, ⟪x, ν i⟫ < c i :=
  Iff.rfl

end OpenPolyhedronOpens

/-! ### Rigid model-space identification for nontrivial finite-dimensional Hilbert spaces -/

section ModelBridge

/-- Chosen unit vector in a nontrivial real inner product space `F`, used internally to split
`F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` while keeping all public signatures coordinate-free. -/
private def modelUnitVector (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] : F :=
  let v₀ := (exists_ne (0 : F)).choose
  ‖v₀‖⁻¹ • v₀

private lemma norm_modelUnitVector (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] : ‖modelUnitVector F‖ = 1 := by
  dsimp only [modelUnitVector]
  set v₀ := (exists_ne (0 : F)).choose
  have hv₀ : v₀ ≠ 0 := (exists_ne (0 : F)).choose_spec
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v₀)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]

private abbrev ModelTangential (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] : Type _ :=
  (ℝ ∙ modelUnitVector F)ᗮ

private lemma finrank_modelTangential (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] :
    finrank ℝ (ModelTangential F) = finrank ℝ F - 1 := by
  have hu₀ : modelUnitVector F ≠ 0 := norm_ne_zero_iff.1 ((norm_modelUnitVector F) ▸ one_ne_zero)
  have : Fact (finrank ℝ F = finrank ℝ F - 1 + 1) := ⟨(Nat.sub_add_cancel finrank_pos).symm⟩
  exact Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ F - 1) hu₀

/-- Canonical linear isometry `F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ModelTangential F)`. -/
private def modelAffineIsometry (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] :
    F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ModelTangential F) :=
  ((ℝ ∙ modelUnitVector F).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton (modelUnitVector F) (norm_modelUnitVector F)).symm
      (LinearIsometryEquiv.refl ℝ (ModelTangential F)))).toAffineIsometryEquiv

private lemma finrank_withLp_modelTangential (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Nontrivial F] :
    finrank ℝ (WithLp 2 (ℝ × ModelTangential F)) = finrank ℝ F :=
  (modelAffineIsometry F).linearIsometryEquiv.symm.finrank_eq

/-- Image of an open set `U : Opens F` under `modelAffineIsometry F` as an `Opens`. -/
private abbrev modelImageOpens {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] (U : Opens F) :
    Opens (WithLp 2 (ℝ × ModelTangential F)) :=
  ⟨modelAffineIsometry F '' (U : Set F),
    (modelAffineIsometry F).toHomeomorph.isOpenMap _ U.isOpen⟩

private lemma coe_modelImageOpens_eq_preimage {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Nontrivial F] (U : Opens F) :
    (modelImageOpens U : Set (WithLp 2 (ℝ × ModelTangential F))) =
      (modelAffineIsometry F).symm ⁻¹' (U : Set F) := by
  ext z
  change z ∈ modelAffineIsometry F '' (U : Set F) ↔ (modelAffineIsometry F).symm z ∈ U
  exact ⟨fun ⟨x, hx, he⟩ => by simpa [← he] using hx,
    fun hz => ⟨(modelAffineIsometry F).symm z, hz, (modelAffineIsometry F).apply_symm_apply z⟩⟩

private lemma preimage_modelImageOpens {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Nontrivial F] (U : Opens F) :
    (U : Set F) = modelAffineIsometry F ⁻¹' (modelImageOpens U : Set _) := by
  ext x
  change x ∈ (U : Set F) ↔ modelAffineIsometry F x ∈ modelAffineIsometry F '' (U : Set F)
  exact ((modelAffineIsometry F).injective.mem_set_image).symm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-! ### Sobolev extension, density, compactness, and embeddings on bounded open polyhedra -/

section PolyhedronSobolev

variable {ι : Type*} [Finite ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Global `W^{1,p}` extension from a bounded open convex polyhedron.** For every `1 ≤ p ≤ ∞`,
there exists a continuous linear extension operator `ℰ : W^{1,p}(Ω) →L[ℝ] W^{1,p}(F)` satisfying
`(W1p.restrictL le_top).comp ℰ = id`. -/
theorem W1p.exists_extensionL_openPolyhedron {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    ∃ T : W1p volume (openPolyhedronOpens ν c) p →L[ℝ] W1p volume (⊤ : Opens F) p,
      (W1p.restrictL le_top).comp T =
        ContinuousLinearMap.id ℝ (W1p volume (openPolyhedronOpens ν c) p) := by
  let Ω := openPolyhedronOpens ν c
  let e := modelAffineIsometry F
  obtain ⟨L, hLip⟩ := (convex_openPolyhedron ν c).exists_isLipschitzDomainWith_image_of_isBounded
    (isOpen_openPolyhedron ν c) hbdd e
  have hb_img : IsBounded (modelImageOpens Ω : Set (WithLp 2 (ℝ × ModelTangential F))) :=
    e.lipschitzWith.isBounded_image hbdd
  obtain ⟨T₀, hT₀⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hLip hb_img
  have htop_pre : ((⊤ : Opens F) : Set F) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × ModelTangential F))) : Set _) := by simp
  let pullTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × ModelTangential F))) p →L[ℝ]
      W1p volume (⊤ : Opens F) p := W1p.compAffineIsometryEquivL e htop_pre
  let pushΩ : W1p volume Ω p →L[ℝ] W1p volume (modelImageOpens Ω) p :=
    W1p.compAffineIsometryEquivL e.symm (coe_modelImageOpens_eq_preimage Ω)
  refine ⟨pullTop.comp (T₀.comp pushΩ), ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply W1p.ext_value
  apply Lp.ext
  have hT₀u : W1p.restrictL (le_top : modelImageOpens Ω ≤ ⊤) (T₀ (pushΩ u)) = pushΩ u :=
    congrArg (fun S : W1p volume (modelImageOpens Ω) p →L[ℝ] W1p volume (modelImageOpens Ω) p =>
      S (pushΩ u)) hT₀.1
  have hval_pull := W1p.value_compAffineIsometryEquivL_ae e htop_pre (T₀ (pushΩ u))
  have hval_res_top := W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (pullTop (T₀ (pushΩ u)))
  have hval_res_model := W1p.value_restrictL_ae (le_top : modelImageOpens Ω ≤ ⊤) (T₀ (pushΩ u))
  have hval_push := W1p.value_compAffineIsometryEquivL_ae e.symm
    (coe_modelImageOpens_eq_preimage Ω) u
  have hpull_Ω : (∀ᵐ x ∂volume.restrict (openPolyhedron ν c),
      W1p.value (pullTop (T₀ (pushΩ u))) x = W1p.value (T₀ (pushΩ u)) (e x)) :=
    ae_restrict_of_ae_restrict_of_subset (subset_univ _) hval_pull
  have hpush_pull : (∀ᵐ x ∂volume.restrict (openPolyhedron ν c),
      W1p.value (T₀ (pushΩ u)) (e x) = W1p.value u x) := by
    have hae_model : ∀ᵐ z ∂volume.restrict (modelImageOpens Ω : Set _),
        W1p.value (T₀ (pushΩ u)) z = W1p.value u (e.symm z) := by
      filter_upwards [hval_res_model, hT₀u ▸ hval_push] with z hz1 hz2
      exact hz1.symm.trans hz2
    have hmp : MeasurePreserving e (volume.restrict (openPolyhedron ν c))
        (volume.restrict (modelImageOpens Ω : Set _)) := by
      have hres := e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
        (modelImageOpens Ω : Set _)
      rwa [← preimage_modelImageOpens Ω] at hres
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_model] with x hx
    simpa [e] using hx
  filter_upwards [hval_res_top, hpull_Ω, hpush_pull] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3)

/-- **Density of smooth functions up to the boundary on bounded open convex polyhedra.** For
`1 ≤ p < ∞`, restrictions to `openPolyhedronOpens ν c` of test functions in `𝓓(⊤, ℝ)` are dense
in `W^{1,p}(openPolyhedronOpens ν c)`. -/
theorem W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (hp : p ≠ (∞ : ℝ≥0∞))
    {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c)) :
    DenseRange fun φ : 𝓓((⊤ : Opens F), ℝ) =>
      W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_openPolyhedron (p := p) hbdd
  have hsurj : Function.Surjective
      (W1p.restrictL (p := p) (mu := volume) (le_top : openPolyhedronOpens ν c ≤ ⊤)) :=
    fun u => ⟨T u, by rw [← ContinuousLinearMap.comp_apply, hT, ContinuousLinearMap.id_apply]⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top hp)
    (W1p.restrictL le_top).continuous

/-- **Rellich--Kondrachov compactness on bounded open convex polyhedra.** For every `1 ≤ p ≤ ∞`,
the value inclusion `W^{1,p}(Ω) →L[ℝ] L^p(Ω)` is a compact linear operator. -/
theorem W1p.isCompactOperator_valueL_openPolyhedron {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := openPolyhedronOpens ν c) (p := p)) := by
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_openPolyhedron (p := p) hbdd
  have hK : IsCompactOperator
      ((W1p.value (mu := volume) (Omega := openPolyhedronOpens ν c) (p := p)).comp
        (W1p.restrictL le_top)) :=
    W1p.isCompactOperator_value_restrictL hbdd.isCompact_closure (subset_univ _)
  have heq : W1p.value (mu := volume) (Omega := openPolyhedronOpens ν c) (p := p) =
      ((W1p.value (mu := volume) (Omega := openPolyhedronOpens ν c) (p := p)).comp
        (W1p.restrictL le_top)).comp T := by
    rw [ContinuousLinearMap.comp_assoc, hT, ContinuousLinearMap.comp_id]
  rw [heq]
  exact hK.comp_clm T

/-- **Critical Sobolev embedding on bounded open convex polyhedra.** When `1 ≤ p < n` and
`pstar⁻¹ + (finrank ℝ F)⁻¹ = p⁻¹` with `pstar ≠ ∞`, `W^{1,p}(Ω)` embeds continuously into
`L^{pstar}(Ω)`. -/
theorem W1p.exists_sobolevEmbeddingL_openPolyhedron {pstar : ℝ≥0∞} [Fact (1 ≤ pstar)]
    (hpstar : pstar ≠ (∞ : ℝ≥0∞))
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    ∃ S : W1p volume (openPolyhedronOpens ν c) p →L[ℝ]
        Lp ℝ pstar (volume.restrict (openPolyhedron ν c)),
      ∀ u, S u =ᵐ[volume.restrict (openPolyhedron ν c)] W1p.value u := by
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_openPolyhedron (p := p) hbdd
  have hle : volume.restrict (openPolyhedron ν c) ≤
      (1 : ℝ≥0∞) • volume.restrict ((⊤ : Opens F) : Set F) := by
    rw [one_smul]
    exact Measure.restrict_mono_set volume (subset_univ _)
  refine ⟨(Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle).comp
    ((W1p.sobolevEmbeddingTopL hpstar hexp).comp T), fun u => ?_⟩
  have hu : W1p.restrictL le_top (T u) = u := by
    rw [← ContinuousLinearMap.comp_apply, hT, ContinuousLinearMap.id_apply]
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
      (W1p.sobolevEmbeddingTopL hpstar hexp (T u)),
    ae_restrict_of_ae_restrict_of_subset (subset_univ _)
      (W1p.coeFn_sobolevEmbeddingTopL hpstar hexp (T u)),
    W1p.value_restrictL_ae (le_top : openPolyhedronOpens ν c ≤ ⊤) (T u)] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, ← h3, hu]

/-- **Subcritical Rellich--Kondrachov compactness on bounded open convex polyhedra.** Whenever
`1 ≤ q < ∞` satisfies `p⁻¹ < q⁻¹ + (finrank ℝ F)⁻¹`, `W^{1,p}(Ω)` embeds compactly into
`L^q(Ω)`. -/
theorem W1p.exists_isCompactOperator_openPolyhedron {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hpq : p⁻¹ < q⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    ∃ S : W1p volume (openPolyhedronOpens ν c) p →L[ℝ]
        Lp ℝ q (volume.restrict (openPolyhedron ν c)),
      IsCompactOperator S ∧
        ∀ u, S u =ᵐ[volume.restrict (openPolyhedron ν c)] W1p.value u := by
  let Ω := openPolyhedronOpens ν c
  let e := modelAffineIsometry F
  obtain ⟨L, hLip⟩ := (convex_openPolyhedron ν c).exists_isLipschitzDomainWith_image_of_isBounded
    (isOpen_openPolyhedron ν c) hbdd e
  have hLip' : (Ω : Set F).IsLipschitzDomain (ModelTangential F) :=
    (Set.isLipschitzDomain_image_iff e).mp hLip.isLipschitzDomain
  exact W1p.exists_isCompactOperator_of_isLipschitzDomain hq hpq hLip' hbdd

/-- **Supercritical Morrey embedding on bounded open convex polyhedra.** When
`finrank ℝ F < q < ∞`, every `u ∈ W^{1,q}(Ω)` admits a unique representative in
`HolderSpace (1 - finrank ℝ F / q) (closure Ω) ℝ` depending continuously and linearly on `u`. -/
theorem W1p.exists_morreyEmbeddingL_openPolyhedron {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : (finrank ℝ F : ℝ≥0) < q) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    ∃ M : W1p volume (openPolyhedronOpens ν c) q →L[ℝ]
        HolderSpace (1 - (finrank ℝ F : ℝ≥0) / q) (closure (openPolyhedron ν c)) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ openPolyhedron ν c,
        M u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨X, hX⟩ := W1p.exists_extensionL_openPolyhedron (p := q) hbdd
  refine ⟨(HolderSpace.compLipschitzL Subtype.val (LipschitzWith.subtypeVal _)).comp
    ((W1p.morreyEmbedding hq).comp X), fun u => ?_⟩
  have hu : W1p.restrictL le_top (X u) = u := by
    rw [← ContinuousLinearMap.comp_apply, hX, ContinuousLinearMap.id_apply]
  have h₁ := (ae_restrict_iff' (isOpen_openPolyhedron ν c).measurableSet).1
    (hu ▸ W1p.value_restrictL_ae le_top (X u))
  filter_upwards [h₁, W1p.value_ae_eq_morreyEmbedding (mu := volume) hq (X u)] with x hx₁ hx₂ hx
  simp only [ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply]
  exact hx₂.symm.trans (hx₁ hx).symm

end PolyhedronSobolev

/-! ### Global frontier trace, facet trace operators, and zero-trace equivalence -/

section FacetTraces

variable {ι : Type*} [Finite ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Measure-preserving identification of `μHE[finrank ℝ F - 1]` on `frontier (openPolyhedron ν c)`
with `μHE[finrank ℝ (ModelTangential F)]` on `frontier (modelImageOpens (openPolyhedronOpens ν c))`
along `modelAffineIsometry F`. -/
private lemma measurePreserving_modelAffineIsometry_frontier (ν : ι → F) (c : ι → ℝ) :
    MeasurePreserving (modelAffineIsometry F)
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c)))
      ((μHE[finrank ℝ (ModelTangential F)] :
          Measure (WithLp 2 (ℝ × ModelTangential F))).restrict
        (frontier (modelImageOpens (openPolyhedronOpens ν c) : Set _))) := by
  set e := modelAffineIsometry F
  have hmp_global : MeasurePreserving e
      (μHE[finrank ℝ F - 1] : Measure F)
      (μHE[finrank ℝ (ModelTangential F)] : Measure (WithLp 2 (ℝ × ModelTangential F))) := by
    rw [finrank_modelTangential F]
    exact e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ F - 1)
  have hfr_pre : e ⁻¹' frontier (modelImageOpens (openPolyhedronOpens ν c) : Set _) =
      frontier (openPolyhedron ν c) := by
    change e ⁻¹' frontier (e '' openPolyhedron ν c) = frontier (openPolyhedron ν c)
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier, e.coe_toHomeomorph,
      e.injective.preimage_image]
  have hres := hmp_global.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
    (frontier (modelImageOpens (openPolyhedronOpens ν c) : Set _))
  rwa [hfr_pre] at hres

/-- **Polyhedral frontier trace operator** `T_{∂Ω} : W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, μHE[n - 1])` on a
bounded open convex polyhedron (`1 ≤ p < ∞`), independent of model-space coordinates by
`TauCeti.W1p.eq_polyhedronFrontierTrace`. -/
def W1p.polyhedronFrontierTrace (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    W1p volume (openPolyhedronOpens ν c) p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))) :=
  let Ω := openPolyhedronOpens ν c
  let e := modelAffineIsometry F
  let hex := (convex_openPolyhedron ν c).exists_isLipschitzDomainWith_image_of_isBounded
    (isOpen_openPolyhedron ν c) hbdd e
  let hLip : (modelImageOpens Ω : Set (WithLp 2 (ℝ × ModelTangential F))).IsLipschitzDomainWith
      hex.choose := hex.choose_spec
  let hb_img : IsBounded (modelImageOpens Ω : Set (WithLp 2 (ℝ × ModelTangential F))) :=
    e.lipschitzWith.isBounded_image hbdd
  ((Lp.compMeasurePreservingₗᵢ ℝ e
      (measurePreserving_modelAffineIsometry_frontier ν c)).toContinuousLinearMap).comp <|
    (W1p.frontierTrace hp hLip hb_img).comp <|
      W1p.compAffineIsometryEquivL e.symm (coe_modelImageOpens_eq_preimage Ω)

/-- Linearity at zero for `TauCeti.W1p.polyhedronFrontierTrace`. -/
theorem W1p.polyhedronFrontierTrace_zero (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    W1p.polyhedronFrontierTrace hp hbdd 0 = 0 :=
  map_zero (W1p.polyhedronFrontierTrace hp hbdd)

/-- **Classical boundary consistency of `polyhedronFrontierTrace`.** Whenever `u ∈ W^{1,p}(Ω)`
agrees almost everywhere on `Ω` with a function `f` continuous on `closure Ω`,
`polyhedronFrontierTrace hp hbdd u = f` `μHE[finrank ℝ F - 1]`-almost everywhere on `frontier Ω`. -/
theorem W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn (hp : p ≠ (∞ : ℝ≥0∞))
    {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {u : W1p volume (openPolyhedronOpens ν c) p} {f : F → ℝ}
    (hf : ContinuousOn f (closure (openPolyhedron ν c)))
    (hu : W1p.value u =ᵐ[volume.restrict (openPolyhedron ν c)] f) :
    W1p.polyhedronFrontierTrace hp hbdd u =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))] f := by
  let Ω := openPolyhedronOpens ν c
  let e := modelAffineIsometry F
  let hex := (convex_openPolyhedron ν c).exists_isLipschitzDomainWith_image_of_isBounded
    (isOpen_openPolyhedron ν c) hbdd e
  let hLip : (modelImageOpens Ω : Set (WithLp 2 (ℝ × ModelTangential F))).IsLipschitzDomainWith
      hex.choose := hex.choose_spec
  let hb_img : IsBounded (modelImageOpens Ω : Set (WithLp 2 (ℝ × ModelTangential F))) :=
    e.lipschitzWith.isBounded_image hbdd
  let pushu := W1p.compAffineIsometryEquivL e.symm (coe_modelImageOpens_eq_preimage Ω) u
  have hf_img : ContinuousOn (f ∘ e.symm) (closure (modelImageOpens Ω : Set _)) := by
    have hcl : closure (modelImageOpens Ω : Set _) = e '' closure (openPolyhedron ν c) := by
      change closure (e '' openPolyhedron ν c) = _
      rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_closure, e.coe_toHomeomorph]
    rw [hcl]
    refine hf.comp e.symm.continuous.continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [e] using hx
  have hu_img : W1p.value pushu =ᵐ[volume.restrict (modelImageOpens Ω : Set _)] f ∘ e.symm := by
    have hmp_inv : MeasurePreserving e.symm (volume.restrict (modelImageOpens Ω : Set _))
        (volume.restrict (openPolyhedron ν c)) := by
      have hres := e.symm.measurePreserving.restrict_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding (Ω : Set F)
      rwa [← coe_modelImageOpens_eq_preimage Ω] at hres
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm
        (coe_modelImageOpens_eq_preimage Ω) u,
      hmp_inv.quasiMeasurePreserving.ae hu] with z hz1 hz2
    exact hz1.trans hz2
  have htr_model := W1p.frontierTrace_ae_eq_of_continuousOn hp hLip hb_img hf_img hu_img
  have hmp_fr := measurePreserving_modelAffineIsometry_frontier ν c
  filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.frontierTrace hp hLip hb_img pushu) hmp_fr,
    hmp_fr.quasiMeasurePreserving.ae htr_model] with x hx1 hx2
  rw [W1p.polyhedronFrontierTrace, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply]
  exact hx1.trans (by simpa [Function.comp_apply, e] using hx2)

/-- **Uniqueness of `polyhedronFrontierTrace`.** Any continuous linear map
`S : W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, μHE[n - 1])` sending every restricted test function `φ|_Ω` to `φ`
almost everywhere on `∂Ω` equals `polyhedronFrontierTrace`. -/
theorem W1p.eq_polyhedronFrontierTrace (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c))
    (S : W1p volume (openPolyhedronOpens ν c) p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))))
    (hS : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      S (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ p φ)) =ᵐ[
        (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))]
        (φ : F → ℝ)) :
    S = W1p.polyhedronFrontierTrace hp hbdd := by
  have hd := W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := p) hp hbdd
  refine ContinuousLinearMap.ext fun u => ?_
  refine DenseRange.induction_on hd u
    (isClosed_eq S.continuous (W1p.polyhedronFrontierTrace hp hbdd).continuous) fun φ => ?_
  apply Lp.ext
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : openPolyhedronOpens ν c ≤ ⊤) φ
  exact (hS φ).trans
    (W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn hp hbdd φ.continuous.continuousOn
      hval).symm

/-- **The `i`-th facet trace operator** `T_i : W^{1,p}(Ω) →L[ℝ] L^p(Γ_i, μHE[n - 1])` on a bounded
open convex polyhedron (`1 ≤ p < ∞`), obtained by restricting `polyhedronFrontierTrace` from
`frontier Ω` to the Borel subset `polyhedronFacet ν c i ⊆ frontier Ω`. -/
@[expose]
def W1p.polyhedronFacetTrace (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι) :
    W1p volume (openPolyhedronOpens ν c) p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
      rw [one_smul]
      exact Measure.restrict_mono inter_subset_left le_rfl)).comp
    (W1p.polyhedronFrontierTrace hp hbdd)

/-- Explicit definition of `TauCeti.W1p.polyhedronFacetTrace`. -/
theorem W1p.polyhedronFacetTrace_def (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι) :
    W1p.polyhedronFacetTrace hp hbdd i =
      (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
          rw [one_smul]
          exact Measure.restrict_mono inter_subset_left le_rfl)).comp
        (W1p.polyhedronFrontierTrace hp hbdd) :=
  rfl

/-- Pointwise evaluation of `TauCeti.W1p.polyhedronFacetTrace`. -/
theorem W1p.polyhedronFacetTrace_apply (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    (u : W1p volume (openPolyhedronOpens ν c) p) :
    W1p.polyhedronFacetTrace hp hbdd i u =
      (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
          rw [one_smul]
          exact Measure.restrict_mono inter_subset_left le_rfl))
        (W1p.polyhedronFrontierTrace hp hbdd u) :=
  rfl

/-- Linearity at zero for `TauCeti.W1p.polyhedronFacetTrace`. -/
theorem W1p.polyhedronFacetTrace_zero (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι) :
    W1p.polyhedronFacetTrace hp hbdd i 0 = 0 :=
  map_zero (W1p.polyhedronFacetTrace hp hbdd i)

/-- Almost everywhere on `polyhedronFacet ν c i`, `polyhedronFacetTrace` agrees with
`polyhedronFrontierTrace`. -/
theorem W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    (u : W1p volume (openPolyhedronOpens ν c) p) :
    W1p.polyhedronFacetTrace hp hbdd i u =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)]
      W1p.polyhedronFrontierTrace hp hbdd u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ (W1p.polyhedronFrontierTrace hp hbdd u)

/-- **Classical boundary consistency of `polyhedronFacetTrace`.** Whenever `u ∈ W^{1,p}(Ω)` agrees
almost everywhere on `Ω` with `f ∈ C⁰(closure Ω)`, `polyhedronFacetTrace hp hbdd i u = f`
`μHE[finrank ℝ F - 1]`-almost everywhere on `polyhedronFacet ν c i`. -/
theorem W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (hp : p ≠ (∞ : ℝ≥0∞))
    {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    {u : W1p volume (openPolyhedronOpens ν c) p} {f : F → ℝ}
    (hf : ContinuousOn f (closure (openPolyhedron ν c)))
    (hu : W1p.value u =ᵐ[volume.restrict (openPolyhedron ν c)] f) :
    W1p.polyhedronFacetTrace hp hbdd i u =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)] f :=
  (W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace hp hbdd i u).trans <|
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn hp hbdd hf hu)

/-- **Uniqueness of `polyhedronFacetTrace`.** For each `i`, `polyhedronFacetTrace hp hbdd i` is the
unique continuous linear operator `W^{1,p}(Ω) →L[ℝ] L^p(Γ_i, μHE[n - 1])` sending every restricted
test function `φ|_Ω` to `φ` almost everywhere on `Γ_i`. -/
theorem W1p.eq_polyhedronFacetTrace (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    (S : W1p volume (openPolyhedronOpens ν c) p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)))
    (hS : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      S (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ p φ)) =ᵐ[
        (μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)]
        (φ : F → ℝ)) :
    S = W1p.polyhedronFacetTrace hp hbdd i := by
  have hd := W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := p) hp hbdd
  refine ContinuousLinearMap.ext fun u => ?_
  refine DenseRange.induction_on hd u
    (isClosed_eq S.continuous (W1p.polyhedronFacetTrace hp hbdd i).continuous) fun φ => ?_
  apply Lp.ext
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : openPolyhedronOpens ν c ≤ ⊤) φ
  exact (hS φ).trans
    (W1p.polyhedronFacetTrace_ae_eq_of_continuousOn hp hbdd i φ.continuous.continuousOn
      hval).symm

/-! ### Sobolev facet integration by parts -/

/-- **Sobolev facet integration by parts on bounded open convex polyhedra.** Let `(ν, c)` have
pairwise distinct unit outer normals (`ν i ≠ ν j` for `i ≠ j`) cutting out a bounded open convex
polyhedron `Ω = openPolyhedron ν c`, and let `1 ≤ p < ∞`. For every `u ∈ W^{1,p}(Ω)`, every
`χ ∈ C¹(F; ℝ)`, and every direction `v ∈ F`,
`∫_Ω (Dχ(x)(v) u(x) + χ(x) ⟪v, ∇u(x)⟫) = ∑ i, ⟪v, ν i⟫ ∫_{Γ_i} χ(x) (T_i u)(x) dμHE[n - 1]`. -/
theorem W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    {κ : Type*} [Fintype κ] (hp : p ≠ (∞ : ℝ≥0∞)) {ν : κ → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j => ν i ≠ ν j) {c : κ → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (u : W1p volume (openPolyhedronOpens ν c) p)
    {χ : F → ℝ} (hχ : ContDiff ℝ 1 χ) (v : F) :
    ∫ x in openPolyhedron ν c,
        (fderiv ℝ χ x v * W1p.value u x + χ x * ⟪v, W1p.gradient u x⟫) =
      ∑ i : κ, ⟪v, ν i⟫ *
        ∫ x in polyhedronFacet ν c i,
          χ x * W1p.polyhedronFacetTrace hp hbdd i u x ∂μHE[finrank ℝ F - 1] := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let Ω := openPolyhedronOpens ν c
  -- Step 1: Continuity of bulk functional in `w ∈ W1p volume Ω p` via `lpPairing`
  have hK : IsCompact (closure (openPolyhedron ν c)) := hbdd.isCompact_closure
  have hfin_Ω : IsFiniteMeasure (volume.restrict (openPolyhedron ν c)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top⟩
  obtain ⟨M_d, hMd⟩ := hK.exists_bound_of_continuousOn
    (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
  obtain ⟨M_c, hMc⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hD : MemLp (fun x => fderiv ℝ χ x v) p.conjExponent
      (volume.restrict (openPolyhedron ν c)) :=
    MemLp.of_bound
      (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable) M_d
      ((ae_restrict_iff' (isOpen_openPolyhedron ν c).measurableSet).2
        (Eventually.of_forall fun x hx => hMd x (subset_closure hx)))
  have hG : MemLp (fun x => χ x • v) p.conjExponent
      (volume.restrict (openPolyhedron ν c)) :=
    MemLp.of_bound (hχ.continuous.smul continuous_const).aestronglyMeasurable (M_c * ‖v‖)
      ((ae_restrict_iff' (isOpen_openPolyhedron ν c).measurableSet).2
        (Eventually.of_forall fun x hx => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hMc x (subset_closure hx)) (norm_nonneg v)))
  let D_pair := (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p.conjExponent p (hD.toLp _)
  let G_pair := (innerSL ℝ).lpPairing _ p.conjExponent p (hG.toLp _)
  have hbulk_eq : ∀ w : W1p volume Ω p,
      ∫ x in openPolyhedron ν c,
          (fderiv ℝ χ x v * W1p.value w x + χ x * ⟪v, W1p.gradient w x⟫) =
        D_pair (W1p.value w) + G_pair (W1p.gradient w) := by
    intro w
    rw [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lpPairing_eq_integral]
    rw [← integral_add
      (memLp_one_iff_integrable.1 <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
        (Lp.memLp (hD.toLp _)) (Lp.memLp (W1p.value w)))
      (memLp_one_iff_integrable.1 <| (innerSL ℝ).memLp_of_bilin 1
        (Lp.memLp (hG.toLp _)) (Lp.memLp (W1p.gradient w)))]
    refine integral_congr_ae ?_
    filter_upwards [hD.coeFn_toLp, hG.coeFn_toLp] with x hx1 hx2
    rw [ContinuousLinearMap.mul_apply', hx1, hx2, innerSL_apply_apply, real_inner_smul_left]
  have hbulk_cont : Continuous fun w : W1p volume Ω p =>
      ∫ x in openPolyhedron ν c,
        (fderiv ℝ χ x v * W1p.value w x + χ x * ⟪v, W1p.gradient w x⟫) := by
    simp_rw [hbulk_eq]
    refine Continuous.add ?_ ?_
    · exact D_pair.continuous.comp (W1p.value (mu := volume) (Omega := Ω) (p := p)).continuous
    · exact G_pair.continuous.comp (W1p.gradient (mu := volume) (Omega := Ω) (p := p)).continuous
  -- Step 2: Continuity of each facet boundary functional in `w ∈ W1p volume Ω p`
  have hfacet_cont : ∀ i : κ, Continuous fun w : W1p volume Ω p =>
      ⟪v, ν i⟫ * ∫ x in polyhedronFacet ν c i,
        χ x * W1p.polyhedronFacetTrace hp hbdd i w x ∂μHE[finrank ℝ F - 1] := by
    intro i
    have hfin_i : IsFiniteMeasure
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i⟩
    have hC_i : MemLp χ p.conjExponent
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)) :=
      MemLp.of_bound hχ.continuous.aestronglyMeasurable M_c
        ((ae_restrict_iff' (measurableSet_polyhedronFacet ν c i)).2
          (Eventually.of_forall fun x hx => hMc x (frontier_subset_closure hx.1)))
    let B_i := (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p.conjExponent p (hC_i.toLp _)
    have hBi_eq : ∀ w : W1p volume Ω p,
        ∫ x in polyhedronFacet ν c i,
            χ x * W1p.polyhedronFacetTrace hp hbdd i w x ∂μHE[finrank ℝ F - 1] =
          B_i (W1p.polyhedronFacetTrace hp hbdd i w) := by
      intro w
      simp only [B_i, ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hC_i.coeFn_toLp] with x hx
      simp [hx]
    simp_rw [hBi_eq]
    exact continuous_const.mul (B_i.comp (W1p.polyhedronFacetTrace hp hbdd i)).continuous
  have hrhs_cont : Continuous fun w : W1p volume Ω p =>
      ∑ i : κ, ⟪v, ν i⟫ * ∫ x in polyhedronFacet ν c i,
        χ x * W1p.polyhedronFacetTrace hp hbdd i w x ∂μHE[finrank ℝ F - 1] := by
    have hfin_cont : ∀ s : Finset κ, Continuous fun w : W1p volume Ω p =>
        ∑ i ∈ s, ⟪v, ν i⟫ * ∫ x in polyhedronFacet ν c i,
          χ x * W1p.polyhedronFacetTrace hp hbdd i w x ∂μHE[finrank ℝ F - 1] := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (hfacet_cont j).add ih
    exact hfin_cont Finset.univ
  -- Step 3: Check equality on the dense subspace of restricted test functions `φ : 𝓓(⊤, ℝ)`!
  have hd := W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := p) hp hbdd
  refine DenseRange.induction_on hd u (isClosed_eq hbulk_cont hrhs_cont) fun φ => ?_
  set wφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
  have hval_φ : W1p.value wφ =ᵐ[volume.restrict (openPolyhedron ν c)] (φ : F → ℝ) :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ
  have hgrad_φ : W1p.gradient wφ =ᵐ[volume.restrict (openPolyhedron ν c)] ∇ (φ : F → ℝ) := by
    refine (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ p φ)).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) p φ
  have hlhs_φ : ∫ x in openPolyhedron ν c,
        (fderiv ℝ χ x v * W1p.value wφ x + χ x * ⟪v, W1p.gradient wφ x⟫) =
      ∫ x in openPolyhedron ν c, fderiv ℝ (fun y => χ y * φ y) x v := by
    refine integral_congr_ae ?_
    filter_upwards [hval_φ, hgrad_φ] with x hx_v hx_g
    have hd_prod : HasFDerivAt (fun y => χ y * φ y)
        (χ x • fderiv ℝ (φ : F → ℝ) x + φ x • fderiv ℝ χ x) x :=
      (hχ.differentiable one_ne_zero x).hasFDerivAt.mul
        ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt
    have hd_φ_v : fderiv ℝ (φ : F → ℝ) x v = ⟪v, ∇ (φ : F → ℝ) x⟫ := by
      have hg := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasGradientAt
      rw [hg.hasFDerivAt.fderiv, toDual_apply_apply, real_inner_comm]
    rw [hx_v, hx_g, hd_prod.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hd_φ_v]
    ring
  have hgg := setIntegral_openPolyhedron_fderiv_apply hν hdist c hbdd
    (hχ.mul (φ.contDiff.of_le (by simp))) v
  rw [hlhs_φ, hgg]
  refine Finset.sum_congr rfl fun i _ => congrArg (⟪v, ν i⟫ * ·) ?_
  have htr_φ := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn hp hbdd i
    φ.continuous.continuousOn hval_φ
  refine integral_congr_ae ?_
  filter_upwards [htr_φ] with x hx
  rw [hx]

/-! ### Characterization of `W^{1,p}_0(Ω)` as the joint kernel of all facet traces -/

/-- An element `u ∈ W^{1,p}(Ω)` on a bounded open convex polyhedron belongs to `W^{1,p}_0(Ω)` if
and only if its global frontier trace `polyhedronFrontierTrace hp hbdd u` vanishes. -/
theorem W1p.mem_w1p0Submodule_openPolyhedron_iff_polyhedronFrontierTrace_eq_zero
    (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (u : W1p volume (openPolyhedronOpens ν c) p) :
    u ∈ w1p0Submodule volume (openPolyhedronOpens ν c) p ↔
      W1p.polyhedronFrontierTrace hp hbdd u = 0 := by
  let Ω := openPolyhedronOpens ν c
  let e := modelAffineIsometry F
  let hex := (convex_openPolyhedron ν c).exists_isLipschitzDomainWith_image_of_isBounded
    (isOpen_openPolyhedron ν c) hbdd e
  let hLip : (modelImageOpens Ω : Set (WithLp 2 (ℝ × ModelTangential F))).IsLipschitzDomainWith
      hex.choose := hex.choose_spec
  let hb_img : IsBounded (modelImageOpens Ω : Set (WithLp 2 (ℝ × ModelTangential F))) :=
    e.lipschitzWith.isBounded_image hbdd
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero hp hLip hb_img e
    (coe_modelImageOpens_eq_preimage Ω) u]
  let pullFr := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ e
    (measurePreserving_modelAffineIsometry_frontier ν c)
  have hdef : W1p.polyhedronFrontierTrace hp hbdd u =
      pullFr (W1p.frontierTrace hp hLip hb_img
        (W1p.compAffineIsometryEquivL e.symm (coe_modelImageOpens_eq_preimage Ω) u)) := rfl
  rw [hdef]
  exact ⟨fun h0 => by rw [h0, map_zero], fun h0 => pullFr.injective (h0.trans pullFr.map_zero.symm)⟩

/-- **Facet characterization of `W^{1,p}_0(Ω)` on bounded open convex polyhedra.** Without
requiring pairwise distinct normals, an element `u ∈ W^{1,p}(Ω)` belongs to `w1p0Submodule` if and
only if all of its facet traces `polyhedronFacetTrace hp hbdd i u` vanish. -/
theorem W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
    (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (u : W1p volume (openPolyhedronOpens ν c) p) :
    u ∈ w1p0Submodule volume (openPolyhedronOpens ν c) p ↔
      ∀ i, W1p.polyhedronFacetTrace hp hbdd i u = 0 := by
  rw [W1p.mem_w1p0Submodule_openPolyhedron_iff_polyhedronFrontierTrace_eq_zero hp hbdd u]
  refine ⟨fun h0 i => by
      rw [W1p.polyhedronFacetTrace_def, ContinuousLinearMap.comp_apply, h0, map_zero],
    fun hall => ?_⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  set T_fr := W1p.polyhedronFrontierTrace hp hbdd u
  have hae_each : ∀ i : ι, ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F),
      x ∈ polyhedronFacet ν c i → T_fr x = 0 := by
    intro i
    have hi0 : T_fr =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)] 0 :=
      (W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace hp hbdd i u).symm.trans
        (Lp.eq_zero_iff_ae_eq_zero.1 (hall i))
    exact (ae_restrict_iff' (measurableSet_polyhedronFacet ν c i)).1 hi0
  have : Countable ι := Finite.to_countable
  rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
  filter_upwards [ae_all_iff.2 hae_each] with x hx hx_fr
  obtain ⟨i, hxi⟩ := mem_iUnion.1
    ((frontier_openPolyhedron_eq_iUnion_polyhedronFacet ν c).subset hx_fr)
  exact hx i hxi

/-- Submodule formulation of the zero-trace equivalence on a bounded open convex polyhedron:
`⨅ i, ker (polyhedronFacetTrace hp hbdd i)` equals
`(w1p0Submodule volume (openPolyhedronOpens ν c) p).toSubmodule`. -/
@[simp↓]
theorem W1p.iInf_ker_polyhedronFacetTrace (hp : p ≠ (∞ : ℝ≥0∞))
    {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c)) :
    (⨅ i : ι, LinearMap.ker (W1p.polyhedronFacetTrace hp hbdd i).toLinearMap) =
      (w1p0Submodule volume (openPolyhedronOpens ν c) p).toSubmodule := by
  ext u
  rw [Submodule.mem_iInf, ClosedSubmodule.mem_toSubmodule_iff,
    W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero hp hbdd u]
  rfl

end FacetTraces

end ModelBridge

/-! ### Non-vacuity witness on the unit cube `(0, 1)^{n+1}` -/

section UnitCubeTraceWitness

/-- Concrete unit-cube witness: on `(0, 1)^{n + 1}`, there exists `u ∈ W^{1,p}((0, 1)^{n + 1})`
whose facet trace on every facet `i` equals `1` almost everywhere. -/
theorem W1p.polyhedronFacetTrace_const_one_unitCube (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) :
    let hbdd := (nonempty_and_isBounded_openPolyhedron_unitCube (n + 1)).2
    ∃ u : W1p volume
        (openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))) p,
      ∀ i : Fin (n + 1) ⊕ Fin (n + 1),
        W1p.polyhedronFacetTrace hp hbdd i u =ᵐ[
          (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
              Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (polyhedronFacet (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) i)]
          fun _ => (1 : ℝ) := by
  intro hbdd
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ :=
    hbdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ) :=
    ⟨χ, hχ, hχc, subset_univ _⟩
  let u := W1p.restrictL (le_top :
      openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ p φ)
  refine ⟨u, fun i => ?_⟩
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) ≤ ⊤) φ
  have htr := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn hp hbdd i
    φ.continuous.continuousOn hval
  filter_upwards [htr, ae_restrict_mem
    (measurableSet_polyhedronFacet (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) i)]
    with x hx_tr hx_mem
  have h1 : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = 1 :=
    (hχ1 x (frontier_subset_closure hx_mem.1)).self_of_nhds
  exact hx_tr.trans h1

/-- On the open unit cube `(0, 1)^{n+1}` (`n : ℕ`) and for `1 ≤ p < ∞`, a smooth cutoff equal to
`1` on `[0, 1]^{n+1}` defines an element `u ∈ W^{1,p}((0, 1)^{n+1})` whose facet trace on every
facet `i` equals `1` a.e. (hence is nonzero in `L^p(Γ_i, μHE[n])`) and which therefore does not
belong to `W^{1,p}_0((0, 1)^{n+1})`. -/
theorem W1p.exists_polyhedronFacetTrace_ne_zero_and_notMem_w1p0Submodule_unitCube
    (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) :
    ∃ u : W1p volume
        (openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))) p,
      (∀ i, W1p.polyhedronFacetTrace hp
        (nonempty_and_isBounded_openPolyhedron_unitCube (n + 1)).2 i u ≠ 0) ∧
      u ∉ w1p0Submodule volume
        (openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))) p := by
  have hbdd := (nonempty_and_isBounded_openPolyhedron_unitCube (n + 1)).2
  obtain ⟨u, hu⟩ := W1p.polyhedronFacetTrace_const_one_unitCube n hp
  have hne_zero : ∀ i, W1p.polyhedronFacetTrace hp hbdd i u ≠ 0 := by
    intro i h0
    have hae0 := Lp.eq_zero_iff_ae_eq_zero.1 h0
    have hae_false : ∀ᵐ _ ∂(μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (polyhedronFacet (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) i), False := by
      filter_upwards [hu i, hae0] with _ hx_1 hx_0
      exact one_ne_zero (hx_1.symm.trans hx_0)
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ, hdim,
      euclideanHausdorffMeasure_polyhedronFacet_unitCube i] at hae_false
    exact one_ne_zero hae_false
  refine ⟨u, hne_zero, fun hu0 => ?_⟩
  have hall := (W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
    hp hbdd u).1 hu0
  exact hne_zero (Sum.inl 0) (hall (Sum.inl 0))

end UnitCubeTraceWitness

end TauCeti

end
