module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusSurfaceModel

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Topology.Covering.Proper

/-!
# Global Developing-Map Uniformization for the Genus-$1$ Torus Stratum

This (under standard Lean axioms) companion module to
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusSurfaceModel` completes the construction
of the canonical surface moduli model on the genus-$1$ torus stratum quotient
`Dynamics.TorusStratum` and proves the positive witness `Dynamics.isAbelianStratum_torusStratum`:

1. **Pullback $1$-form & local primitives**:
   pulling back any translation structure $\tau$ on `GaussianTorus` with zero divisor along
   `Dynamics.torusProj` gives a continuous, nowhere vanishing, locally exact
   $\mathbb{Z}[i]$-periodic real-linear $1$-form on $\mathbb{C}$.
2. **Global developing map & uniformization**:
   integrating the pullback along coordinate axes yields a global primitive
   $F : \mathbb{C} \to \mathbb{C}$ which is a proper local $C^1$-diffeomorphism with
   $\mathbb{R}$-linearly independent periods $(w_0, w_1)$, descending to a marked
   $C^1$-diffeomorphism equivalence with `Dynamics.torusTranslationStructure`.
3. **Path lifting, local period charts, and `Dynamics.isAbelianStratum_torusStratum`**:
   continuous paths of translation structures yield continuous period paths lifting cleanly across
   the local homeomorphism `Dynamics.torusPeriodConeProj`, realizing all axioms of
   `Dynamics.IsAbelianStratum 1 (![0] : Fin 1 → ℕ) torusStratumArea` under standard Lean axioms.

## Main declarations

- `Dynamics.isAbelianStratum_torusStratum`.
-/

@[expose] public section

noncomputable section

open Filter IsManifold MeasureTheory Set Topology
open scoped Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

section DevelopingMapAndGlobalPrimitive

private abbrev TorusTS := TranslationStructure GaussianTorus (fun _ : Fin 1 ↦ torusProj 0) ![0]

private def pullbackForm (τ : TorusTS) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((τ.ω (torusProj z)).restrictScalars ℝ).comp
    (((@tangentSpaceCastModel ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) GaussianTorus _ τ.complexCharts
        (torusProj z)).symm.toContinuousLinearMap.restrictScalars ℝ).comp
      ((@tangentSpaceCastModel ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ τ.complexCharts
          (torusProj z)).toContinuousLinearMap.comp
        ((@mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _
            τ.complexCharts id (torusProj z)).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z).comp
            (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap))))

private lemma pullbackForm_apply (τ : TorusTS) (z w : ℂ) :
    pullbackForm τ z w = τ.complexCovector (torusProj z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w)) := rfl

private lemma pullbackForm_add_lattice (τ : TorusTS) (z : ℂ) {l : ℂ} (hl : l ∈ gaussianLattice) :
    pullbackForm τ (z + l) = pullbackForm τ z := by
  ext w
  rw [pullbackForm_apply, pullbackForm_apply]
  have hπ : torusProj (z + l) = torusProj z :=
    gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mpr (by simpa using hl)
  have haux : ∀ {x₁ x₂ : GaussianTorus} (hx : x₁ = x₂) (v₁ : TangentSpace 𝓘(ℝ, ℂ) x₁)
      (v₂ : TangentSpace 𝓘(ℝ, ℂ) x₂),
      tangentSpaceCastModel 𝓘(ℝ, ℂ) x₁ v₁ = tangentSpaceCastModel 𝓘(ℝ, ℂ) x₂ v₂ →
      τ.complexCovector x₁ v₁ = τ.complexCovector x₂ v₂ := by
    rintro x _ rfl v₁ v₂ hv
    exact congrArg (τ.complexCovector x) ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).injective hv)
  exact haux hπ _ _ (by
    rw [tangentSpaceCastModel_mfderiv_torusProj, tangentSpaceCastModel_mfderiv_torusProj])

private lemma contMDiffAt_chart_real {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] {c : OpenPartialHomeomorph M ℂ} (hc : c ∈ atlas ℂ M)
    {x : M} (hx : x ∈ c.source) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c x := by
  have hC : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 c x :=
    contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := (1 : WithTop ℕ∞)) (subset_maximalAtlas hc) hx
  rw [contMDiffAt_iff] at hC ⊢
  exact ⟨hC.1, ((hC.2.contDiffAt (by simp)).restrict_scalars ℝ).contDiffWithinAt⟩

private lemma contMDiffAt_chartSymm_real {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] {c : OpenPartialHomeomorph M ℂ} (hc : c ∈ atlas ℂ M)
    {u : ℂ} (hu : u ∈ c.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm u := by
  have hC : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 c.symm u :=
    contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := (1 : WithTop ℕ∞))
      (subset_maximalAtlas hc) hu
  rw [contMDiffAt_iff] at hC ⊢
  exact ⟨hC.1, ((hC.2.contDiffAt (by simp)).restrict_scalars ℝ).contDiffWithinAt⟩

private lemma oneForm_coeff_ne_zero_of_divisor_zero {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {ω : TauCeti.RiemannSurface.OneForm S} (hhol : ∀ x, ω.HolomorphicAt x) (hne : ∃ x, ω x ≠ 0)
    (hdiv : ω.divisor = 0) (x : S) :
    ω.coeff (chartAt ℂ x) (chartAt ℂ x x) ≠ 0 := by
  have hω_ne : ω ≠ 0 := fun h0 ↦ by obtain ⟨y, hy⟩ := hne; exact hy (by simp [h0])
  have hord_ne : ω.order x ≠ ⊤ :=
    (TauCeti.RiemannSurface.OneForm.order_eq_top_iff_eq_zero hhol x).not.mpr hω_ne
  have hord0 : ω.order x = 0 := by
    have hc := TauCeti.RiemannSurface.OneForm.coe_coeff_divisor
      (fun y ↦ (hhol y).meromorphicAt) hord_ne
    rw [hdiv] at hc; simpa using hc.symm
  have hana : AnalyticAt ℂ (ω.coeff (chartAt ℂ x)) (chartAt ℂ x x) := by
    simpa [TauCeti.RiemannSurface.OneForm.holomorphicAt_def] using hhol x
  have hmer : meromorphicOrderAt (ω.coeff (chartAt ℂ x)) (chartAt ℂ x x) = 0 := by
    simpa [TauCeti.RiemannSurface.OneForm.order_def] using hord0
  rw [hana.meromorphicOrderAt_eq] at hmer
  have ha0 : analyticOrderAt (ω.coeff (chartAt ℂ x)) (chartAt ℂ x x) = 0 := by
    cases h' : analyticOrderAt (ω.coeff (chartAt ℂ x)) (chartAt ℂ x x) with
    | top => simp [h'] at hmer
    | coe n =>
      rw [h'] at hmer
      have hn : n = 0 := by simpa using hmer
      simp [hn]
  exact ((analyticOrderAt_eq_zero (f := ω.coeff (chartAt ℂ x))).mp ha0).resolve_left
    (not_not_intro hana)

private lemma contMDiffAt_comp_charts {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] (cM : ChartedSpace ℂ M) (cN : ChartedSpace ℂ N) (cP : ChartedSpace ℂ P)
    {f : N → P} {g : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (g x)) (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g x) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (f ∘ g) x := hf.comp x hg

private lemma oneForm_eval_chart_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] (ω : TauCeti.RiemannSurface.OneForm S)
    {c : OpenPartialHomeomorph S ℂ} (hc : c ∈ atlas ℂ S) {g : ℂ → S} {z : ℂ}
    (hz : g z ∈ c.source) (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g z) (w : ℂ) :
    ω (g z) ((tangentSpaceCastModel 𝓘(ℂ) (g z)).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) (g z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z ((NormedSpace.fromTangentSpace z).symm w)))) =
      ω.coeff c (c (g z)) * fderiv ℝ (c ∘ g) z w := by
  have hc_max : c ∈ maximalAtlas 𝓘(ℂ) 1 S := subset_maximalAtlas hc
  have hω_eq : ω (g z) = ω.coeff c (c (g z)) • mvfderiv 𝓘(ℂ) c (g z) := by
    have h1 := ω.coeff_smul_mvfderiv hc_max (c.map_source hz)
    rw [c.left_inv hz] at h1; exact h1.symm
  have hcC_md : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 c (g z) :=
    contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := (1 : WithTop ℕ∞)) hc_max hz
  have hcR_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c (g z) := contMDiffAt_chart_real hc hz
  have hcC := hcC_md.mdifferentiableAt one_ne_zero
  have hcR := hcR_md.mdifferentiableAt one_ne_zero
  have hψ_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (c ∘ g) z := hcR_md.comp z hg
  let e := chartAt ℂ (g z)
  let v_real := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z ((NormedSpace.fromTangentSpace z).symm w)
  let u : ℂ := tangentSpaceCastModel 𝓘(ℝ, ℂ) (g z) v_real
  have hC_diff : DifferentiableAt ℂ (c ∘ e.symm) (e (g z)) := by
    rw [contMDiffAt_iff] at hcC_md
    exact (hcC_md.2.contDiffAt (by simp)).differentiableAt one_ne_zero
  have hC_eq_R : (fderiv ℂ (c ∘ e.symm) (e (g z))) u = (fderiv ℝ (c ∘ e.symm) (e (g z))) u := by
    rw [(hC_diff.hasFDerivAt.restrictScalars ℝ).fderiv]; rfl
  have hLHS : mvfderiv 𝓘(ℂ) c (g z) ((tangentSpaceCastModel 𝓘(ℂ) (g z)).symm u) =
      (fderiv ℂ (c ∘ e.symm) (e (g z))) u := by
    simp [mvfderiv, mfderiv, hcC, NormedSpace.fromTangentSpace, writtenInExtChartAt,
      Function.comp_def, e]
  have hRHS_c : NormedSpace.fromTangentSpace (c (g z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (g z) v_real) =
      (fderiv ℝ (c ∘ e.symm) (e (g z))) u := by
    simp [mfderiv, hcR, NormedSpace.fromTangentSpace, writtenInExtChartAt, Function.comp_def, e, u]
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (g z) v_real =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c ∘ g) z ((NormedSpace.fromTangentSpace z).symm w) :=
    (mfderiv_comp_apply z hcR (hg.mdifferentiableAt one_ne_zero)
      ((NormedSpace.fromTangentSpace z).symm w)).symm
  have hψ_fderiv : NormedSpace.fromTangentSpace ((c ∘ g) z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c ∘ g) z ((NormedSpace.fromTangentSpace z).symm w)) =
      fderiv ℝ (c ∘ g) z w := by
    simp [mfderiv, hψ_md.mdifferentiableAt one_ne_zero, NormedSpace.fromTangentSpace]
  have hmvf : mvfderiv 𝓘(ℂ) c (g z) ((tangentSpaceCastModel 𝓘(ℂ) (g z)).symm u) =
      fderiv ℝ (c ∘ g) z w := by
    rw [hLHS, hC_eq_R, ← hRHS_c, hchain]; exact hψ_fderiv
  rw [hω_eq]
  exact congrArg (ω.coeff c (c (g z)) * ·) hmvf

private lemma mfderiv_comp_charts {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] (cM : ChartedSpace ℂ M) (cN : ChartedSpace ℂ N) (cP : ChartedSpace ℂ P)
    {f : N → P} {g : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (g x)) (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ g) x v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (g x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x v) :=
  mfderiv_comp_apply x (hf.mdifferentiableAt one_ne_zero) (hg.mdifferentiableAt one_ne_zero) v

private lemma pullbackForm_local_data (τ : TorusTS) (z₀ : ℂ) :
    let c := τ.complexCharts.chartAt (torusProj z₀)
    let h := @TauCeti.RiemannSurface.OneForm.coeff GaussianTorus _ τ.complexCharts τ.ω c
    let ψ : ℂ → ℂ := c ∘ torusProj
    h (ψ z₀) ≠ 0 ∧ ContDiffAt ℝ 1 ψ z₀ ∧ Function.Bijective (fderiv ℝ ψ z₀) ∧
      (∀ z, torusProj z ∈ c.source →
        ContDiffAt ℝ 1 ψ z ∧ ∀ w : ℂ, pullbackForm τ z w = h (ψ z) * fderiv ℝ ψ z w) ∧
      (∃ U ∈ 𝓝 z₀, ∃ g : ℂ → ℂ, ∀ z ∈ U, HasFDerivAt g (pullbackForm τ z) z) := by
  let c := τ.complexCharts.chartAt (torusProj z₀)
  let h := @TauCeti.RiemannSurface.OneForm.coeff GaussianTorus _ τ.complexCharts τ.ω c
  let ψ : ℂ → ℂ := c ∘ torusProj
  have hc_atlas : c ∈ τ.complexCharts.atlas := τ.complexCharts.chart_mem_atlas (torusProj z₀)
  have hz₀_src : torusProj z₀ ∈ c.source := τ.complexCharts.mem_chart_source (torusProj z₀)
  have hana : AnalyticAt ℂ h (ψ z₀) := by
    have h0 := τ.holomorphic (torusProj z₀)
    rw [@TauCeti.RiemannSurface.OneForm.holomorphicAt_def GaussianTorus _ τ.complexCharts] at h0
    exact h0
  have hnz : h (ψ z₀) ≠ 0 :=
    @oneForm_coeff_ne_zero_of_divisor_zero GaussianTorus _ _ _ τ.complexCharts τ.isRiemannSurface
      τ.ω τ.holomorphic τ.ne_zero (by rw [τ.divisor_eq]; simp) (torusProj z₀)
  have hψ_loc : ∀ z, torusProj z ∈ c.source →
      ContDiffAt ℝ 1 ψ z ∧ ∀ w : ℂ, pullbackForm τ z w = h (ψ z) * fderiv ℝ ψ z w := fun z hz ↦ by
    have hc_md : @ContMDiffAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ τ.complexCharts ℂ _ _ ℂ _
        𝓘(ℝ, ℂ) ℂ _ _ 1 c (torusProj z) :=
      @contMDiffAt_chart_real GaussianTorus _ τ.complexCharts τ.isRiemannSurface c hc_atlas _ hz
    have hcomp_md := contMDiffAt_comp_charts inferInstance inferInstance τ.complexCharts
      (τ.contMDiff_id_toComplex (torusProj z)) (contMDiff_torusProj z)
    have hψ_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ z :=
      contMDiffAt_comp_charts inferInstance τ.complexCharts inferInstance hc_md hcomp_md
    refine ⟨contMDiffAt_iff_contDiffAt.mp hψ_md, fun w ↦ ?_⟩
    have hev := @oneForm_eval_chart_eq GaussianTorus _ τ.complexCharts τ.isRiemannSurface τ.ω c
      hc_atlas (id ∘ torusProj) z hz hcomp_md w
    have hmfc := mfderiv_comp_charts inferInstance inferInstance τ.complexCharts
      (τ.contMDiff_id_toComplex (torusProj z)) (contMDiff_torusProj z)
      ((NormedSpace.fromTangentSpace z).symm w)
    rw [pullbackForm_apply, TranslationStructure.complexCovector_def, ← hmfc]
    exact hev
  have hbij : Function.Bijective (fderiv ℝ ψ z₀) := by
    let b := chartAt ℂ (torusProj z₀)
    let φ : ℂ → ℂ := b ∘ c.symm
    have hcs_md : @ContMDiffAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _
        τ.complexCharts 1 c.symm (ψ z₀) :=
      @contMDiffAt_chartSymm_real GaussianTorus _ τ.complexCharts τ.isRiemannSurface c hc_atlas
        (ψ z₀) (c.map_source hz₀_src)
    have hφ_diff : DifferentiableAt ℝ φ (ψ z₀) := by
      have h1 := contMDiffAt_comp_charts inferInstance τ.complexCharts inferInstance
        (τ.contMDiff_id_fromComplex (c.symm (ψ z₀))) hcs_md
      have hb_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 b (c.symm (ψ z₀)) := by
        have hleft : c.symm (ψ z₀) = torusProj z₀ := c.left_inv hz₀_src
        rw [hleft]
        exact contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (1 : WithTop ℕ∞))
          (chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (1 : WithTop ℕ∞)) _) (mem_chart_source ℂ _)
      exact (contMDiffAt_iff_contDiffAt.mp (hb_md.comp (ψ z₀) h1)).differentiableAt one_ne_zero
    obtain ⟨l, -, hev⟩ := chart_comp_torusProj_eventually_add_const
      (chart_mem_atlas ℂ (torusProj z₀)) (mem_chart_source ℂ (torusProj z₀))
    have hcomp_ev : (φ ∘ ψ) =ᶠ[𝓝 z₀] fun u : ℂ ↦ u + l := by
      filter_upwards [continuous_quotient_mk'.continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hz₀_src), hev] with u hu hbu
      have hleft : c.symm (c (torusProj u)) = torusProj u := c.left_inv hu
      change b (c.symm (c (torusProj u))) = u + l; rw [hleft]; exact hbu
    have hleft : (fderiv ℝ φ (ψ z₀)).comp (fderiv ℝ ψ z₀) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z₀ hφ_diff ((hψ_loc z₀ hz₀_src).1.differentiableAt one_ne_zero),
        hcomp_ev.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    have hinj : Function.Injective (fderiv ℝ ψ z₀).toLinearMap := fun x y hxy ↦ by
      simpa [← ContinuousLinearMap.comp_apply, hleft] using congrArg (fderiv ℝ φ (ψ z₀)) hxy
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hexact : ∃ U ∈ 𝓝 z₀, ∃ g : ℂ → ℂ, ∀ z ∈ U, HasFDerivAt g (pullbackForm τ z) z := by
    obtain ⟨r, hr, hdiff⟩ := Metric.eventually_nhds_iff.mp
      (hana.eventually_analyticAt.mono fun _ hu ↦ hu.differentiableAt)
    have hdiffOn : DifferentiableOn ℂ h (Metric.ball (ψ z₀) r) :=
      fun u hu ↦ (hdiff (Metric.mem_ball.mp hu)).differentiableWithinAt
    obtain ⟨g, hg⟩ := hdiffOn.isExactOn_ball
    let U : Set ℂ := torusProj ⁻¹' c.source ∩ ψ ⁻¹' Metric.ball (ψ z₀) r
    have hU : U ∈ 𝓝 z₀ := Filter.inter_mem
      (continuous_quotient_mk'.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz₀_src))
      (((hψ_loc z₀ hz₀_src).1.continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    refine ⟨U, hU, g ∘ ψ, fun z hz ↦ ?_⟩
    convert ((hg (ψ z) hz.2).hasFDerivAt.restrictScalars ℝ).comp z
      ((hψ_loc z hz.1).1.differentiableAt one_ne_zero).hasFDerivAt using 1
    ext w; rw [(hψ_loc z hz.1).2 w]; simp [mul_comm]
  exact ⟨hnz, (hψ_loc z₀ hz₀_src).1, hbij, hψ_loc, hexact⟩

private lemma continuous_pullbackForm (τ : TorusTS) : Continuous (pullbackForm τ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨-, hψ, -, hloc, -⟩ := pullbackForm_local_data τ z₀
  let c := τ.complexCharts.chartAt (torusProj z₀)
  let h := @TauCeti.RiemannSurface.OneForm.coeff GaussianTorus _ τ.complexCharts τ.ω c
  let ψ : ℂ → ℂ := c ∘ torusProj
  have hev : pullbackForm τ =ᶠ[𝓝 z₀]
      fun z ↦ (ContinuousLinearMap.mul ℝ ℂ (h (ψ z))).comp (fderiv ℝ ψ z) := by
    filter_upwards [continuous_quotient_mk'.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (τ.complexCharts.mem_chart_source (torusProj z₀)))] with z hz
    ext w; exact (hloc z hz).2 w
  have hana : AnalyticAt ℂ h (ψ z₀) := by
    have h0 := τ.holomorphic (torusProj z₀)
    rw [@TauCeti.RiemannSurface.OneForm.holomorphicAt_def GaussianTorus _ τ.complexCharts] at h0
    exact h0
  have hcont_h : ContinuousAt (fun z ↦ ContinuousLinearMap.mul ℝ ℂ (h (ψ z))) z₀ :=
    (ContinuousLinearMap.mul ℝ ℂ).continuous.continuousAt.comp
      (hana.continuousAt.comp hψ.continuousAt)
  have hcont_d : ContinuousAt (fderiv ℝ ψ) z₀ := hψ.continuousAt_fderiv one_ne_zero
  exact (hcont_h.clm_comp hcont_d).congr hev.symm

private def pullbackFormCLE (τ : TorusTS) (z : ℂ) : ℂ ≃L[ℝ] ℂ := by
  have hbij : Function.Bijective (pullbackForm τ z) := by
    obtain ⟨hnz, -, hbij, hloc, -⟩ := pullbackForm_local_data τ z
    let c := τ.complexCharts.chartAt (torusProj z)
    let a := @TauCeti.RiemannSurface.OneForm.coeff GaussianTorus _ τ.complexCharts τ.ω c
      (c (torusProj z))
    have heq : (pullbackForm τ z : ℂ → ℂ) = (fun u ↦ a * u) ∘ fderiv ℝ (c ∘ torusProj) z :=
      funext (hloc z (τ.complexCharts.mem_chart_source (torusProj z))).2
    rw [heq]
    have hmul_surj : Function.Surjective (fun u : ℂ ↦ a * u) :=
      fun y ↦ ⟨a⁻¹ * y, mul_inv_cancel_left₀ hnz y⟩
    exact ⟨(mul_right_injective₀ hnz).comp hbij.1, hmul_surj.comp hbij.2⟩
  exact (LinearEquiv.ofBijective (pullbackForm τ z).toLinearMap hbij).toContinuousLinearEquiv

private def rectInt (η : ℂ → (ℂ →L[ℝ] ℂ)) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ s in x₁..x₂, η ((s : ℂ) + (y₁ : ℂ) * Complex.I) 1) +
  (∫ t in y₁..y₂, η ((x₂ : ℂ) + (t : ℂ) * Complex.I) Complex.I) -
  (∫ s in x₁..x₂, η ((s : ℂ) + (y₂ : ℂ) * Complex.I) 1) -
  (∫ t in y₁..y₂, η ((x₁ : ℂ) + (t : ℂ) * Complex.I) Complex.I)

private lemma intervalIntegrable_horiz {η : ℂ → (ℂ →L[ℝ] ℂ)} (hη : Continuous η) (y a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ η ((s : ℂ) + (y : ℂ) * Complex.I) 1) volume a b :=
  ((hη.comp (Complex.continuous_ofReal.add continuous_const)).clm_apply
    continuous_const).intervalIntegrable a b

private lemma intervalIntegrable_vert {η : ℂ → (ℂ →L[ℝ] ℂ)} (hη : Continuous η) (x a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ η ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I) volume a b :=
  ((hη.comp (continuous_const.add
    (Complex.continuous_ofReal.mul continuous_const))).clm_apply
    continuous_const).intervalIntegrable a b

private lemma rectInt_eq_zero_of_hasFDerivAt {η : ℂ → (ℂ →L[ℝ] ℂ)} (hη : Continuous η)
    {x₁ x₂ y₁ y₂ : ℝ} {g : ℂ → ℂ}
    (hg : ∀ s ∈ uIcc x₁ x₂, ∀ t ∈ uIcc y₁ y₂,
      HasFDerivAt g (η ((s : ℂ) + (t : ℂ) * Complex.I)) ((s : ℂ) + (t : ℂ) * Complex.I)) :
    rectInt η x₁ x₂ y₁ y₂ = 0 := by
  have hH (y : ℝ) (hy : y ∈ uIcc y₁ y₂) :
      ∫ s in x₁..x₂, η ((s : ℂ) + (y : ℂ) * Complex.I) 1 =
        g ((x₂ : ℂ) + (y : ℂ) * Complex.I) - g ((x₁ : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦
      g ((s : ℂ) + (y : ℂ) * Complex.I)) (fun s hs ↦ ?_) (intervalIntegrable_horiz hη y x₁ x₂)
    have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) 1 s := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * Complex.I)
    exact (hg s hs y hy).comp_hasDerivAt s hγ
  have hV (x : ℝ) (hx : x ∈ uIcc x₁ x₂) :
      ∫ t in y₁..y₂, η ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I =
        g ((x : ℂ) + (y₂ : ℂ) * Complex.I) - g ((x : ℂ) + (y₁ : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦
      g ((x : ℂ) + (t : ℂ) * Complex.I)) (fun t ht ↦ ?_) (intervalIntegrable_vert hη x y₁ y₂)
    have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (x : ℂ)
    exact (hg x hx t ht).comp_hasDerivAt t hγ
  rw [rectInt, hH y₁ left_mem_uIcc, hV x₂ right_mem_uIcc, hH y₂ right_mem_uIcc, hV x₁ left_mem_uIcc]
  ring

private lemma rectInt_eq_zero_of_locally_exact {η : ℂ → (ℂ →L[ℝ] ℂ)} (hη : Continuous η)
    (hex : ∀ z₀ : ℂ, ∃ U ∈ 𝓝 z₀, ∃ g : ℂ → ℂ, ∀ z ∈ U, HasFDerivAt g (η z) z)
    (x₁ x₂ y₁ y₂ : ℝ) : rectInt η x₁ x₂ y₁ y₂ = 0 := by
  have hsplitH (a b c y₁ y₂ : ℝ) :
      rectInt η a c y₁ y₂ = rectInt η a b y₁ y₂ + rectInt η b c y₁ y₂ := by
    simp only [rectInt]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_horiz hη y₁ a b) (intervalIntegrable_horiz hη y₁ b c),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_horiz hη y₂ a b) (intervalIntegrable_horiz hη y₂ b c)]; ring
  have hsplitV (x₁ x₂ a b c : ℝ) :
      rectInt η x₁ x₂ a c = rectInt η x₁ x₂ a b + rectInt η x₁ x₂ b c := by
    simp only [rectInt]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_vert hη x₂ a b) (intervalIntegrable_vert hη x₂ b c),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_vert hη x₁ a b) (intervalIntegrable_vert hη x₁ b c)]; ring
  have hgrid : ∀ N : ℕ, 0 < N →
      let dx := (x₂ - x₁) / N; let dy := (y₂ - y₁) / N
      rectInt η x₁ x₂ y₁ y₂ = ∑ i : Fin N, ∑ j : Fin N,
        rectInt η (x₁ + i * dx) (x₁ + (i.val + 1 : ℕ) * dx)
          (y₁ + j * dy) (y₁ + (j.val + 1 : ℕ) * dy) := fun N hN ↦ by
    intro dx dy
    have hsumH (y₁' y₂' : ℝ) : ∀ k : ℕ, rectInt η x₁ (x₁ + k * dx) y₁' y₂' =
        ∑ i ∈ Finset.range k, rectInt η (x₁ + i * dx) (x₁ + (i + 1 : ℕ) * dx) y₁' y₂' := by
      intro k; induction k with
      | zero => simp [rectInt]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, ← hsplitH x₁ (x₁ + k * dx) (x₁ + (k + 1 : ℕ) * dx)]
    have hsumV (x₁' x₂' : ℝ) : ∀ k : ℕ, rectInt η x₁' x₂' y₁ (y₁ + k * dy) =
        ∑ j ∈ Finset.range k, rectInt η x₁' x₂' (y₁ + j * dy) (y₁ + (j + 1 : ℕ) * dy) := by
      intro k; induction k with
      | zero => simp [rectInt]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, ← hsplitV x₁' x₂' y₁ (y₁ + k * dy) (y₁ + (k + 1 : ℕ) * dy)]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hxN : x₁ + N * dx = x₂ := by dsimp [dx]; field_simp [hN0]; ring
    have hyN : y₁ + N * dy = y₂ := by dsimp [dy]; field_simp [hN0]; ring
    rw [← hxN, hsumH y₁ y₂ N, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hyN, hsumV _ _ N, ← Fin.sum_univ_eq_sum_range]
  let K : Set ℂ := Complex.equivRealProdCLM.symm '' (uIcc x₁ x₂ ×ˢ uIcc y₁ y₂)
  have hK : IsCompact K := (isCompact_uIcc.prod isCompact_uIcc).image
    Complex.equivRealProdCLM.symm.continuous
  have hex_open : ∀ z : ℂ, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      ∃ g : ℂ → ℂ, ∀ u ∈ V, HasFDerivAt g (η u) u := fun z ↦ by
    obtain ⟨U, hU, g, hg⟩ := hex z
    obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
    exact ⟨V, hVo, hzV, g, fun u hu ↦ hg u (hVU hu)⟩
  choose V hV_open hV_mem hV_ex using hex_open
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hV_open
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hV_mem z⟩)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((|x₂ - x₁| + |y₂ - y₁|) / δ)
  have hN : 0 < N := by
    by_contra h0; push Not at h0
    have hnn : 0 ≤ (|x₂ - x₁| + |y₂ - y₁|) / δ := div_nonneg (by positivity) hδ.le
    rw [Nat.le_zero.mp h0] at hN_gt; simp at hN_gt; linarith
  rw [hgrid N hN]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  set dx := (x₂ - x₁) / N; set dy := (y₂ - y₁) / N
  set a := x₁ + i * dx; set b := x₁ + (i.val + 1 : ℕ) * dx
  set c := y₁ + j * dy; set d := y₁ + (j.val + 1 : ℕ) * dy
  have hmem_seg (u v : ℝ) (k : Fin N) : u + k * ((v - u) / N) ∈ uIcc u v := by
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) / N := by positivity
    have hk1 : (k.val : ℝ) / N ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast k.isLt.le
    have heq : u + k * ((v - u) / N) = (1 - (k.val : ℝ) / N) * u + ((k.val : ℝ) / N) * v := by ring
    rw [heq, uIcc_eq_union]
    rcases le_total u v with h | h
    · left; exact ⟨by nlinarith, by nlinarith⟩
    · right; exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨z₀, hz₀⟩ := hleb ((a : ℂ) + (c : ℂ) * Complex.I)
    ⟨(a, c), ⟨hmem_seg x₁ x₂ i, hmem_seg y₁ y₂ j⟩, by apply Complex.ext <;> simp⟩
  obtain ⟨g, hg⟩ := hV_ex z₀
  refine rectInt_eq_zero_of_hasFDerivAt hη fun s hs t ht ↦ hg _ (hz₀ ?_)
  rw [Metric.mem_ball, Complex.dist_eq]
  have habs_uIcc (p q r : ℝ) (hr : r ∈ uIcc p q) : |r - p| ≤ |q - p| := by
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (q - p), neg_abs_le (q - p)]
  have hba : |b - a| = |x₂ - x₁| / N := by
    rw [show b - a = (x₂ - x₁) / N by dsimp [a, b, dx]; push_cast; ring, abs_div, Nat.abs_cast]
  have hdc : |d - c| = |y₂ - y₁| / N := by
    rw [show d - c = (y₂ - y₁) / N by dsimp [c, d, dy]; push_cast; ring, abs_div, Nat.abs_cast]
  have hnorm : ‖((s : ℂ) + (t : ℂ) * Complex.I) - ((a : ℂ) + (c : ℂ) * Complex.I)‖ ≤
      |s - a| + |t - c| := by
    rw [show ((s : ℂ) + (t : ℂ) * Complex.I) - ((a : ℂ) + (c : ℂ) * Complex.I) =
      ((s - a : ℝ) : ℂ) + ((t - c : ℝ) : ℂ) * Complex.I by push_cast; ring]
    calc ‖((s - a : ℝ) : ℂ) + ((t - c : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((s - a : ℝ) : ℂ)‖ + ‖((t - c : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |s - a| + |t - c| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hlt : (|x₂ - x₁| + |y₂ - y₁|) / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]; rw [div_lt_iff₀ hδ] at hN_gt; linarith
  linarith [hnorm, habs_uIcc a b s hs, habs_uIcc c d t ht, hba, hdc,
    show |x₂ - x₁| / N + |y₂ - y₁| / N = (|x₂ - x₁| + |y₂ - y₁|) / N from (add_div _ _ _).symm]

private lemma exists_global_primitive {η : ℂ → (ℂ →L[ℝ] ℂ)} (hη : Continuous η)
    (hex : ∀ z₀ : ℂ, ∃ U ∈ 𝓝 z₀, ∃ g : ℂ → ℂ, ∀ z ∈ U, HasFDerivAt g (η z) z) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z : ℂ, HasFDerivAt F (η z) z := by
  let F : ℂ → ℂ := fun z ↦
    (∫ s in (0 : ℝ)..z.re, η (s : ℂ) 1) +
    (∫ t in (0 : ℝ)..z.im, η ((z.re : ℂ) + (t : ℂ) * Complex.I) Complex.I)
  refine ⟨F, by simp [F], fun z₀ ↦ ?_⟩
  obtain ⟨U, hU, g, hg⟩ := hex z₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hev : F =ᶠ[𝓝 z₀] fun z ↦ g z + (F z₀ - g z₀) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
    have hrect := rectInt_eq_zero_of_locally_exact hη hex z₀.re z.re 0 z₀.im
    have hiH (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ η (s : ℂ) 1) volume a b := by
      simpa using intervalIntegrable_horiz hη 0 a b
    have hF_diff : F z - F z₀ =
        (∫ s in z₀.re..z.re, η ((s : ℂ) + (z₀.im : ℂ) * Complex.I) 1) +
        (∫ t in z₀.im..z.im, η ((z.re : ℂ) + (t : ℂ) * Complex.I) Complex.I) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hiH 0 z₀.re) (hiH z₀.re z.re)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_vert hη z.re 0 z₀.im) (intervalIntegrable_vert hη z.re z₀.im z.im)
      simp only [rectInt, Complex.ofReal_zero, zero_mul, add_zero] at hrect
      dsimp only [F]; linear_combination hrect - h1 - h2
    have habs_uIcc (p q s : ℝ) (hs : s ∈ uIcc p q) : |s - p| ≤ |q - p| := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (q - p), neg_abs_le (q - p)]
    have hseg1 : ∫ s in z₀.re..z.re, η ((s : ℂ) + (z₀.im : ℂ) * Complex.I) 1 =
        g ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I) - g z₀ := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦
        g ((s : ℂ) + (z₀.im : ℂ) * Complex.I)) (a := z₀.re) (b := z.re) (fun s hs ↦ by
          have hmem : (s : ℂ) + (z₀.im : ℂ) * Complex.I ∈ Metric.ball z₀ r := by
            rw [Metric.mem_ball, Complex.dist_eq,
              show ((s : ℂ) + (z₀.im : ℂ) * Complex.I) - z₀ = ((s - z₀.re : ℝ) : ℂ) by
                apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
            exact ((habs_uIcc _ _ s hs).trans
              (by simpa using Complex.abs_re_le_norm (z - z₀))).trans_lt
              (by simpa [Complex.dist_eq] using hz)
          have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (z₀.im : ℂ) * Complex.I) 1 s := by
            simpa using Complex.ofRealCLM.hasDerivAt.add_const ((z₀.im : ℂ) * Complex.I)
          exact (hg _ (hball hmem)).comp_hasDerivAt s hγ)
        (intervalIntegrable_horiz hη z₀.im z₀.re z.re)
      simpa only [Complex.re_add_im] using hsub
    have hseg2 : ∫ t in z₀.im..z.im, η ((z.re : ℂ) + (t : ℂ) * Complex.I) Complex.I =
        g z - g ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I) := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦
        g ((z.re : ℂ) + (t : ℂ) * Complex.I)) (a := z₀.im) (b := z.im) (fun t ht ↦ by
          have hmem : (z.re : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball z₀ r := by
            rw [Metric.mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
            have hsq : (t - z₀.im) ^ 2 ≤ (z.im - z₀.im) ^ 2 := by
              rw [← sq_abs (t - z₀.im), ← sq_abs (z.im - z₀.im)]
              exact sq_le_sq' (by linarith [abs_nonneg (t - z₀.im), abs_nonneg (z.im - z₀.im)])
                (habs_uIcc _ _ t ht)
            have h1 : ‖((z.re : ℂ) + (t : ℂ) * Complex.I) - z₀‖ ^ 2 ≤ ‖z - z₀‖ ^ 2 := by
              simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
                sub_zero, add_zero, zero_add]
              nlinarith
            have h2 : ‖z - z₀‖ ^ 2 < r ^ 2 :=
              sq_lt_sq' (by linarith [norm_nonneg (z - z₀), hr])
                (by simpa [Complex.dist_eq] using hz)
            exact h1.trans_lt h2
          have hγ : HasDerivAt (fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * Complex.I) Complex.I t := by
            simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (z.re : ℂ)
          exact (hg _ (hball hmem)).comp_hasDerivAt t hγ)
        (intervalIntegrable_vert hη z.re z₀.im z.im)
      simpa only [Complex.re_add_im] using hsub
    linear_combination hF_diff + hseg1 + hseg2
  exact ((hg z₀ (hball (Metric.mem_ball_self hr))).add_const (F z₀ - g z₀)).congr_of_eventuallyEq
    hev

private lemma exists_developingMap_of_torusTS (τ : TorusTS) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ContDiff ℝ 1 F ∧ IsLocalHomeomorph F ∧
      (∀ z : ℂ, HasFDerivAt F (pullbackForm τ z) z) ∧
      (∀ (m n : ℤ) (z : ℂ), F (z + (m : ℂ) + (n : ℂ) * Complex.I) =
        F z + (m : ℂ) * τ.pathPeriod (torusLoop 0) + (n : ℂ) * τ.pathPeriod (torusLoop 1)) := by
  have hη_cont : Continuous (pullbackForm τ) := continuous_pullbackForm τ
  obtain ⟨F, hF0, hF_deriv⟩ := exists_global_primitive hη_cont fun z₀ ↦
    (pullbackForm_local_data τ z₀).2.2.2.2
  have hF_cd : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr
    ⟨fun z ↦ (hF_deriv z).differentiableAt,
      by convert hη_cont using 1; exact funext fun z ↦ (hF_deriv z).fderiv⟩
  have hF_cle (z : ℂ) : HasFDerivAt F ((pullbackFormCLE τ z : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z :=
    hF_deriv z
  have hF_loc : IsLocalHomeomorph F := fun z ↦
    ⟨hF_cd.contDiffAt.toOpenPartialHomeomorph F (hF_cle z) one_ne_zero,
      hF_cd.contDiffAt.mem_toOpenPartialHomeomorph_source _ one_ne_zero, rfl⟩
  have hF_qper (l : ℂ) (hl : l ∈ gaussianLattice) (z : ℂ) : F (z + l) = F z + F l := by
    have hdiff : Differentiable ℝ (fun u : ℂ ↦ F (u + l) - F u) :=
      ((hF_cd.differentiable one_ne_zero).comp (differentiable_id.add_const l)).sub
        (hF_cd.differentiable one_ne_zero)
    have hconst := is_const_of_fderiv_eq_zero hdiff (fun u ↦ by
      have h1 : HasFDerivAt (fun u : ℂ ↦ F (u + l)) (pullbackForm τ (u + l)) u := by
        simpa [Function.comp_def] using (hF_deriv (u + l)).comp u ((hasFDerivAt_id u).add_const l)
      have hsub := (h1.sub (hF_deriv u)).fderiv
      change fderiv ℝ (fun u : ℂ ↦ F (u + l) - F u) u = pullbackForm τ (u + l) - pullbackForm τ u
        at hsub
      rw [hsub, pullbackForm_add_lattice τ u hl, sub_self]) z 0
    simp only [zero_add, hF0, sub_zero] at hconst; linear_combination hconst
  have hw_eq (j : Fin 2) : F (torusDir j) = τ.pathPeriod (torusLoop j) := by
    rw [TranslationStructure.pathPeriod_def]
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ F (s • torusDir j))
        (τ.complexCovector (torusLoop j t)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) t ((NormedSpace.fromTangentSpace t).symm 1))) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ F (s • torusDir j))
          (pullbackForm τ (t • torusDir j) (torusDir j)) t := by
        simpa [Function.comp_def] using (hF_deriv (t • torusDir j)).comp_hasDerivAt t
          (by simpa using (hasDerivAt_id t).smul_const (torusDir j))
      rw [mfderiv_torusLoop]
      simpa [pullbackForm_apply, torusLoop_apply, Complex.real_smul] using hd
    have hint : IntervalIntegrable (fun t : ℝ ↦ τ.complexCovector (torusLoop j t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) t ((NormedSpace.fromTangentSpace t).symm 1)))
        volume 0 1 := by
      have hcont : Continuous (fun t : ℝ ↦ pullbackForm τ (t • torusDir j) (torusDir j)) :=
        (hη_cont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
      refine (hcont.congr fun t ↦ ?_).intervalIntegrable 0 1
      rw [pullbackForm_apply, ← mfderiv_torusLoop]; rfl
    simpa [hF0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint).symm
  refine ⟨F, hF0, hF_cd, hF_loc, hF_deriv, fun m n z ↦ ?_⟩
  have hstep (d w : ℂ) (hd : d ∈ gaussianLattice) (hFd : F d = w) (k : ℤ) (u : ℂ) :
      F (u + (k : ℂ) * d) = F u + (k : ℂ) * w := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 : u + (((k : ℤ) + 1 : ℤ) : ℂ) * d = (u + ((k : ℤ) : ℂ) * d) + d := by
        push_cast; ring
      rw [h1, hF_qper d hd, ih, hFd]; push_cast; ring
    | pred k ih =>
      have h1 : u + ((-(k : ℤ) - 1 : ℤ) : ℂ) * d + d = u + ((-(k : ℤ) : ℤ) : ℂ) * d := by
        push_cast; ring
      have h2 := hF_qper d hd (u + ((-(k : ℤ) - 1 : ℤ) : ℂ) * d)
      rw [h1, ih, hFd] at h2; push_cast at h2 ⊢; linear_combination -h2
  have h1 := hstep 1 _ (mem_gaussianLattice_iff.mpr ⟨1, 0, by simp⟩)
    (by simpa [torusDir_zero] using hw_eq 0) m z
  have h2 := hstep Complex.I _ (mem_gaussianLattice_iff.mpr ⟨0, 1, by simp⟩)
    (by simpa [torusDir_one] using hw_eq 1) n (z + (m : ℂ))
  simpa only [mul_one] using h2.trans (by rw [mul_one] at h1; rw [h1])

private lemma complex_unitSquare_decomp (z : ℂ) :
    ∃ u ∈ (Complex.equivRealProdCLM.symm '' (Icc 0 1 ×ˢ Icc 0 1) : Set ℂ),
      ∃ m n : ℤ, z = u + (m : ℂ) + (n : ℂ) * Complex.I := by
  let m := ⌊z.re⌋; let n := ⌊z.im⌋
  let u : ℂ := ((z.re - m : ℝ) : ℂ) + ((z.im - n : ℝ) : ℂ) * Complex.I
  exact ⟨u, ⟨(z.re - m, z.im - n), ⟨⟨sub_nonneg.mpr (Int.floor_le _),
    by linarith [Int.lt_floor_add_one z.re]⟩, ⟨sub_nonneg.mpr (Int.floor_le _),
    by linarith [Int.lt_floor_add_one z.im]⟩⟩, by apply Complex.ext <;> simp [u]⟩,
    m, n, by apply Complex.ext <;> simp [u]⟩

private lemma developingMap_periods_det_ne_zero {F : ℂ → ℂ} {w0 w1 : ℂ}
    (hF_cont : Continuous F) (hF_loc : IsLocalHomeomorph F)
    (hF_lat : ∀ (m n : ℤ) (z : ℂ),
      F (z + (m : ℂ) + (n : ℂ) * Complex.I) = F z + (m : ℂ) * w0 + (n : ℂ) * w1) :
    w0.re * w1.im - w1.re * w0.im ≠ 0 := by
  intro hdet0
  have hex_lam : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * w0.re + b * w0.im = 0 ∧
      a * w1.re + b * w1.im = 0 := by
    by_cases hw0 : w0.re = 0 ∧ w0.im = 0
    · by_cases hw1 : w1.re = 0 ∧ w1.im = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hw0.1, hw0.2], by simp [hw1.1, hw1.2]⟩
      · exact ⟨-w1.im, w1.re, by
          by_cases h1 : w1.re = 0
          · exact Or.inl (neg_ne_zero.mpr fun h2 ↦ hw1 ⟨h1, h2⟩)
          · exact Or.inr h1, by simp [hw0.1, hw0.2], by ring⟩
    · refine ⟨-w0.im, w0.re, ?_, by ring, by linarith⟩
      by_cases h1 : w0.re = 0
      · exact Or.inl (neg_ne_zero.mpr fun h2 ↦ hw0 ⟨h1, h2⟩)
      · exact Or.inr h1
  obtain ⟨a, b, hab, hlam0, hlam1⟩ := hex_lam
  let Q : Set ℂ := Complex.equivRealProdCLM.symm '' (Icc 0 1 ×ˢ Icc 0 1)
  have hQ_comp : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous
  let φ : ℂ → ℝ := fun z ↦ a * (F z).re + b * (F z).im
  have hφ_cont : Continuous φ := by fun_prop
  have hQ_ne : Q.Nonempty := ⟨0, (0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by
    apply Complex.ext <;> simp⟩
  obtain ⟨z₀, -, hz₀_max⟩ := hQ_comp.exists_isMaxOn hQ_ne hφ_cont.continuousOn
  have hz₀_gmax : ∀ z : ℂ, φ z ≤ φ z₀ := fun z ↦ by
    obtain ⟨u, huQ, m, n, rfl⟩ := complex_unitSquare_decomp z
    have hper : φ (u + (m : ℂ) + (n : ℂ) * Complex.I) = φ u := by
      dsimp only [φ]; rw [hF_lat m n u]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
      linear_combination (m : ℝ) * hlam0 + (n : ℝ) * hlam1
    rw [hper]; exact hz₀_max huQ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF_loc.isOpenMap.isOpen_range (F z₀) ⟨z₀, rfl⟩
  let dir : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hdir_pos : 0 < ‖dir‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    simp [dir] at hre him; tauto
  let y : ℂ := F z₀ + ((ε / (2 * ‖dir‖)) : ℝ) • dir
  obtain ⟨z₁, hz₁⟩ := hball (show y ∈ Metric.ball (F z₀) ε by
    rw [Metric.mem_ball, dist_eq_norm, show y - F z₀ = ((ε / (2 * ‖dir‖)) : ℝ) • dir by
      dsimp [y]; ring, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ε / (2 * ‖dir‖) * ‖dir‖ = ε / 2 := by field_simp [hdir_pos.ne']
      _ < ε := half_lt_self hε)
  have hgt : φ z₀ < φ z₁ := by
    dsimp only [φ]; rw [hz₁]
    simp only [y, dir, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    have hsq : 0 < a * a + b * b := by
      rcases hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb]
    have hcoeff : 0 < ε / (2 * ‖dir‖) := by positivity
    nlinarith
  linarith [hz₀_gmax z₁]

private lemma developingMap_homeomorph_of_torusTS (τ : TorusTS) {F : ℂ → ℂ}
    (hF0 : F 0 = 0) (hF_cd : ContDiff ℝ 1 F) (hF_loc : IsLocalHomeomorph F)
    (hF_deriv : ∀ z : ℂ, HasFDerivAt F (pullbackForm τ z) z)
    (hF_lat : ∀ (m n : ℤ) (z : ℂ), F (z + (m : ℂ) + (n : ℂ) * Complex.I) =
      F z + (m : ℂ) * τ.pathPeriod (torusLoop 0) + (n : ℂ) * τ.pathPeriod (torusLoop 1))
    (hdet_ne : (τ.pathPeriod (torusLoop 0)).re * (τ.pathPeriod (torusLoop 1)).im -
      (τ.pathPeriod (torusLoop 1)).re * (τ.pathPeriod (torusLoop 0)).im ≠ 0) :
    ∃ F_homeo : ℂ ≃ₜ ℂ, (F_homeo : ℂ → ℂ) = F ∧ ContDiff ℝ 1 F_homeo.symm := by
  let w0 := τ.pathPeriod (torusLoop 0); let w1 := τ.pathPeriod (torusLoop 1)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![w0.re, w1.re], ![w0.im, w1.im]]
  have hMdet : M.det ≠ 0 := by simpa [M, Matrix.det_fin_two] using hdet_ne
  let L := matRealCLE M hMdet
  let Q : Set ℂ := Complex.equivRealProdCLM.symm '' (Icc 0 1 ×ˢ Icc 0 1)
  have hQ_comp : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous
  have hF_prop : ∀ K : Set ℂ, IsCompact K → IsCompact (F ⁻¹' K) := fun K hK ↦ by
    obtain ⟨C, hC⟩ := (hQ_comp.image
      (continuous_norm.comp (hF_cd.continuous.sub L.continuous))).isBounded.subset_closedBall 0
    have hdiff_bd (z : ℂ) : ‖F z - L z‖ ≤ C := by
      obtain ⟨u, huQ, m, n, rfl⟩ := complex_unitSquare_decomp z
      have hLmn : L ((m : ℂ) + (n : ℂ) * Complex.I) = (m : ℂ) * w0 + (n : ℂ) * w1 := by
        apply Complex.ext <;> simp [L, matRealCLE_re, matRealCLE_im, M] <;> ring
      rw [show F (u + (m : ℂ) + (n : ℂ) * Complex.I) - L (u + (m : ℂ) + (n : ℂ) * Complex.I) =
          F u - L u by rw [hF_lat m n u, add_assoc u, map_add, hLmn]; ring]
      simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨u, huQ, rfl⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hsub : F ⁻¹' K ⊆ Metric.closedBall 0 (‖L.symm.toContinuousLinearMap‖ * (R + C)) :=
      fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hFz : ‖F z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
        have hLz : ‖L z‖ ≤ R + C := by
          have := norm_sub_le (F z) (F z - L z); rw [sub_sub_cancel] at this; linarith [hdiff_bd z]
        calc ‖z‖ = ‖L.symm (L z)‖ := by rw [L.symm_apply_apply]
          _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L z‖ := L.symm.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖L.symm.toContinuousLinearMap‖ * (R + C) :=
            mul_le_mul_of_nonneg_left hLz (norm_nonneg _)
    exact (isCompact_closedBall 0 _).of_isClosed_subset (hK.isClosed.preimage hF_cd.continuous) hsub
  have hF_cov : IsCoveringMap F := isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      hF_loc.isLocalHomeomorphOn (fun K _ hK ↦ hF_prop K hK)
  obtain ⟨H, ⟨hH0, hFH⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts hF_cov (ContinuousMap.id ℂ) 0 0 hF0
  have hHF : H.comp ⟨F, hF_cd.continuous⟩ = ContinuousMap.id ℂ :=
    (IsCoveringMap.existsUnique_continuousMap_lifts hF_cov ⟨F, hF_cd.continuous⟩ 0 0 rfl).unique
      ⟨by simp [hF0, hH0], by ext z; exact congrFun hFH (F z)⟩ ⟨rfl, rfl⟩
  let F_homeo : ℂ ≃ₜ ℂ :=
    { toFun := F, invFun := H, left_inv := fun z ↦ congrFun (congrArg DFunLike.coe hHF) z,
      right_inv := fun y ↦ congrFun hFH y,
      continuous_toFun := hF_cd.continuous, continuous_invFun := H.continuous }
  refine ⟨F_homeo, rfl, contDiff_iff_contDiffAt.mpr fun y ↦ ?_⟩
  let x := F_homeo.symm y
  have hF_cle : HasFDerivAt F ((pullbackFormCLE τ x : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) x := hF_deriv x
  have hloc_inv := hF_cd.contDiffAt.to_localInverse hF_cle one_ne_zero
  have hev : (F_homeo.symm : ℂ → ℂ) =ᶠ[𝓝 (F x)] hF_cd.contDiffAt.localInverse hF_cle one_ne_zero :=
    by
      filter_upwards [(hF_cd.contDiffAt.hasStrictFDerivAt hF_cle
        one_ne_zero).eventually_right_inverse] with u hu
      exact F_homeo.injective ((F_homeo.apply_symm_apply u).trans hu.symm)
  rw [← F_homeo.apply_symm_apply y]
  exact hloc_inv.congr_of_eventuallyEq hev

private lemma exists_torusPeriodCone_equiv_of_torusTS (τ : TorusTS) :
    let w0 := τ.pathPeriod (torusLoop 0)
    let w1 := τ.pathPeriod (torusLoop 1)
    let det := w0.re * w1.im - w1.re * w0.im
    det ≠ 0 ∧ ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ (hsdet : 0 < s * det),
      let p : TorusPeriodCone :=
        ⟨(![w0.re, s * w1.re], ![w0.im, s * w1.im]), by
          change 0 < w0.re * (s * w1.im) - (s * w1.re) * w0.im; dsimp only [det] at hsdet; linarith⟩
      (torusTranslationStructure p).IsMarkedDiffeoEquiv τ := by
  intro w0 w1 det
  obtain ⟨F, hF0, hF_cd, hF_loc, hF_deriv, hF_lat⟩ := exists_developingMap_of_torusTS τ
  have hdet_ne : det ≠ 0 := developingMap_periods_det_ne_zero hF_cd.continuous hF_loc hF_lat
  refine ⟨hdet_ne, fun s hs hsdet ↦ ?_⟩
  obtain ⟨F_homeo, hF_eq, hF_inv_cd⟩ :=
    developingMap_homeomorph_of_torusTS τ hF0 hF_cd hF_loc hF_deriv hF_lat hdet_ne
  let p : TorusPeriodCone :=
    ⟨(![w0.re, s * w1.re], ![w0.im, s * w1.im]), by
      change 0 < w0.re * (s * w1.im) - (s * w1.re) * w0.im; dsimp only [det] at hsdet; linarith⟩
  let Φ : ℂ ≃ₜ ℂ := F_homeo.trans (torusPeriodCLE p).symm.toHomeomorph
  have hΦ_apply (z : ℂ) : Φ z = (torusPeriodCLE p).symm (F z) := by
    change (torusPeriodCLE p).symm (F_homeo z) = _; rw [hF_eq]
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    have : (Φ : ℂ → ℂ) = (torusPeriodCLE p).symm ∘ F := funext hΦ_apply
    rw [this]; exact (torusPeriodCLE p).symm.contDiff.comp hF_cd
  have hΦ_inv_cd : ContDiff ℝ 1 Φ.symm := hF_inv_cd.comp (torusPeriodCLE p).contDiff
  have hp_w0 : (torusPeriodCLE p).symm w0 = 1 :=
    (torusPeriodCLE p).symm_apply_eq.mpr (by
      apply Complex.ext <;> simp [torusPeriodCLE_re, torusPeriodCLE_im, p])
  have hp_w1 : (torusPeriodCLE p).symm w1 = (s : ℂ) * Complex.I :=
    (torusPeriodCLE p).symm_apply_eq.mpr (by
      rcases hs with rfl | rfl <;>
        apply Complex.ext <;> simp [torusPeriodCLE_re, torusPeriodCLE_im, p])
  have hΦ_shift (z : ℂ) (m n : ℤ) :
      Φ (z + ((m : ℂ) + (n : ℂ) * Complex.I)) - Φ z =
        (m : ℂ) + ((if s = 1 then n else -n : ℤ) : ℂ) * Complex.I := by
    rw [hΦ_apply, hΦ_apply, ← add_assoc, hF_lat m n z, map_add, map_add]
    have hm : (torusPeriodCLE p).symm ((m : ℂ) * w0) = (m : ℂ) := by
      rw [show (m : ℂ) * w0 = (m : ℝ) • w0 by simp [Complex.real_smul], map_smul, hp_w0]
      simp [Complex.real_smul]
    have hn : (torusPeriodCLE p).symm ((n : ℂ) * w1) =
        ((if s = 1 then n else -n : ℤ) : ℂ) * Complex.I := by
      rw [show (n : ℂ) * w1 = (n : ℝ) • w1 by simp [Complex.real_smul], map_smul, hp_w1]
      rcases hs with rfl | rfl
      · simp [Complex.real_smul]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hne, Complex.real_smul]
    rw [hm, hn]; ring
  have hΦ_lat : ∀ z l, l ∈ gaussianLattice → Φ (z + l) - Φ z ∈ gaussianLattice := fun z l hl ↦ by
    obtain ⟨m, n, rfl⟩ := mem_gaussianLattice_iff.mp hl
    rw [hΦ_shift]; exact mem_gaussianLattice_iff.mpr ⟨m, if s = 1 then n else -n, rfl⟩
  have hΦ_inv_lat : ∀ z l, l ∈ gaussianLattice → Φ.symm (z + l) - Φ.symm z ∈ gaussianLattice := by
    intro z l hl
    obtain ⟨m, n, rfl⟩ := mem_gaussianLattice_iff.mp hl
    let l' : ℂ := (m : ℂ) + ((if s = 1 then n else -n : ℤ) : ℂ) * Complex.I
    have hstep : Φ (Φ.symm z + l') = z + ((m : ℂ) + (n : ℂ) * Complex.I) := by
      have hsh := hΦ_shift (Φ.symm z) m (if s = 1 then n else -n)
      rw [Φ.apply_symm_apply] at hsh
      have hnn : (if s = 1 then (if s = 1 then n else -n) else -(if s = 1 then n else -n)) = n := by
        rcases hs with rfl | rfl
        · simp
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [hne]
      rw [hnn] at hsh; linear_combination hsh
    have hEq : Φ.symm (z + ((m : ℂ) + (n : ℂ) * Complex.I)) = Φ.symm z + l' :=
      Φ.injective (by rw [Φ.apply_symm_apply, hstep])
    rw [hEq, add_sub_cancel_left]
    exact mem_gaussianLattice_iff.mpr ⟨m, if s = 1 then n else -n, rfl⟩
  let f := torusDiffeoOfLift Φ hΦ_cd hΦ_inv_cd hΦ_lat hΦ_inv_lat
  refine TranslationStructure.IsMarkedDiffeoEquiv.symm ⟨f, fun i ↦ by
    fin_cases i; change torusProj (Φ 0) = torusProj 0
    rw [hΦ_apply, hF0, map_zero], fun x v ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  let w := tangentSpaceCastModel 𝓘(ℝ, ℂ) (torusProj z) v
  have hv_eq : v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w) :=
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) (torusProj z)).injective
      (tangentSpaceCastModel_mfderiv_torusProj z w).symm
  have hcast :=
    tangentSpaceCastModel_mfderiv_torusDiffeoOfLift Φ hΦ_cd hΦ_inv_cd hΦ_lat hΦ_inv_lat z w
  have hfderivΦ : fderiv ℝ Φ z w = (torusPeriodCLE p).symm (pullbackForm τ z w) := by
    have hd : HasFDerivAt Φ
        ((torusPeriodCLE p).symm.toContinuousLinearMap.comp (pullbackForm τ z)) z := by
      have : (Φ : ℂ → ℂ) = (torusPeriodCLE p).symm ∘ F := funext hΦ_apply
      rw [this]; exact (torusPeriodCLE p).symm.hasFDerivAt.comp z (hF_deriv z)
    rw [hd.fderiv]; rfl
  have hcc : (torusTranslationStructure p).complexCovector (f (torusProj z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (torusProj z) v) = τ.complexCovector (torusProj z) v := by
    rw [hv_eq, torusTranslationStructure_complexCovector]
    dsimp only [f] at hcast ⊢
    rw [hcast, hfderivΦ, (torusPeriodCLE p).apply_symm_apply, pullbackForm_apply]
  rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, hcc]

end DevelopingMapAndGlobalPrimitive

/-! ### Positive `IsAbelianStratum` witness on `Dynamics.TorusStratum` -/

section TorusStratumWitness

private lemma torusStratum_fiber_subsingleton (q : TorusTS) :
    {x : TorusStratum |
      (torusTranslationStructure (torusPeriodConeProj_surjective x).choose).IsMarkedDiffeoEquiv
        q}.Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  have hp₁ := (torusPeriodConeProj_surjective x₁).choose_spec
  have hp₂ := (torusPeriodConeProj_surjective x₂).choose_spec
  rw [← hp₁, ← hp₂, ← isMarkedDiffeoEquiv_torusTranslationStructure_iff]
  exact hx₁.trans hx₂.symm

private lemma continuous_pathPeriod_of_isContinuousFamily {T : Type*} [TopologicalSpace T]
    (β : T → TorusTS) (hβ : TranslationStructure.IsContinuousFamily β) (j : Fin 2) :
    Continuous (fun t : T ↦ (β t).pathPeriod (torusLoop j)) := by
  have hcont_fn : Continuous (fun ts : T × ℝ ↦ (β ts.1).complexCovector (torusLoop j ts.2)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) ts.2 ((NormedSpace.fromTangentSpace ts.2).symm 1))) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, s₀⟩
    let c := chartAt ℂ (torusLoop j s₀)
    have hc : c ∈ atlas ℂ GaussianTorus := chart_mem_atlas ℂ _
    have hs₀ : torusLoop j s₀ ∈ c.source := mem_chart_source ℂ _
    obtain ⟨_, hc_symm⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc
    have hcont_re :=
      (TranslationStructure.isContinuousFamily_iff.mp hβ c hc (torusDir j)).continuousAt
        (IsOpen.mem_nhds (isOpen_univ.prod c.open_target)
          (Set.mk_mem_prod (Set.mem_univ t₀) (c.map_source hs₀)))
    have hc_cont : ContinuousAt (fun s : ℝ ↦ c (torusLoop j s)) s₀ :=
      (c.continuousAt hs₀).comp ((contMDiff_torusLoop j s₀).continuousAt)
    have hpair_cont : ContinuousAt (fun ts : T × ℝ ↦ (ts.1, c (torusLoop j ts.2))) (t₀, s₀) := by
      refine ContinuousAt.prodMk continuousAt_fst ?_
      exact hc_cont.comp (f := Prod.snd) (x := (t₀, s₀)) continuousAt_snd
    have hcomp_cont : ContinuousAt (fun ts : T × ℝ ↦ (β ts.1).realCovector
        (c.symm (c (torusLoop j ts.2)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c (torusLoop j ts.2))
          ((NormedSpace.fromTangentSpace (c (torusLoop j ts.2))).symm (torusDir j)))) (t₀, s₀) :=
      hcont_re.comp (f := fun ts : T × ℝ ↦ (ts.1, c (torusLoop j ts.2))) (x := (t₀, s₀)) hpair_cont
    have hcs_snd : ContinuousAt (fun ts : T × ℝ ↦ c (torusLoop j ts.2)) (t₀, s₀) :=
      hc_cont.comp (f := Prod.snd) (x := (t₀, s₀)) continuousAt_snd
    have hl_snd : ContinuousAt (fun ts : T × ℝ ↦ torusLoop j ts.2) (t₀, s₀) :=
      (contMDiff_torusLoop j s₀).continuousAt.comp (f := Prod.snd) (x := (t₀, s₀)) continuousAt_snd
    have hev : (fun ts : T × ℝ ↦ (β ts.1).complexCovector (torusLoop j ts.2)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) ts.2 ((NormedSpace.fromTangentSpace ts.2).symm 1))) =ᶠ[
          𝓝 (t₀, s₀)] fun ts ↦
        (β ts.1).complexCovector (c.symm (c (torusLoop j ts.2)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c (torusLoop j ts.2))
            ((NormedSpace.fromTangentSpace (c (torusLoop j ts.2))).symm (torusDir j))) := by
      filter_upwards [hcs_snd.preimage_mem_nhds (c.open_target.mem_nhds (c.map_source hs₀)),
        hl_snd.preimage_mem_nhds (c.open_source.mem_nhds hs₀)] with ts hts_tgt hts_src
      have hleft : c.symm (c (torusLoop j ts.2)) = torusLoop j ts.2 := c.left_inv hts_src
      have hcast1 : tangentSpaceCastModel 𝓘(ℝ, ℂ) (c.symm (c (torusLoop j ts.2)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c (torusLoop j ts.2))
            ((NormedSpace.fromTangentSpace (c (torusLoop j ts.2))).symm (torusDir j))) =
          torusDir j := by
        have hmd_c : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c (torusLoop j ts.2)) :=
          (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (1 : WithTop ℕ∞))
            (subset_maximalAtlas hc) hts_tgt).mdifferentiableAt one_ne_zero
        have hev_s : (c.symm : ℂ → GaussianTorus) =ᶠ[𝓝 (c (torusLoop j ts.2))] torusProj :=
          Filter.eventually_of_mem (c.open_target.mem_nhds hts_tgt) fun u hu ↦ (hc_symm u hu).2
        have hcs_eq : c.symm (c (torusLoop j ts.2)) = torusProj (c (torusLoop j ts.2)) :=
          (hc_symm _ hts_tgt).2
        have hsrc_t : torusProj (c (torusLoop j ts.2)) ∈
            (chartAt ℂ (c.symm (c (torusLoop j ts.2)))).source := by
          rw [← hcs_eq]; exact mem_chart_source ℂ _
        obtain ⟨l, -, hl⟩ := chart_comp_torusProj_eventually_add_const
          (chart_mem_atlas ℂ (c.symm (c (torusLoop j ts.2)))) hsrc_t
        have hl' : (chartAt ℂ (c.symm (c (torusLoop j ts.2))) ∘ c.symm) =ᶠ[
            𝓝 (c (torusLoop j ts.2))] fun u : ℂ ↦ u + l := by
          filter_upwards [hev_s, hl] with u hu1 hu2
          change chartAt ℂ _ (c.symm u) = u + l; rw [hu1]; exact hu2
        simp only [mfderiv, hmd_c, ↓reduceIte, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
          writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, extChartAt_coe, id_eq]
        change (fderiv ℝ (chartAt ℂ _ ∘ c.symm) (c (torusLoop j ts.2))) (torusDir j) = torusDir j
        rw [hl'.fderiv_eq, fderiv_add_const, fderiv_fun_id]; rfl
      have hcast2 : tangentSpaceCastModel 𝓘(ℝ, ℂ) (torusLoop j ts.2)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) ts.2 ((NormedSpace.fromTangentSpace ts.2).symm 1)) =
          torusDir j := by
        rw [mfderiv_torusLoop]
        exact tangentSpaceCastModel_mfderiv_torusProj (ts.2 • torusDir j) (torusDir j)
      have haux : ∀ {x₁ x₂ : GaussianTorus} (hx : x₁ = x₂) (v₁ : TangentSpace 𝓘(ℝ, ℂ) x₁)
          (v₂ : TangentSpace 𝓘(ℝ, ℂ) x₂),
          tangentSpaceCastModel 𝓘(ℝ, ℂ) x₁ v₁ = tangentSpaceCastModel 𝓘(ℝ, ℂ) x₂ v₂ →
          (β ts.1).complexCovector x₁ v₁ = (β ts.1).complexCovector x₂ v₂ := by
        rintro x _ rfl v₁ v₂ hv
        exact congrArg ((β ts.1).complexCovector x) ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).injective hv)
      exact haux hleft.symm _ _ (hcast2.trans hcast1.symm)
    have hcont_c : ContinuousAt (fun ts : T × ℝ ↦ (β ts.1).complexCovector
        (c.symm (c (torusLoop j ts.2)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c (torusLoop j ts.2))
          ((NormedSpace.fromTangentSpace (c (torusLoop j ts.2))).symm (torusDir j)))) (t₀, s₀) := by
      have hre := (continuous_apply 0).continuousAt.comp hcomp_cont
      have him := (continuous_apply 1).continuousAt.comp hcomp_cont
      exact ContinuousAt.congr (Complex.continuous_ofReal.continuousAt.comp hre |>.add
        ((Complex.continuous_ofReal.continuousAt.comp him).mul
          (continuousAt_const (y := Complex.I))))
        (Eventually.of_forall fun ts ↦ by
          apply Complex.ext <;> simp [TranslationStructure.realCovector_def])
    exact hcont_c.congr hev.symm
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun t s ↦ (β t).complexCovector (torusLoop j s)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) s ((NormedSpace.fromTangentSpace s).symm 1)))
    hcont_fn 0 1
  exact hint.congr fun t ↦ (TranslationStructure.pathPeriod_def (β t) (torusLoop j)).symm

/-- Period atlas on `Dynamics.TorusStratum` indexed by `abelianPeriodDim 1 1` (definitionally equal
to `instChartedSpaceTorusStratum`). -/
scoped instance instChartedSpaceTorusStratumAbelian :
    ChartedSpace (PeriodSpace (abelianPeriodDim 1 1)) TorusStratum :=
  inferInstanceAs (ChartedSpace (PeriodSpace 2) TorusStratum)

/-- **Positive `[Nontrivial]` witness for `Dynamics.IsAbelianStratum`**: the genus-$1$ torus
stratum `Dynamics.TorusStratum` equipped with `torusStratumArea` satisfies every axiom of
`Dynamics.IsAbelianStratum 1 (![0] : Fin 1 → ℕ)` under standard Lean axioms. -/
theorem isAbelianStratum_torusStratum :
    IsAbelianStratum 1 (![0] : Fin 1 → ℕ) torusStratumArea := by
  refine
    { admissible := isAdmissibleAbelianStratum_torus
      periodManifold := isIntegralPeriodManifold_torusStratum
      connected_unitArea := connectedSpace_unitAreaLocus_torusStratum
      exists_masurVeechMeasure :=
        ⟨torusStratumMasurVeechProb, isAffineInvariantMeasure_torusStratum⟩
      surfaceModel := ?_ }
  · let p₀ : Fin 1 → GaussianTorus := fun _ ↦ torusProj 0
    let sec : TorusStratum → TorusPeriodCone := fun x ↦ (torusPeriodConeProj_surjective x).choose
    have hsec (x : TorusStratum) : torusPeriodConeProj (sec x) = x :=
      (torusPeriodConeProj_surjective x).choose_spec
    let α : TorusStratum → TorusTS := fun x ↦ torusTranslationStructure (sec x)
    refine ⟨GaussianTorus, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, p₀, α, Function.injective_of_subsingleton p₀, ?_, ?_, ?_, ?_,
      ?_⟩
    · intro q; exact (torusStratum_fiber_subsingleton q).finite
    · intro B x
      refine ⟨torusTranslationStructure (B • sec x), fun _ _ ↦ ?_, ?_⟩
      · rw [torusTranslationStructure_realCovector, torusTranslationStructure_realCovector,
          torusPeriodMatrix_sl2_smul, Matrix.mulVec_mulVec]
      · rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec, torusPeriodConeProj_sl2_smul,
          hsec]
    · intro r x
      refine ⟨torusTranslationStructure (r • sec x), fun _ _ ↦ ?_, ?_⟩
      · rw [torusTranslationStructure_realCovector, torusTranslationStructure_realCovector,
          torusPeriodMatrix_posReal_smul, Matrix.mulVec_mulVec]
      · rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec,
          torusPeriodConeProj_posReal_smul, hsec]
    · intro e he x₀ hx₀
      obtain ⟨s, hes, he_eq, hs_proj, -⟩ := exists_localInverse_of_mem_atlas_torusStratum he
      let U : Set TorusStratum := e.source
      let β : U → TorusTS := fun y ↦ torusTranslationStructure (s y)
      refine ⟨U, β, torusLoop, (1 : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim 1 1)) ℤ),
        e.open_source, hx₀, Subset.rfl, ?_, ?_, ?_, ?_⟩
      · exact isContinuousFamily_torusTranslationStructure
          ((s.continuousOn.mono hes.le).domRestrict)
      · intro y
        change (torusTranslationStructure (s y.val)).IsMarkedDiffeoEquiv
          (torusTranslationStructure (sec y.val))
        rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec, hs_proj y.val
            (hes ▸ y.property)]
      · intro j
        exact ⟨contMDiff_torusLoop j, ⟨0, (torusLoop_zero_one j).1.symm⟩,
          ⟨0, (torusLoop_zero_one j).2.symm⟩⟩
      · intro y
        have hsy := hs_proj y.val (hes ▸ y.property)
        have harea_y : torusStratumArea y.val = torusConeArea (s y.val) := by
          have h1 : torusConeArea (s y.val) = (torusPeriodConeToPosSL2 (s y.val)).1 ^ 2 := by
            change torusConeArea (s y.val) = (√(torusConeArea (s y.val))) ^ 2
            exact (Real.sq_sqrt (s y.val).property.le).symm
          conv_lhs => rw [← hsy]
          rw [torusPeriodConeProj_def, torusStratumArea_def, ← h1]
        have hey : (e y.val : PeriodSpace 2) = (s y.val).val := he_eq y.val y.property
        refine ⟨fun j ↦ ?_, ?_⟩
        · let j' : Fin 2 := j
          have hj : periodSpaceToComplex 2 (e y.val) j' =
              (torusTranslationStructure (s y.val)).pathPeriod (torusLoop j') := by
            rw [hey, torusTranslationStructure_pathPeriod_torusLoop]
          exact hj
        · dsimp only
          have h1 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ))
              (1 : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim 1 1)) ℤ) = 1 := map_one _
          rw [h1, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.one_mulVec]
          rw [harea_y, torusConeArea_def, riemannBilinearArea_eq_re_im]
          simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, periodSpaceToComplex_apply,
            Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add]
          let q2 : PeriodSpace 2 := e y.val
          have hq2 : q2 = (s y.val).val := hey
          have h0 : q2.1 0 = (s y.val).val.1 0 := congrFun (congrArg Prod.fst hq2) 0
          have h1' : q2.1 1 = (s y.val).val.1 1 := congrFun (congrArg Prod.fst hq2) 1
          have h2 : q2.2 0 = (s y.val).val.2 0 := congrFun (congrArg Prod.snd hq2) 0
          have h3 : q2.2 1 = (s y.val).val.2 1 := congrFun (congrArg Prod.snd hq2) 1
          change (s y.val).val.1 0 * (s y.val).val.2 1 - (s y.val).val.1 1 * (s y.val).val.2 0 =
            q2.1 0 * q2.2 1 - q2.2 0 * q2.1 1
          rw [h0, h1', h2, h3]; ring
    · intro x₀ β hβ hβ0
      let w0 : unitInterval → ℂ := fun t ↦ (β t).pathPeriod (torusLoop 0)
      let w1 : unitInterval → ℂ := fun t ↦ (β t).pathPeriod (torusLoop 1)
      let det : unitInterval → ℝ := fun t ↦ (w0 t).re * (w1 t).im - (w1 t).re * (w0 t).im
      have hw0_cont : Continuous w0 := continuous_pathPeriod_of_isContinuousFamily β hβ 0
      have hw1_cont : Continuous w1 := continuous_pathPeriod_of_isContinuousFamily β hβ 1
      have hdet_cont : Continuous det := by fun_prop
      have hdet_ne : ∀ t : unitInterval, det t ≠ 0 := fun t ↦
        (exists_torusPeriodCone_equiv_of_torusTS (β t)).1
      let s : ℝ := if 0 < det 0 then 1 else -1
      have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
      have hdet_sign : ∀ t : unitInterval, 0 < s * det t := by
        have h0_pos : 0 < s * det 0 := by
          dsimp [s]; split_ifs with h
          · simpa using h
          · have hlt : det 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (hdet_ne 0)
            linarith
        have hsdet_cont : Continuous (fun t : unitInterval ↦ s * det t) :=
          continuous_const.mul hdet_cont
        have hne_all : ∀ t : unitInterval, s * det t ≠ 0 := fun t ↦ by
          rcases hs with h1 | h1 <;> [simp [h1, hdet_ne t]; simp [h1, hdet_ne t]]
        intro t
        have himg : IsPreconnected (Set.range (fun t : unitInterval ↦ s * det t)) :=
          (isConnected_range hsdet_cont).isPreconnected
        have hno0 : (0 : ℝ) ∉ Set.range (fun t : unitInterval ↦ s * det t) := by
          rintro ⟨t', ht'⟩; exact hne_all t' ht'
        by_contra hle
        have hlt : s * det t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne_all t)
        have hmem0 : (0 : ℝ) ∈ Set.range (fun t : unitInterval ↦ s * det t) :=
          himg.ordConnected.out ⟨t, rfl⟩ ⟨0, rfl⟩ ⟨hlt.le, h0_pos.le⟩
        exact hno0 hmem0
      let φ : unitInterval → TorusPeriodCone := fun t ↦
        ⟨(![(w0 t).re, s * (w1 t).re], ![(w0 t).im, s * (w1 t).im]), by
          change 0 < (w0 t).re * (s * (w1 t).im) - (s * (w1 t).re) * (w0 t).im
          have := hdet_sign t; dsimp only [det] at this; linarith⟩
      have hφ_cont : Continuous φ := by
        refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun j ↦ ?_)
          (continuous_pi fun j ↦ ?_)) _ <;> fin_cases j <;> fun_prop
      have hφ_equiv : ∀ t : unitInterval, (torusTranslationStructure (φ t)).IsMarkedDiffeoEquiv
          (β t) := fun t ↦
        (exists_torusPeriodCone_equiv_of_torusTS (β t)).2 s hs (hdet_sign t)
      have h0_eq : torusPeriodConeProj (φ 0) = x₀ := by
        rw [← hsec x₀, ← isMarkedDiffeoEquiv_torusTranslationStructure_iff]
        exact (hφ_equiv 0).trans hβ0
      let c : unitInterval → TorusStratum :=
        fun t ↦ if t = 0 then x₀ else torusPeriodConeProj (φ t)
      have hc_eq : c = torusPeriodConeProj ∘ φ := funext fun t ↦ by
        dsimp [c]; split_ifs with ht
        · rw [ht, h0_eq]
        · rfl
      refine ⟨c, hc_eq ▸ (isLocalHomeomorph_torusPeriodConeProj.continuous.comp hφ_cont),
        by simp [c], fun t ↦ ?_⟩
      rw [hc_eq]
      change (torusTranslationStructure (sec (torusPeriodConeProj (φ t)))).IsMarkedDiffeoEquiv
        (β t)
      have heq_t :
          (torusTranslationStructure (sec (torusPeriodConeProj (φ t)))).IsMarkedDiffeoEquiv
            (torusTranslationStructure (φ t)) := by
        rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec]
      exact heq_t.trans (hφ_equiv t)

end TorusStratumWitness

end Dynamics
end
