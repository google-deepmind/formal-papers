module

public import PaperLib.Geometry.Manifold.TangentJet
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Real Complete Lifts and Vertical Lifts of Vector Fields

Real complete lifts and vertical lifts of vector fields on smooth manifolds, coordinate and
trivialization formulas, linearity and Leibniz product rules, and preservation of Lie brackets
under the real complete lift. All results are proved under standard Lean axioms.

## Main declarations

- `Manifold.completeLiftReal`, `Manifold.completeLiftReal_def`: flow-defined real complete lift
  $\widetilde{V}$ on $TM$.
- `Manifold.verticalLiftReal`, `Manifold.verticalLiftReal_def`, `Manifold.verticalLiftReal_apply`:
  vertical lift $V^{\mathrm{vert}}$ on $TM$.
- `Manifold.contMDiff_verticalLiftReal`: regularity of the vertical lift.
- `Manifold.completeLiftReal_apply`, `Manifold.trivializationAt_completeLiftReal`,
  `Manifold.mpullback_extChartAt_symm_completeLiftReal`: coordinate and trivialization formulas.
- `Manifold.contMDiff_completeLiftReal_of_le`, `Manifold.contMDiff_completeLiftReal`,
  `Manifold.mdifferentiable_completeLiftReal`, `Manifold.completeLiftRealSection`: regularity and
  bundled smooth sections.
- `Manifold.mfderiv_proj_completeLiftReal`, `Manifold.completeLiftReal_add`,
  `Manifold.completeLiftReal_smul`, `Manifold.completeLiftReal_neg`,
  `Manifold.completeLiftReal_smul_fun`, `Manifold.mlieBracket_completeLiftReal`: projection,
  linearity, Leibniz rule, and Lie bracket preservation $[\widetilde{V}, \widetilde{W}] =
  \widetilde{[V, W]}$.

## References

- K. Yano and S. Ishihara, *Tangent and Cotangent Bundles: Differential Geometry*, Marcel Dekker,
  1973, Chapter I.
- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Mathematics
  1591, Springer, 1994, Chapter 2.
* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter Function Set Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Manifold

open TauCeti

section RealCompleteLiftBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The real complete lift $\widetilde{V}$ of a vector field $V$ on $M$ to the tangent bundle
$TM$, defined at $p \in TM$ as $\left.\frac{d}{dt}\right|_{t=0} (d\varphi_t)(p)$, where
$\varphi_t(x) = \mathrm{maximalIntegralCurve}\, V\, x\, t$ is the maximal local flow of $V$. -/
def completeLiftReal (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℝ, E) M) : TangentSpace 𝓘(ℝ, E).tangent p :=
  mfderiv (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent
    (fun q : TangentBundle 𝓘(ℝ, E) M × ℝ ↦
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x q.2) q.1)
    (p, (0 : ℝ)) ((0 : TangentSpace 𝓘(ℝ, E).tangent p), (1 : ℝ))

/-- Definitional formula for `Manifold.completeLiftReal`. -/
theorem completeLiftReal_def (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftReal V p =
      mfderiv (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent
        (fun q : TangentBundle 𝓘(ℝ, E) M × ℝ ↦
          tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x q.2) q.1)
        (p, (0 : ℝ)) ((0 : TangentSpace 𝓘(ℝ, E).tangent p), (1 : ℝ)) :=
  rfl

/-- The vertical lift $V^{\mathrm{vert}}$ of a vector field $V$ on $M$ to $TM$. -/
def verticalLiftReal (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℝ, E) M) : TangentSpace 𝓘(ℝ, E).tangent p :=
  ((0 : E), V p.proj)

/-- Definitional formula for `Manifold.verticalLiftReal`. -/
theorem verticalLiftReal_def (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    verticalLiftReal V p = ((0 : E), V p.proj) :=
  rfl

/-- Pointwise evaluation of `Manifold.verticalLiftReal`. -/
@[simp, grind =]
theorem verticalLiftReal_apply (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    verticalLiftReal V p = ((0 : E), V p.proj) :=
  rfl

/-- Additivity of `Manifold.verticalLiftReal`. -/
theorem verticalLiftReal_add (V W : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    verticalLiftReal (V + W) p = verticalLiftReal V p + verticalLiftReal W p :=
  Prod.ext (add_zero 0).symm rfl

/-- Real scalar homogeneity of `Manifold.verticalLiftReal`. -/
theorem verticalLiftReal_smul (c : ℝ) (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    verticalLiftReal (c • V) p = c • verticalLiftReal V p :=
  Prod.ext (smul_zero c).symm rfl

/-- Smoothness of the vertical lift `Manifold.verticalLiftReal`. -/
theorem contMDiff_verticalLiftReal {n : ℕ∞} {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent.tangent n
      (fun q ↦ (⟨q, verticalLiftReal V q⟩ :
        TangentBundle 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℝ, E) M))) := by
  intro p
  rw [contMDiffAt_section_iff]
  have hV_triv : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) n
      (fun q : TangentBundle 𝓘(ℝ, E) M ↦
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj ⟨q.proj, V q.proj⟩).2) p :=
    ((contMDiffAt_section_iff (IB := 𝓘(ℝ, E)) (E := TangentSpace 𝓘(ℝ, E))
      (s := V) p.proj).mp (hV p.proj)).comp p (contMDiffAt_proj (TangentSpace 𝓘(ℝ, E)))
  refine ((contMDiffAt_const (c := (0 : E))).prodMk_space hV_triv).congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ q : TangentBundle 𝓘(ℝ, E) M in 𝓝 p, q.proj ∈ (chartAt E p.proj).source :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt.eventually
      ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))
  filter_upwards [hsrc] with q hq
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange 𝓘(ℝ, E).tangent q p q ((0 : E), (V q.proj : E)) = _
  rw [tangentCoordChange_tangent_apply p q hq]
  simp only [map_zero]
  refine Prod.ext rfl ?_
  have hz : (0 : TangentSpace 𝓘(ℝ, E) q.proj →L[ℝ] TangentSpace 𝓘(ℝ, E) p.proj) q.snd = 0 := rfl
  erw [hz, zero_add, TangentBundle.trivializationAt_apply]
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]; rfl

end RealCompleteLiftBasic

section RealCompleteLiftChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private lemma exists_localFlow_chart_eq {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))) (x₀ : M) :
    ∃ Φ : E → ℝ → E,
      ContDiffAt ℝ 2 (fun q : E × ℝ ↦ Φ q.1 q.2) (extChartAt 𝓘(ℝ, E) x₀ x₀, 0) ∧
      Φ (extChartAt 𝓘(ℝ, E) x₀ x₀) 0 = extChartAt 𝓘(ℝ, E) x₀ x₀ ∧
      (∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) x₀ x₀),
        HasDerivAt (fun t ↦ Φ z t)
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm V z) 0) ∧
      (∀ᶠ q in 𝓝 ((x₀, 0) : M × ℝ),
        maximalIntegralCurve V q.1 q.2 =
          (extChartAt 𝓘(ℝ, E) x₀).symm (Φ (extChartAt 𝓘(ℝ, E) x₀ q.1) q.2)) := by
  set e := extChartAt 𝓘(ℝ, E) x₀
  let Ψ : M × ℝ → M := fun q ↦ maximalIntegralCurve V q.1 q.2
  have hV1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hV.of_le one_le_two
  have h0_mem : (x₀, (0 : ℝ)) ∈ maximalIntegralCurveFlowDomain V :=
    mem_maximalIntegralCurveFlowDomain.mpr
      (zero_mem_maximalIntegralCurveInterval (x := x₀) hV1.contMDiffAt)
  have hΨ_cont : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 2 Ψ (x₀, 0) :=
    (contMDiffOn_maximalIntegralCurve one_le_two hV).contMDiffAt
      ((isOpen_maximalIntegralCurveFlowDomain hV1).mem_nhds h0_mem)
  let Φ : E → ℝ → E := fun z t ↦ e (Ψ (e.symm z, t))
  have hΦ0 : Φ (e x₀) 0 = e x₀ := by simp [Φ, Ψ, e]
  have hΦ_smooth : ContDiffAt ℝ 2 (fun q : E × ℝ ↦ Φ q.1 q.2) (e x₀, 0) := by
    have he_symm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e.symm (e x₀) :=
      (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x₀).contMDiffAt
        (extChartAt_target_mem_nhds x₀)
    have hpair : ContMDiffAt 𝓘(ℝ, E × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 2
        (fun q : E × ℝ ↦ (e.symm q.1, q.2)) (e x₀, 0) :=
      (he_symm.comp (I := 𝓘(ℝ, E × ℝ)) (e x₀, (0 : ℝ))
        (contDiffAt_fst.contMDiffAt)).prodMk (contDiffAt_snd.contMDiffAt)
    have he_x₀ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e (Ψ (e.symm (e x₀), 0)) := by
      have h0eq : Ψ (e.symm (e x₀), 0) = x₀ := by simp [Ψ, e]
      rw [h0eq]
      exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)).of_le
        (m := 2) (by norm_num)
    exact contMDiffAt_iff_contDiffAt.mp
      (he_x₀.comp (e x₀, (0 : ℝ)) (hΨ_cont.comp_of_eq hpair (by simp [e])))
  refine ⟨Φ, hΦ_smooth, hΦ0, ?_, ?_⟩
  · have hvel : ∀ᶠ x in 𝓝 x₀,
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ Ψ (x, t)) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Ψ (x, 0)))) := by
      have hev := (continuous_id.prodMk continuous_const).continuousAt.eventually
        (eventually_mem_maximalIntegralCurveInterval (x := x₀) hV1.contMDiffAt)
      filter_upwards [hev] with x hx
      exact ((isMIntegralCurveOn_maximalIntegralCurve hV1).isMIntegralCurveAt
        (isOpen_maximalIntegralCurveInterval.mem_nhds hx)).hasMFDerivAt
    have hfam := eventually_hasDerivAt_extChartAt_family
      (I := 𝓘(ℝ, E)) (ψ := fun t x ↦ Ψ (x, t))
      (Filter.Eventually.of_forall fun _ ↦ maximalIntegralCurve_zero) hvel
    simpa only [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] using hfam
  · have hsrc : ∀ᶠ q in 𝓝 ((x₀, 0) : M × ℝ), Ψ q ∈ e.source :=
      hΨ_cont.continuousAt.eventually
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀).mem_nhds (by simp [Ψ]))
    have hq1 : ∀ᶠ q in 𝓝 ((x₀, 0) : M × ℝ), q.1 ∈ e.source :=
      (continuousAt_fst : ContinuousAt (Prod.fst : M × ℝ → M) (x₀, 0)).eventually
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀)
    filter_upwards [hsrc, hq1] with q hq hq1'
    change Ψ q = e.symm (e (Ψ (e.symm (e q.1), q.2)))
    rw [e.left_inv hq1']; exact (e.left_inv hq).symm

omit [CompleteSpace E] [T2Space M] in
private lemma extChartAt_tangent_tangentMap_eventuallyEq
    {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} (p : TangentBundle 𝓘(ℝ, E) M)
    {Φ : E → ℝ → E} (hΦ0 : Φ (extChartAt 𝓘(ℝ, E) p.proj p.proj) 0 =
        extChartAt 𝓘(ℝ, E) p.proj p.proj)
    (hΦ_cont : ContinuousAt (fun q : E × ℝ ↦ Φ q.1 q.2) (extChartAt 𝓘(ℝ, E) p.proj p.proj, 0))
    (hΦ_diff : ∀ᶠ q in 𝓝 (extChartAt 𝓘(ℝ, E) p.proj p.proj, (0 : ℝ)),
      DifferentiableAt ℝ (fun z ↦ Φ z q.2) q.1)
    (hflow : ∀ᶠ q in 𝓝 ((p.proj, 0) : M × ℝ),
      maximalIntegralCurve V q.1 q.2 =
        (extChartAt 𝓘(ℝ, E) p.proj).symm (Φ (extChartAt 𝓘(ℝ, E) p.proj q.1) q.2)) :
    ∀ᶠ qt in 𝓝 ((p, 0) : TangentBundle 𝓘(ℝ, E) M × ℝ),
      extChartAt 𝓘(ℝ, E).tangent p
          (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x qt.2) qt.1) =
        (Φ (extChartAt 𝓘(ℝ, E).tangent p qt.1).1 qt.2,
         fderiv ℝ (fun z ↦ Φ z qt.2)
           (extChartAt 𝓘(ℝ, E).tangent p qt.1).1
           (extChartAt 𝓘(ℝ, E).tangent p qt.1).2) ∧
        tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x qt.2) qt.1 ∈
          (extChartAt 𝓘(ℝ, E).tangent p).source := by
  set x₀ := p.proj
  set e := extChartAt 𝓘(ℝ, E) x₀
  set eT := extChartAt 𝓘(ℝ, E).tangent p
  have hfst : ContinuousAt (Prod.fst : M × ℝ → M) (x₀, 0) := continuousAt_fst
  have hmap_cont : ContinuousAt (fun q : M × ℝ ↦ (e q.1, q.2)) (x₀, 0) :=
    (continuousAt_extChartAt (I := 𝓘(ℝ, E)) x₀).comp hfst |>.prodMk continuousAt_snd
  have hmem_target : ∀ᶠ q in 𝓝 ((x₀, 0) : M × ℝ), Φ (e q.1) q.2 ∈ e.target := by
    refine (hΦ_cont.comp_of_eq hmap_cont rfl).eventually ((isOpen_extChartAt_target x₀).mem_nhds ?_)
    change Φ (e x₀) 0 ∈ e.target; rw [hΦ0]; exact mem_extChartAt_target x₀
  have hall : ∀ᶠ q in 𝓝 ((x₀, 0) : M × ℝ),
      q.1 ∈ e.source ∧ Φ (e q.1) q.2 ∈ e.target ∧
        DifferentiableAt ℝ (fun z ↦ Φ z q.2) (e q.1) ∧
        maximalIntegralCurve V q.1 q.2 = e.symm (Φ (e q.1) q.2) :=
    (hfst.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀)).and
      (hmem_target.and ((hmap_cont.tendsto.eventually hΦ_diff).and hflow))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hall
  obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.mp hpa
  obtain ⟨It, hIt_sub, hIt_open, h0It⟩ := mem_nhds_iff.mp hpb
  have hnhds : {qt : TangentBundle 𝓘(ℝ, E) M × ℝ | qt.1.proj ∈ U ∧ qt.2 ∈ It} ∈
      𝓝 ((p, 0) : TangentBundle 𝓘(ℝ, E) M × ℝ) :=
    ((hU_open.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).prod
      hIt_open).mem_nhds ⟨hx₀U, h0It⟩
  filter_upwards [hnhds] with ⟨q, t⟩ ⟨hqU, htIt⟩
  have hP : ∀ y ∈ U, y ∈ e.source ∧ Φ (e y) t ∈ e.target ∧
      DifferentiableAt ℝ (fun z ↦ Φ z t) (e y) ∧
      maximalIntegralCurve V y t = e.symm (Φ (e y) t) :=
    fun y hy ↦ hab (hU_sub hy) (hIt_sub htIt)
  obtain ⟨hq_src, hΦq_tgt, hΦq_diff, hfq_eq⟩ := hP q.proj hqU
  have hfq_src : maximalIntegralCurve V q.proj t ∈ e.source := by
    rw [hfq_eq]; exact e.map_target hΦq_tgt
  have hTM_src : tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x t) q ∈ eT.source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff _ p).2 (by simpa [e] using hfq_src)
  refine ⟨?_, hTM_src⟩
  apply Prod.ext
  · change e (maximalIntegralCurve V q.proj t) = Φ (e q.proj) t
    rw [hfq_eq, e.right_inv hΦq_tgt]
  · change tangentCoordChange 𝓘(ℝ, E) (maximalIntegralCurve V q.proj t) x₀
        (maximalIntegralCurve V q.proj t)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x t) q.proj q.snd) =
      fderiv ℝ (fun z ↦ Φ z t) (e q.proj) (tangentCoordChange 𝓘(ℝ, E) q.proj x₀ q.proj q.snd)
    let f : M → M := fun x ↦ maximalIntegralCurve V x t
    have hfg : f =ᶠ[𝓝 q.proj] fun x ↦ e.symm (Φ (e x) t) :=
      Filter.mem_of_superset (hU_open.mem_nhds hqU) fun y hy ↦ (hP y hy).2.2.2
    have hg_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ e.symm (Φ (e x) t)) q.proj := by
      have he2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Φ (e q.proj) t) :=
        ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hΦq_tgt)).mdifferentiableAt (by simp)
      exact he2.comp q.proj (hΦq_diff.mdifferentiableAt.comp q.proj
        (mdifferentiableAt_extChartAt (by simpa [e] using hq_src)))
    have he_fq_src : f q.proj ∈ (chartAt E x₀).source := by simpa [e, f] using hfq_src
    have he_q_src : q.proj ∈ (chartAt E x₀).source := by simpa [e] using hq_src
    have hcc_fq : tangentCoordChange 𝓘(ℝ, E) (f q.proj) x₀ (f q.proj) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (f q.proj) := by
      rw [← mfderiv_chartAt_eq_tangentCoordChange he_fq_src]; rfl
    have hcc_q : tangentCoordChange 𝓘(ℝ, E) q.proj x₀ q.proj =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q.proj := by
      rw [← mfderiv_chartAt_eq_tangentCoordChange he_q_src]; rfl
    rw [hcc_fq, hcc_q]
    have hcomp1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (f q.proj)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q.proj q.snd) : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ f) q.proj q.snd := by
      rw [mfderiv_comp q.proj (mdifferentiableAt_extChartAt he_fq_src)
        (hg_diff.congr_of_eventuallyEq hfg), ContinuousLinearMap.comp_apply]
    have hef_eq : (e ∘ f) =ᶠ[𝓝 q.proj] ((fun z ↦ Φ z t) ∘ e) := by
      filter_upwards [hU_open.mem_nhds hqU] with y hy
      obtain ⟨_, hΦy_tgt, _, hfy⟩ := hP y hy
      simp only [Function.comp_apply, f, hfy, e.right_inv hΦy_tgt]
    have hcomp2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun z ↦ Φ z t) ∘ e) q.proj q.snd : E) =
        fderiv ℝ (fun z ↦ Φ z t) (e q.proj) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q.proj q.snd) := by
      rw [mfderiv_comp q.proj hΦq_diff.mdifferentiableAt (mdifferentiableAt_extChartAt he_q_src),
        ContinuousLinearMap.comp_apply]
      erw [mfderiv_eq_fderiv]; rfl
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (f q.proj) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q.proj q.snd) : E) = _
    rw [hcomp1, hef_eq.mfderiv_eq, ContinuousLinearMap.comp_apply]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun z ↦ Φ z t) ∘ e) q.proj q.snd : E) = _
    rw [hcomp2]; rfl

/-- Pointwise coordinate formula for `Manifold.completeLiftReal V p`: in the canonical chart at
`p`, its base component is `V p.1` and its fibre component is the Fréchet derivative of the
chart pullback of `V` evaluated on `p.2`. -/
@[simp, grind =]
theorem completeLiftReal_apply {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftReal V p =
      (V p.proj,
       fderiv ℝ (fun z : E ↦
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.proj).symm V z : E))
         (extChartAt 𝓘(ℝ, E) p.proj p.proj) p.snd) := by
  set x₀ := p.proj
  set v₀ : E := p.snd
  set e := extChartAt 𝓘(ℝ, E) x₀
  set eT := extChartAt 𝓘(ℝ, E).tangent p
  obtain ⟨Φ, hΦ_smooth, hΦ0, hΦ_deriv, hflow⟩ := exists_localFlow_chart_eq hV x₀
  have hΦ_diff : ∀ᶠ q in 𝓝 (e x₀, (0 : ℝ)), DifferentiableAt ℝ (fun z ↦ Φ z q.2) q.1 := by
    obtain ⟨u, hu, hΦu⟩ := hΦ_smooth.contDiffOn (m := 2) le_rfl (by simp)
    filter_upwards [(hΦu.differentiableOn (by norm_num)).eventually_differentiableAt hu] with q hq
    exact hq.comp q.1 (differentiableAt_id.prodMk (differentiableAt_const q.2) :
      DifferentiableAt ℝ (fun z : E ↦ (z, q.2)) q.1)
  have hev := extChartAt_tangent_tangentMap_eventuallyEq p hΦ0 hΦ_smooth.continuousAt hΦ_diff hflow
  let ΨT : TangentBundle 𝓘(ℝ, E) M × ℝ → TangentBundle 𝓘(ℝ, E) M :=
    fun qt ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x qt.2) qt.1
  let G : (E × E) × ℝ → E × E :=
    fun a ↦ (Φ a.1.1 a.2, fderiv ℝ (fun z ↦ Φ z a.2) a.1.1 a.1.2)
  have heT_p : eT p = (e x₀, v₀) :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x₀))
  have hG_diff : DifferentiableAt ℝ G (eT p, 0) := by
    rw [heT_p]
    have hproj : DifferentiableAt ℝ (fun a : (E × E) × ℝ ↦ (a.1.1, a.2)) ((e x₀, v₀), 0) :=
      (differentiableAt_fst (p := ((e x₀, v₀), (0 : ℝ)))).fst.prodMk differentiableAt_snd
    have h1 : DifferentiableAt ℝ (fun a : (E × E) × ℝ ↦ Φ a.1.1 a.2) ((e x₀, v₀), 0) :=
      DifferentiableAt.comp (g := fun q : E × ℝ ↦ Φ q.1 q.2) ((e x₀, v₀), 0)
        (hΦ_smooth.differentiableAt (by norm_num)) hproj
    have h2_map : ContDiffAt ℝ 1 (fun q : E × ℝ ↦ fderiv ℝ (fun z ↦ Φ z q.2) q.1) (e x₀, 0) := by
      have hswap : ContDiffAt ℝ 2 (Function.uncurry fun q : E × ℝ ↦ fun z ↦ Φ z q.2)
          ((e x₀, 0), e x₀) :=
        hΦ_smooth.comp ((e x₀, 0), e x₀) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
      exact (hswap.fderiv (contDiffAt_fst : ContDiffAt ℝ 1 Prod.fst (e x₀, (0 : ℝ)))
        (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2 : DifferentiableAt ℝ (fun a : (E × E) × ℝ ↦ fderiv ℝ (fun z ↦ Φ z a.2) a.1.1 a.1.2)
        ((e x₀, v₀), 0) :=
      (DifferentiableAt.comp (g := fun q : E × ℝ ↦ fderiv ℝ (fun z ↦ Φ z q.2) q.1) ((e x₀, v₀), 0)
        (h2_map.differentiableAt one_ne_zero) hproj).clm_apply
        (differentiableAt_fst (p := ((e x₀, v₀), (0 : ℝ)))).snd
    exact h1.prodMk h2
  have hΨT_diff : MDifferentiableAt (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent
      ΨT (p, 0) := by
    have heT_chart : MDifferentiableAt (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (E × E) × ℝ)
        (fun qt : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ (eT qt.1, qt.2)) (p, 0) :=
      ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E).tangent)
        (mem_chart_source (ModelProd E E) p)).comp (p, (0 : ℝ))
        mdifferentiableAt_fst).prodMk_space mdifferentiableAt_snd
    have hG0 : G (eT p, 0) = eT p := by
      have hderiv0 : fderiv ℝ (fun z ↦ Φ z 0) (e x₀) = ContinuousLinearMap.id ℝ E := by
        have heq0 : (fun z ↦ Φ z 0) =ᶠ[𝓝 (e x₀)] id := by
          have hcont_z : ContinuousAt (fun z : E ↦ (e.symm z, (0 : ℝ))) (e x₀) :=
            (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).prodMk
              (continuousAt_const : ContinuousAt (fun _ : E ↦ (0 : ℝ)) (e x₀))
          have hflow_symm : ∀ᶠ q : M × ℝ in 𝓝 (e.symm (e x₀), (0 : ℝ)),
              maximalIntegralCurve V q.1 q.2 = e.symm (Φ (e q.1) q.2) := by
            rw [extChartAt_to_inv x₀]; exact hflow
          have hflow_z : ∀ᶠ z in 𝓝 (e x₀),
              maximalIntegralCurve V (e.symm z) 0 = e.symm (Φ z 0) := by
            filter_upwards [hcont_z.tendsto.eventually hflow_symm,
              extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x₀] with z hz1 hz2
            rwa [e.right_inv hz2] at hz1
          have hΦ_tgt : ∀ᶠ z in 𝓝 (e x₀), Φ z 0 ∈ e.target := by
            have hcont_Φ0 : ContinuousAt (fun z : E ↦ Φ z 0) (e x₀) :=
              hΦ_smooth.continuousAt.comp_of_eq
                (continuousAt_id.prodMk
                  (continuousAt_const : ContinuousAt (fun _ : E ↦ (0 : ℝ)) (e x₀))) rfl
            refine hcont_Φ0.eventually ((isOpen_extChartAt_target x₀).mem_nhds ?_)
            change Φ (e x₀) 0 ∈ e.target; rw [hΦ0]; exact mem_extChartAt_target x₀
          filter_upwards [hflow_z, hΦ_tgt, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x₀] with
            z hz1 hz2 hz3
          rw [maximalIntegralCurve_zero] at hz1
          have hz1' := congrArg e hz1
          rwa [e.right_inv hz3, e.right_inv hz2, eq_comm] at hz1'
        rw [heq0.fderiv_eq, fderiv_id]
      rw [heT_p]
      change (Φ (e x₀) 0, fderiv ℝ (fun z ↦ Φ z 0) (e x₀) v₀) = (e x₀, v₀)
      rw [hΦ0, hderiv0]; rfl
    have heT_symm : MDifferentiableAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent eT.symm (G (eT p, 0)) := by
      rw [hG0]
      exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E).tangent) p).contMDiffAt
        (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E).tangent) p)).mdifferentiableAt (n := ∞) (by simp)
    refine (heT_symm.comp (p, (0 : ℝ))
      (hG_diff.mdifferentiableAt.comp (p, (0 : ℝ)) heT_chart)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with qt ⟨hqt1, hqt2⟩
    change ΨT qt = eT.symm (G (eT qt.1, qt.2))
    simp only [G]; rw [← hqt1, eT.left_inv hqt2]
  let γ : ℝ → TangentBundle 𝓘(ℝ, E) M := fun t ↦ ΨT (p, t)
  have hγ0 : γ 0 = p := by
    have hfun : (fun x ↦ maximalIntegralCurve V x 0) = id :=
      funext fun _ ↦ maximalIntegralCurve_zero
    change tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ maximalIntegralCurve V x 0) p = p
    rw [hfun]; exact congrFun tangentMap_id p
  have hγ_mdiff : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent γ 0
      ((mfderiv (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent ΨT (p, 0)).comp
        ((0 : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E).tangent p).prod (ContinuousLinearMap.id ℝ ℝ))) :=
    hΨT_diff.hasMFDerivAt.comp 0
      ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E).tangent) p (0 : ℝ)).prodMk
        (hasMFDerivAt_id (0 : ℝ)))
  have hderiv_chart : HasDerivAt (eT ∘ γ) (completeLiftReal V p) 0 := by
    have hcomp : (mfderiv (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent ΨT (p, 0)).comp
        ((0 : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E).tangent p).prod (ContinuousLinearMap.id ℝ ℝ)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (completeLiftReal V p) := by
      refine ContinuousLinearMap.ext fun r ↦ ?_
      have hpair : ((0 : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E).tangent p).prod
          (ContinuousLinearMap.id ℝ ℝ)) r =
          (r • ((0 : TangentSpace 𝓘(ℝ, E).tangent p), (1 : ℝ)) :
            TangentSpace (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ))) :=
        Prod.ext (by change (0 : E × E) = r • (0 : E × E); simp)
          (by change r = r • (1 : ℝ); simp)
      change mfderiv (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent ΨT (p, 0)
          (((0 : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E).tangent p).prod
            (ContinuousLinearMap.id ℝ ℝ)) r) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (completeLiftReal V p) r
      rw [hpair]
      exact (mfderiv (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent ΨT (p, 0)).map_smul r
        ((0 : TangentSpace 𝓘(ℝ, E).tangent p), (1 : ℝ))
    simpa only [hγ0] using
      Manifold.hasDerivAt_extChartAt_comp_curve (hγ_mdiff.congr_mfderiv hcomp)
  have hev_t : (eT ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (Φ (e x₀) t, fderiv ℝ (fun z ↦ Φ z t) (e x₀) v₀) := by
    have hcur : ContinuousAt (fun t : ℝ ↦ (p, t)) (0 : ℝ) :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ p) (0 : ℝ)).prodMk continuousAt_id
    filter_upwards [hcur.eventually hev] with t ⟨ht1, _⟩
    change eT (ΨT (p, t)) = (Φ (e x₀) t, fderiv ℝ (fun z ↦ Φ z t) (e x₀) v₀); rw [ht1, heT_p]
  have hd1 : HasDerivAt (fun t ↦ Φ (e x₀) t) (V x₀) 0 := by
    have h := hΦ_deriv.self_of_nhds
    rwa [VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V (mem_extChartAt_source x₀)
      (by simp), mfderiv_extChartAt_eq_id] at h
  have hd2 : HasDerivAt (fun t ↦ fderiv ℝ (fun z ↦ Φ z t) (e x₀) v₀)
      (fderiv ℝ (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z : E))
        (e x₀) v₀) 0 := by
    let F : ℝ × E → E := fun q ↦ Φ q.2 q.1
    have hF : ContDiffWithinAt ℝ (minSmoothness ℝ 2) F (Set.univ ×ˢ Set.univ) (0, e x₀) := by
      rw [Set.univ_prod_univ, contDiffWithinAt_univ, minSmoothness_of_isRCLikeNormedField]
      exact hΦ_smooth.comp (0, e x₀) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hslice := hasDerivAt_fderivWithin_slice hF uniqueDiffOn_univ
      (by simp) (Set.mem_univ (e x₀))
    simp only [fderivWithin_univ] at hslice
    have hderiv_eq : (fun y ↦ _root_.deriv (fun r ↦ F (r, y)) 0) =ᶠ[𝓝 (e x₀)]
        fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z : E) := by
      filter_upwards [hΦ_deriv] with z hz; exact hz.deriv
    rw [hderiv_eq.fderiv_eq] at hslice
    simpa [F] using hslice.clm_apply (hasDerivAt_const 0 v₀)
  exact hderiv_chart.unique (HasDerivAt.congr_of_eventuallyEq (hd1.prodMk hd2) hev_t)

/-- In the canonical tangent trivialization at `p`, the complete lift `completeLiftReal V`
evaluates at any `q` over `(chartAt E p.1).source` to `(V_loc z, DV_loc z u)`, where `V_loc`
is the chart pullback of `V` and `(z, u)` are the chart coordinates of `q`. -/
theorem trivializationAt_completeLiftReal {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p q : TangentBundle 𝓘(ℝ, E) M) (hq : q.proj ∈ (chartAt E p.proj).source) :
    (trivializationAt (E × E) (TangentSpace 𝓘(ℝ, E).tangent) p
        ⟨q, completeLiftReal V q⟩).2 =
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.proj).symm V
          (extChartAt 𝓘(ℝ, E) p.proj q.proj),
       fderiv ℝ (fun z : E ↦
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.proj).symm V z : E))
          (extChartAt 𝓘(ℝ, E) p.proj q.proj)
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj q).2) := by
  set x₀ := p.proj
  set x := q.proj
  set e₀ := extChartAt 𝓘(ℝ, E) x₀
  set e := extChartAt 𝓘(ℝ, E) x
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e₀.symm V z
  let Vq : E → E := fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z
  let φ : E → E := e₀ ∘ e.symm
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange 𝓘(ℝ, E).tangent q p q (completeLiftReal V q : E × E) = _
  rw [completeLiftReal_apply hV q]
  change tangentCoordChange 𝓘(ℝ, E).tangent q p q ((V x : E), fderiv ℝ Vq (e x) q.snd) = _
  rw [tangentCoordChange_tangent_apply p q hq]
  have hV_rel : (fun z ↦ V₀ (φ z)) =ᶠ[𝓝 (e x)] fun z ↦ fderiv ℝ φ z (Vq z) := by
    have hz1 : ∀ᶠ z in 𝓝 (e x), z ∈ e.target := extChartAt_target_mem_nhds x
    have hz2 : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ (chartAt E x₀).source :=
      (continuousAt_extChartAt_symm x).eventually ((chartAt E x₀).open_source.mem_nhds (by
        rw [extChartAt_to_inv]; exact hq))
    filter_upwards [hz1, hz2] with z hz1' hz2'
    have hy_e : e.symm z ∈ (extChartAt 𝓘(ℝ, E) x).source := e.map_target hz1'
    have hy_e₀ : e.symm z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by
      rw [extChartAt_source]; exact hz2'
    have hcomp : ∀ w : TangentSpace 𝓘(ℝ, E) (e.symm z),
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e.symm z) w : E) =
          fderiv ℝ φ z (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z) w) := fun w ↦ by
      have he_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z) :=
        mdifferentiableAt_extChartAt (by simpa [e] using hy_e)
      have he₀_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e.symm z) :=
        mdifferentiableAt_extChartAt hz2'
      have he_symm_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (e.symm z)) := by
        rw [e.right_inv hz1']
        exact ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds hz1')).mdifferentiableAt (by simp)
      have hφ_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (e (e.symm z)) := by
        have he₀_m' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e.symm (e (e.symm z))) := by
          rwa [e.right_inv hz1']
        exact he₀_m'.comp (e (e.symm z)) he_symm_m
      have hev_e₀ : (e₀ : M → E) =ᶠ[𝓝 (e.symm z)] φ ∘ e := by
        filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy_e] with y hy
        simp [φ, e.left_inv hy]
      rw [hev_e₀.mfderiv_eq, mfderiv_comp (e.symm z) hφ_m he_m, ContinuousLinearMap.comp_apply]
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (e (e.symm z))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z) w) : E) = _
      rw [e.right_inv hz1', mfderiv_eq_fderiv]; rfl
    have h1 : (V₀ (φ z) : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e.symm z) (V (e.symm z)) :=
      VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V hy_e₀ (by simp)
    have h2 : (Vq z : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z) (V (e.symm z)) := by
      have hmp := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V hy_e (by simp)
      rwa [e.right_inv hz1'] at hmp
    rw [h1, h2, hcomp (V (e.symm z))]
  have hV₀_d : DifferentiableAt ℝ V₀ (e₀ x) :=
    differentiableAt_mpullback_extChartAt_symm hV x₀ x hq
  have hVq_d : DifferentiableAt ℝ Vq (e x) :=
    differentiableAt_mpullback_extChartAt_symm hV x x (mem_chart_source E x)
  have hφ_smooth : ContDiffAt ℝ 2 φ (e x) := by
    have he₀_m : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₀ x :=
      contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := x₀) (x' := x) hq
    have he_symm_m : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e x) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (he₀_m.comp_of_eq he_symm_m (extChartAt_to_inv x))).of_le (by norm_num)
  apply Prod.ext
  · have h0 := hV_rel.self_of_nhds
    change V₀ (e₀ (e.symm (e x))) = fderiv ℝ φ (e x) (Vq (e x)) at h0
    rw [extChartAt_to_inv] at h0
    change fderiv ℝ φ (e x) (V x : E) = V₀ (e₀ x)
    rw [h0]; congr 1
    have hs := VectorField.mpullbackWithin_extChartAt_symm_self V x
    rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hs
    exact hs.symm
  · have hφ0 : φ (e x) = e₀ x := congrArg e₀ (extChartAt_to_inv x)
    have hderiv_lhs : HasFDerivAt (fun z ↦ V₀ (φ z))
        ((fderiv ℝ V₀ (e₀ x)).comp (fderiv ℝ φ (e x))) (e x) := by
      have hV₀_d' : DifferentiableAt ℝ V₀ (φ (e x)) := by rwa [hφ0]
      have hcomp := hV₀_d'.hasFDerivAt.comp (e x)
        (hφ_smooth.differentiableAt (by norm_num)).hasFDerivAt
      rwa [hφ0] at hcomp
    have hderiv_rhs : HasFDerivAt (fun z ↦ fderiv ℝ φ z (Vq z))
        (((fderiv ℝ (fderiv ℝ φ) (e x)).flip (Vq (e x))) +
          (fderiv ℝ φ (e x)).comp (fderiv ℝ Vq (e x))) (e x) := by
      have hd1 : HasFDerivAt (fun z ↦ fderiv ℝ φ z) (fderiv ℝ (fderiv ℝ φ) (e x)) (e x) :=
        ((hφ_smooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      exact (hd1.clm_apply hVq_d.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [add_comm])
    have hval := congrArg (fun L : E →L[ℝ] E ↦ L q.snd)
      ((hderiv_lhs.congr_of_eventuallyEq hV_rel.symm).unique hderiv_rhs)
    change (fderiv ℝ V₀ (e₀ x)) ((fderiv ℝ φ (e x)) q.snd) =
      ((fderiv ℝ (fderiv ℝ φ) (e x)) q.snd) (Vq (e x)) +
        (fderiv ℝ φ (e x)) ((fderiv ℝ Vq (e x)) q.snd) at hval
    have hVq_self : (Vq (e x) : E) = V x := by
      have hs := VectorField.mpullbackWithin_extChartAt_symm_self V x
      rwa [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hs
    have hsymm : fderiv ℝ (fderiv ℝ φ) (e x) q.snd (V x) =
        fderiv ℝ (fderiv ℝ φ) (e x) (V x) q.snd :=
      (hφ_smooth.isSymmSndFDerivAt (by norm_num)).eq q.snd (V x)
    have htriv_q : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q).2 =
        fderiv ℝ φ (e x) q.snd := by
      rw [TangentBundle.trivializationAt_apply]
      simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]; rfl
    change fderiv ℝ (fderiv ℝ φ) (e x) (V x) q.snd + fderiv ℝ φ (e x) (fderiv ℝ Vq (e x) q.snd) =
      fderiv ℝ V₀ (e₀ x) (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q).2
    rw [htriv_q, hval, hVq_self, hsymm]

/-- Extended-chart pullback formula for `Manifold.completeLiftReal V`. -/
theorem mpullback_extChartAt_symm_completeLiftReal {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : TangentBundle 𝓘(ℝ, E) M) {w : E × E} (hw : w.1 ∈ (chartAt E p.proj).target) :
    VectorField.mpullback 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent
        (extChartAt 𝓘(ℝ, E).tangent p).symm (completeLiftReal V) w =
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.proj).symm V w.1,
       fderiv ℝ (fun z : E ↦
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.proj).symm V z : E))
         w.1 w.2) := by
  have hw_tgt : w ∈ (extChartAt 𝓘(ℝ, E).tangent p).target := by
    rw [extChartAt_target]
    exact ⟨(TangentBundle.mem_chart_target_iff w p).2 hw, mem_range_self _⟩
  let q := (extChartAt 𝓘(ℝ, E).tangent p).symm w
  have hq_src : q ∈ (extChartAt 𝓘(ℝ, E).tangent p).source :=
    (extChartAt 𝓘(ℝ, E).tangent p).map_target hw_tgt
  have hq_chart : q.proj ∈ (chartAt E p.proj).source := by
    rwa [extChartAt_source, TangentBundle.mem_chart_source_iff] at hq_src
  have hmp := VectorField.mpullbackWithin_extChartAt_symm_apply
    (I := 𝓘(ℝ, E).tangent) (completeLiftReal V) hq_src
  rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ,
    (extChartAt 𝓘(ℝ, E).tangent p).right_inv hw_tgt] at hmp
  change (VectorField.mpullback 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent
      (extChartAt 𝓘(ℝ, E).tangent p).symm (completeLiftReal V) w : E × E) =
    (trivializationAt (E × E) (TangentSpace 𝓘(ℝ, E).tangent) p
      ⟨q, completeLiftReal V q⟩).2 at hmp
  rw [hmp, trivializationAt_completeLiftReal hV p q hq_chart]
  have hright : extChartAt 𝓘(ℝ, E).tangent p q = w :=
    (extChartAt 𝓘(ℝ, E).tangent p).right_inv hw_tgt
  have h1 : extChartAt 𝓘(ℝ, E) p.proj q.proj = w.1 := congrArg Prod.fst hright
  have h2 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj q).2 = w.2 :=
    congrArg Prod.snd hright
  rw [h1, h2]

/-- A $C^{n+1}$ vector field ($1 \le n \le \infty$) lifts to a $C^n$ vector field on $TM$. -/
theorem contMDiff_completeLiftReal_of_le {n : ℕ∞} (hn : 1 ≤ n)
    {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ((n : ℕ∞ω) + 1)
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent.tangent n
      (fun q ↦ (⟨q, completeLiftReal V q⟩ :
        TangentBundle 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℝ, E) M))) := by
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hV2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    hV.of_le (add_le_add hn' (le_refl (1 : ℕ∞ω)))
  intro p
  rw [contMDiffAt_section_iff]
  set e₀ := extChartAt 𝓘(ℝ, E) p.proj
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e₀.symm V z
  have hV₀_smooth : ContDiffAt ℝ ((n : ℕ∞ω) + 1) V₀ (e₀ p.proj) := by
    have hV₀_on := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := p.proj) (by simp)
    rw [preimage_univ, inter_univ] at hV₀_on
    exact (hV₀_on.contDiffAt
      (interior_mem_nhds.2 (extChartAt_target_mem_nhds p.proj))).of_le (by simp)
  have he₀_q : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) n
      (fun q : TangentBundle 𝓘(ℝ, E) M ↦ e₀ q.proj) p :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := p.proj)).of_le le_top).comp p
      (contMDiffAt_proj (TangentSpace 𝓘(ℝ, E)))
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) n
      (fun q : TangentBundle 𝓘(ℝ, E) M ↦ V₀ (e₀ q.proj)) p :=
    (hV₀_smooth.of_le le_self_add).contMDiffAt.comp p he₀_q
  have h2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) n
      (fun q : TangentBundle 𝓘(ℝ, E) M ↦
        fderiv ℝ V₀ (e₀ q.proj) (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj q).2) p :=
    ((hV₀_smooth.fderiv_right (m := n) le_rfl).contMDiffAt.comp p he₀_q).clm_apply
      (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := 𝓘(ℝ, E)) (n := n) p)
  refine (h1.prodMk_space h2).congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ q : TangentBundle 𝓘(ℝ, E) M in 𝓝 p, q.proj ∈ (chartAt E p.proj).source :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt.eventually
      ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))
  filter_upwards [hsrc] with q hq
  exact trivializationAt_completeLiftReal hV2 p q hq

/-- Smoothness of the real complete lift `Manifold.completeLiftReal V`. -/
theorem contMDiff_completeLiftReal {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent.tangent ∞
      (fun q ↦ (⟨q, completeLiftReal V q⟩ :
        TangentBundle 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℝ, E) M))) :=
  contMDiff_completeLiftReal_of_le (n := ⊤) le_top hV

/-- Differentiability of `Manifold.completeLiftReal V` for a $C^2$ vector field `V`. -/
theorem mdifferentiable_completeLiftReal {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    MDifferentiable 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent.tangent
      (fun q ↦ (⟨q, completeLiftReal V q⟩ :
        TangentBundle 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℝ, E) M))) :=
  (contMDiff_completeLiftReal_of_le (n := 1) le_rfl hV).mdifferentiable one_ne_zero

/-- The real complete lift as a bundled smooth section of $T(TM) \to TM$. -/
def completeLiftRealSection
    (V : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : M → Type _)) :
    ContMDiffSection 𝓘(ℝ, E).tangent (E × E) ∞
      (TangentSpace 𝓘(ℝ, E).tangent : TangentBundle 𝓘(ℝ, E) M → Type _) where
  toFun := completeLiftReal V
  contMDiff_toFun := contMDiff_completeLiftReal V.contMDiff

/-- Definitional formula for `Manifold.completeLiftRealSection`. -/
theorem completeLiftRealSection_def
    (V : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : M → Type _)) :
    ⇑(completeLiftRealSection V) = completeLiftReal V :=
  rfl

/-- Pointwise evaluation of `Manifold.completeLiftRealSection`. -/
@[simp, grind =]
theorem completeLiftRealSection_apply
    (V : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (p : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftRealSection V p = completeLiftReal V p :=
  rfl

/-- The bundle projection $\pi : TM \to M$ maps $\widetilde{V}(p)$ to $V(\pi(p))$. -/
theorem mfderiv_proj_completeLiftReal {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : TangentBundle 𝓘(ℝ, E) M) :
    mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Bundle.TotalSpace.proj p (completeLiftReal V p) = V p.proj := by
  rw [mfderiv_proj_apply p (completeLiftReal V p), completeLiftReal_apply hV p]

/-- Additivity of `Manifold.completeLiftReal` on $C^2$ vector fields. -/
theorem completeLiftReal_add {V W : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftReal (V + W) p = completeLiftReal V p + completeLiftReal W p := by
  rw [completeLiftReal_apply (hV.add_section hW) p, completeLiftReal_apply hV p,
    completeLiftReal_apply hW p]
  set e := extChartAt 𝓘(ℝ, E) p.proj
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z
  let W₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm W z
  have hV₀ : DifferentiableAt ℝ V₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm hV p.proj p.proj (mem_chart_source E p.proj)
  have hW₀ : DifferentiableAt ℝ W₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm hW p.proj p.proj (mem_chart_source E p.proj)
  have hsum : (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (V + W) z : E)) =
      V₀ + W₀ := by
    funext z
    change (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (V + W) z : E) =
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z : E) +
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm W z : E)
    rw [VectorField.mpullback_apply, VectorField.mpullback_apply, VectorField.mpullback_apply]
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z).inverse.map_add (V (e.symm z)) (W (e.symm z))
  refine Prod.ext rfl ?_
  change fderiv ℝ (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (V + W) z : E))
      (e p.proj) p.snd = fderiv ℝ V₀ (e p.proj) p.snd + fderiv ℝ W₀ (e p.proj) p.snd
  rw [hsum, fderiv_add hV₀ hW₀]
  exact add_apply (fderiv ℝ V₀ (e p.proj)) (fderiv ℝ W₀ (e p.proj)) p.snd

/-- Real scalar homogeneity of `Manifold.completeLiftReal` on $C^2$ vector fields. -/
theorem completeLiftReal_smul (c : ℝ) {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftReal (c • V) p = c • completeLiftReal V p := by
  have hcV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, (c • V) y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_const.smul_section hV
  rw [completeLiftReal_apply hcV p, completeLiftReal_apply hV p]
  set e := extChartAt 𝓘(ℝ, E) p.proj
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z
  have hV₀ : DifferentiableAt ℝ V₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm hV p.proj p.proj (mem_chart_source E p.proj)
  have hsm : (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c • V) z : E)) =
      c • V₀ := by
    funext z
    change (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c • V) z : E) =
      c • (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z : E)
    rw [VectorField.mpullback_apply, VectorField.mpullback_apply]
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z).inverse.map_smul c (V (e.symm z))
  refine Prod.ext rfl ?_
  change fderiv ℝ (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c • V) z : E))
      (e p.proj) p.snd = c • fderiv ℝ V₀ (e p.proj) p.snd
  rw [hsm]
  exact DFunLike.congr_fun (fderiv_const_smul hV₀ c) p.snd

/-- Negation of `Manifold.completeLiftReal`. -/
theorem completeLiftReal_neg {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftReal (-V) p = -completeLiftReal V p := by
  simpa only [neg_one_smul] using completeLiftReal_smul (-1 : ℝ) hV p

/-- Product rule for `Manifold.completeLiftReal (fun x ↦ f x • V x)`:
$\widetilde{fV}(p) = f(p.1) \widetilde{V}(p) + (df_{p.1} p.2) V^{\mathrm{vert}}(p)$. -/
theorem completeLiftReal_smul_fun {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f)
    {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftReal (fun x ↦ f x • V x) p =
      f p.proj • completeLiftReal V p +
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.proj p.snd) • verticalLiftReal V p := by
  have hfV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, f y • V y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    hf.smul_section hV
  rw [completeLiftReal_apply hfV p, completeLiftReal_apply hV p, verticalLiftReal_apply]
  set e := extChartAt 𝓘(ℝ, E) p.proj
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z
  let f₀ : E → ℝ := f ∘ e.symm
  have hV₀_diff : DifferentiableAt ℝ V₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm hV p.proj p.proj (mem_chart_source E p.proj)
  have hf₀_diff : DifferentiableAt ℝ f₀ (e p.proj) :=
    (contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp (hf p.proj)).differentiableAt (by norm_num)
  have hprod_eq : (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm
      (fun x ↦ f x • V x) z : E)) = fun z ↦ f₀ z • V₀ z := by
    funext z
    change (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (fun x ↦ f x • V x) z : E) =
      f (e.symm z) • (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z : E)
    rw [VectorField.mpullback_apply, VectorField.mpullback_apply]
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z).inverse.map_smul (f (e.symm z)) (V (e.symm z))
  let v₁ : E := V p.proj
  have h1 : f p.proj • v₁ =
      f p.proj • v₁ + (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.proj p.snd) • (0 : E) := by
    rw [smul_zero, add_zero]
  have hsm := DFunLike.congr_fun (fderiv_smul hf₀_diff hV₀_diff) p.snd
  have hf₀_self : f₀ (e p.proj) = f p.proj := by simp [f₀, e]
  have hV₀_self : V₀ (e p.proj) = v₁ := by
    have hs := VectorField.mpullbackWithin_extChartAt_symm_self V p.proj
    rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hs
    exact hs
  have hdf₀ : fderiv ℝ f₀ (e p.proj) p.snd =
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.proj p.snd) := by
    have h := fderivWithin_comp_extChartAt_symm (I := 𝓘(ℝ, E)) (f := f)
      p.proj (mem_extChartAt_source p.proj)
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
    refine (DFunLike.congr_fun h p.snd).trans ?_
    exact congrArg (fun u : E ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.proj u : ℝ))
      (tangentCoordChange_self (mem_extChartAt_source p.proj))
  have h2 : fderiv ℝ (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm
        (fun x ↦ f x • V x) z : E)) (e p.proj) p.snd =
      f p.proj • fderiv ℝ V₀ (e p.proj) p.snd +
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.proj p.snd) • v₁ := by
    rw [hprod_eq]
    refine hsm.trans ?_
    change f₀ (e p.proj) • fderiv ℝ V₀ (e p.proj) p.snd +
        (fderiv ℝ f₀ (e p.proj) p.snd) • V₀ (e p.proj) = _
    rw [hf₀_self, hV₀_self, hdf₀]
  change (f p.proj • v₁, fderiv ℝ (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm
        (fun x ↦ f x • V x) z : E)) (e p.proj) p.snd) =
    (f p.proj • v₁ + (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.proj p.snd) • (0 : E),
     f p.proj • fderiv ℝ V₀ (e p.proj) p.snd +
       (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.proj p.snd) • v₁)
  exact Prod.ext h1 h2

/-- **Lie bracket preservation for real complete lifts**: for any two $C^3$ vector fields $V, W$
on $M$, $[\widetilde{V}, \widetilde{W}] = \widetilde{[V, W]}$. -/
theorem mlieBracket_completeLiftReal {V W : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (3 : ℕ∞)
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (3 : ℕ∞)
      (fun y ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    VectorField.mlieBracket 𝓘(ℝ, E).tangent (completeLiftReal V) (completeLiftReal W) =
      completeLiftReal (VectorField.mlieBracket 𝓘(ℝ, E) V W) := by
  have : IsManifold 𝓘(ℝ, E) ((3 : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hVW2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y ↦ (⟨y, VectorField.mlieBracket 𝓘(ℝ, E) V W y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    fun y ↦ (hV y).mlieBracket_vectorField (m := (2 : ℕ∞)) (n := (3 : ℕ∞)) (hW y) (by norm_num)
  exact mlieBracket_tangentLift_chart_eq completeLiftReal 3 2 le_rfl
    (fun h ↦ mdifferentiable_completeLiftReal (h.of_le (by norm_num)))
    (fun h p w hw ↦ mpullback_extChartAt_symm_completeLiftReal (h.of_le (by norm_num)) p hw)
    completeLiftReal_apply hV hW hVW2

end RealCompleteLiftChart

end Manifold

end
